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

public import Papers.arxiv_2508_00246.XYZStrategy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zahlenschlacht: Fixed-Divisor Winning Families for Player $A$

Winning strategies for Player $A$ at small fixed divisors and infinite arithmetic families of odd
board sizes at arbitrary fixed divisors $d \geq 7$, from Section 3.1 of Tim Rammenstein,
*On the Existence of Optimal Strategies in a Combinatorial Game* (`arXiv:2508.00246v1`), proved
under standard Lean axioms:
- Theorem `\label{3.1.8}`: for odd $n \geq 5$, Player $A$ wins $Z(n, d)$ for $d \in \{2, 3\}$;
  and for odd $n \geq 11$, Player $A$ wins $Z(n, d)$ for $d \in \{2, 3, 4, 5, 6\}$.
- Theorem `\label{3.1.10}`: for every fixed $d \geq 7$ and $k \geq 1$, explicit infinite families
  of odd $n \geq 5$ yield games $Z(n, d)$ won by Player $A$ (three families for even $d$, six
  families for odd $d$).

## Main declarations

- `Papers.arxiv_2508_00246.aWins_of_d_two_three`: for odd $n \geq 5$ and $d \in \{2, 3\}$,
  Player $A$ can force a win in $Z(n, d)$.
- `Papers.arxiv_2508_00246.aWins_of_d_le_six`: for odd $n \geq 11$ and
  $d \in \{2, 3, 4, 5, 6\}$, Player $A$ can force a win in $Z(n, d)$.
- `Papers.arxiv_2508_00246.odd_and_five_le_of_even_divisor_family`,
  `Papers.arxiv_2508_00246.aWins_of_even_divisor_family`: for even $d \geq 7$ and $k \geq 1$,
  every $n \in \{k d - 1, (k + 1) d + 1, (k + 3) d - 3\}$ satisfies $5 \leq n$ and `Odd n`, and
  Player $A$ can force a win in $Z(n, d)$.
- `Papers.arxiv_2508_00246.odd_and_five_le_of_odd_divisor_family`,
  `Papers.arxiv_2508_00246.aWins_of_odd_divisor_family`: for odd $d \geq 7$ and $k \geq 1$,
  every
  $n \in \{(2k - 1) d - 2, (2k - 1) d, 2 k d - 1, 2 k d + 1, (2k + 1) d + 2, (k + 1)(2d) - 3\}$
  satisfies $5 \leq n$ and `Odd n`, and Player $A$ can force a win in $Z(n, d)$.

## Source correspondence

References are to Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game*, `arXiv:2508.00246v1`
(`Section_3-Optimal_Strategies/Optimal_Strategies.tex`):
- Theorem `\label{3.1.8}`: `aWins_of_d_two_three`,
  `aWins_of_d_le_six`.
- Theorem `\label{3.1.10}`:
  `odd_and_five_le_of_even_divisor_family`, `aWins_of_even_divisor_family`,
  `odd_and_five_le_of_odd_divisor_family`, `aWins_of_odd_divisor_family`.
-/

public section

namespace Papers.arxiv_2508_00246

/-! ### Initial residue counts and shared strategy patterns -/

/-- Residue counts on `initBoard n` when $n = q d + m$ with $m < d$. -/
private lemma resCount_initBoard_of_eq_mul_add {n d q m r : ℕ}
    (hn : n = q * d + m) (hm : m < d) (hr : r < d) :
    resCount d (initBoard n) r = if 1 ≤ r ∧ r ≤ m then q + 1 else q := by
  have hd : 0 < d := by omega
  have hn' : n = m + d * q := by linarith [Nat.mul_comm q d]
  have hdiv : n / d = q := by
    rw [hn', Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hm, Nat.zero_add]
  have hmod : n % d = m := by
    rw [hn', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
  rw [resCount_initBoard n d r hd hr, rem_apply, hdiv, hmod]

/-- When $d \geq 3$, $q \geq 1$ is even, and $n = q d + 1$, erasing $1$ from `initBoard n` creates
an $A$-situation and gives a win for Player $A$. -/
private lemma aWins_of_eq_mul_add_one_even {n d q : ℕ} (hd : 3 ≤ d) (hq_pos : 1 ≤ q)
    (hq_even : Even q) (hn : n = q * d + 1) : AWins n d := by
  have hd_pos : 0 < d := by omega
  have hcnt : ∀ r < d, resCount d (initBoard n) r = if r = 1 then q + 1 else q := by
    intro r hr
    rw [resCount_initBoard_of_eq_mul_add hn (by omega) hr]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · rw [ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ 1)), ite_eq_right hr1]
  have hqd_ge : d ≤ q * d := Nat.le_mul_of_pos_left d hq_pos
  have h1_mem : (1 : ℕ) ∈ initBoard n := by rw [mem_initBoard]; omega
  have hcard : 3 ≤ (initBoard n).card := by rw [card_initBoard]; omega
  refine aWinsFrom_A_of_exists_erase_isASituation hd_pos hcard ⟨1, h1_mem, ?_⟩
  refine isASituation_erase_of_single_excess (by omega : 1 < d) h1_mem
    (Nat.mod_eq_of_lt (by omega)) ?_ ?_
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
    rw [hcnt r hrd, hcnt (d - r) (by omega)]
    by_cases hr1 : r = 1
    · subst hr1; simp [show d - 1 ≠ 1 by omega]
    · by_cases hr2 : r = d - 1
      · subst hr2; simp [hr1, show d - (d - 1) = 1 by omega]
      · simp [hr1, hr2, show d - r ≠ 1 by omega]
  · intro r hrI
    have hrd : r < d := mem_selfInvRes_lt hd_pos hrI
    have hr1 : r ≠ 1 := by
      rintro rfl
      have hself := (mem_selfInvRes_iff_eq_sub hrd).mp hrI
      omega
    rw [ite_eq_right hr1, hcnt r hrd, ite_eq_right hr1]
    exact hq_even

/-- When $d \geq 3$, $q \geq 1$ is odd, and $n = q d + (d - 1)$, erasing $d$ from `initBoard n`
creates an $A$-situation and gives a win for Player $A$. -/
private lemma aWins_of_eq_mul_add_pred_odd {n d q : ℕ} (hd : 3 ≤ d) (hq_pos : 1 ≤ q)
    (hq_odd : Odd q) (hn : n = q * d + (d - 1)) : AWins n d := by
  have hd_pos : 0 < d := by omega
  have hcnt : ∀ r < d, resCount d (initBoard n) r = if r = 0 then q else q + 1 := by
    intro r hr
    rw [resCount_initBoard_of_eq_mul_add hn (by omega) hr]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [ite_eq_left (by omega : 1 ≤ r ∧ r ≤ d - 1), ite_eq_right hr0]
  have hd_le : d ≤ q * d := Nat.le_mul_of_pos_left d hq_pos
  have hd_mem : d ∈ initBoard n := by rw [mem_initBoard]; omega
  have hcard : 3 ≤ (initBoard n).card := by rw [card_initBoard]; omega
  refine aWinsFrom_A_of_exists_erase_isASituation hd_pos hcard ⟨d, hd_mem, ?_⟩
  refine isASituation_erase_of_single_excess hd_pos hd_mem (Nat.mod_self d) ?_ ?_
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
    rw [ite_eq_right hr0, ite_eq_right (by omega : r ≠ d - 0), hcnt r hrd,
        hcnt (d - r) (by omega), ite_eq_right hr0, ite_eq_right (by omega : d - r ≠ 0)]
  · intro r hrI
    have hrd : r < d := mem_selfInvRes_lt hd_pos hrI
    by_cases hr0 : r = 0
    · subst hr0
      rw [ite_eq_left rfl, hcnt 0 hd_pos, ite_eq_left rfl]
      exact hq_odd
    · rw [ite_eq_right hr0, hcnt r hrd, ite_eq_right hr0]
      exact Odd.add_one hq_odd

/-- When $d \geq 4$ is even, $q \geq 3$ is odd, and $n = q d + 1$, Player $A$ wins $Z(n, d)$ via
the $\{0, 1, d / 2\}$-strategy. -/
private lemma aWins_of_xyz_zero_one_half {n d q : ℕ} (hd : 4 ≤ d) (hd_even : Even d)
    (hq3 : 3 ≤ q) (hq_odd : Odd q) (hn : n = q * d + 1) : AWins n d := by
  have hd_pos : 0 < d := by omega
  have hI : selfInvRes d = {0, d / 2} := selfInvRes_of_even hd_even
  have hhalf : 2 * (d / 2) = d := by obtain ⟨c, rfl⟩ := hd_even; omega
  have hcnt : ∀ r < d, resCount d (initBoard n) r = if r = 1 then q + 1 else q := by
    intro r hr
    rw [resCount_initBoard_of_eq_mul_add hn (by omega) hr]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · rw [ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ 1)), ite_eq_right hr1]
  have hi_mem : ∀ i, (i = 0 ∨ i = 1 ∨ i = d / 2) → i ∈ selfInvRes d → i = 0 ∨ i = d / 2 := by
    intro i hi hiI
    rw [hI] at hiI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiI
    exact hiI
  refine aWinsFrom_of_isXYZSituation (by omega) (x := 0) (y := 1) (z := d / 2) ?_
  rw [isXYZSituation_def]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hrd _ hr0 hr1 _ _ hrsub1 _
    rw [hcnt r hrd, hcnt (d - r) (by omega), ite_eq_right hr1,
        ite_eq_right (by omega : d - r ≠ 1)]
  · intro r hrI h0 _ hhalf_ne
    rw [hI] at hrI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrI
    omega
  · intro s hs hsI
    rcases hs with rfl | rfl | rfl
    · exact False.elim (hsI (zero_mem_selfInvRes d))
    · rw [hcnt 1 (by omega), hcnt (d - 1) (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
    · exact False.elim (hsI (half_mem_selfInvRes hd_even))
  · intro i hi hiI
    rcases hi_mem i hi hiI with rfl | rfl
    · rw [hcnt 0 hd_pos, ite_eq_right (by omega)]; exact hq_odd
    · rw [hcnt (d / 2) (by omega), ite_eq_right (by omega)]; exact hq_odd
  · exact Or.inl (zero_mem_selfInvRes d)
  · intro i hi hiI
    rcases hi_mem i hi hiI with rfl | rfl
    · rw [hcnt 0 hd_pos, ite_eq_right (by omega)]; exact hq3
    · rw [hcnt (d / 2) (by omega), ite_eq_right (by omega)]; exact hq3

/-- When $d \geq 6$ is even, $q \geq 2$ is even, and $n = q d + (d - 3)$, Player $A$ wins $Z(n, d)$
via the $\{1, 2, d / 2\}$-strategy. -/
private lemma aWins_of_xyz_one_two_half {n d q : ℕ} (hd : 6 ≤ d) (hd_even : Even d)
    (hq2 : 2 ≤ q) (hq_even : Even q) (hn : n = q * d + (d - 3)) : AWins n d := by
  have hd_pos : 0 < d := by omega
  have hI : selfInvRes d = {0, d / 2} := selfInvRes_of_even hd_even
  have hhalf : 2 * (d / 2) = d := by obtain ⟨c, rfl⟩ := hd_even; omega
  have hcnt := fun r (hr : r < d) ↦ resCount_initBoard_of_eq_mul_add hn (by omega) hr
  have hi_half : ∀ i, (i = 1 ∨ i = 2 ∨ i = d / 2) → i ∈ selfInvRes d → i = d / 2 := by
    intro i hi hiI
    rw [hI] at hiI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiI
    omega
  refine aWinsFrom_of_isXYZSituation (by omega) (x := 1) (y := 2) (z := d / 2) ?_
  rw [isXYZSituation_def]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hrd hrI hr1 hr2 _ hrsub1 hrsub2 _
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
    rw [hcnt r hrd, hcnt (d - r) (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · intro r hrI _ _ hhalf_ne
    rw [hI] at hrI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrI
    rcases hrI with rfl | rfl
    · rw [hcnt 0 hd_pos, ite_eq_right (by omega)]; exact hq_even
    · exact False.elim (hhalf_ne rfl)
  · intro s hs hsI
    rcases hs with rfl | rfl | rfl
    · rw [hcnt 1 (by omega), hcnt (d - 1) (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [hcnt 2 (by omega), hcnt (d - 2) (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega)]
    · exact False.elim (hsI (half_mem_selfInvRes hd_even))
  · intro i hi hiI
    rw [hi_half i hi hiI, hcnt (d / 2) (by omega), ite_eq_left (by omega)]
    exact Even.add_one hq_even
  · exact Or.inr (Or.inr (half_mem_selfInvRes hd_even))
  · intro i hi hiI
    rw [hi_half i hi hiI, hcnt (d / 2) (by omega), ite_eq_left (by omega)]
    omega

/-- When $d \geq 5$, $q \geq 3$ is odd, and $n = q d + m$ with either ($d$ odd and $m = 2$) or
($d \geq 6$ and $m = d - 3$), Player $A$ wins $Z(n, d)$ via the $\{0, 1, 2\}$-strategy. -/
private lemma aWins_of_xyz_zero_one_two {n d q m : ℕ} (hd : 5 ≤ d) (hq3 : 3 ≤ q)
    (hq_odd : Odd q) (hn : n = q * d + m)
    (hm : (Odd d ∧ m = 2) ∨ (6 ≤ d ∧ m = d - 3)) : AWins n d := by
  have hm_bd : 2 ≤ m ∧ m + 2 < d := by rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hcnt := fun r (hr : r < d) ↦ resCount_initBoard_of_eq_mul_add hn (by omega) hr
  have hi_zero : ∀ i, (i = 0 ∨ i = 1 ∨ i = 2) → i ∈ selfInvRes d → i = 0 := by
    intro i hi hiI
    have hself := (mem_selfInvRes_iff_eq_sub (by omega : i < d)).mp hiI
    omega
  refine aWinsFrom_of_isXYZSituation (by omega) (x := 0) (y := 1) (z := 2) ?_
  rw [isXYZSituation_def]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hrd _ hr0 hr1 hr2 _ hrsub1 hrsub2
    rw [hcnt r hrd, hcnt (d - r) (by omega)]
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · intro r hrI h0 _ _
    have hrd : r < d := mem_selfInvRes_lt (by omega) hrI
    have hr_sub : r = d - r := by
      rcases (mem_selfInvRes_iff_eq_sub hrd).mp hrI with rfl | h
      · exact False.elim (h0 rfl)
      · exact h
    rcases hm with ⟨hd_odd, _⟩ | ⟨_, rfl⟩
    · obtain ⟨c, hc⟩ := hd_odd; omega
    · rw [hcnt r hrd, ite_eq_left (by omega)]
      exact Odd.add_one hq_odd
  · intro s hs hsI
    rcases hs with rfl | rfl | rfl
    · exact False.elim (hsI (zero_mem_selfInvRes d))
    · rw [hcnt 1 (by omega), hcnt (d - 1) (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [hcnt 2 (by omega), hcnt (d - 2) (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega)]
  · intro i hi hiI
    rw [hi_zero i hi hiI, hcnt 0 (by omega), ite_eq_right (by omega)]
    exact hq_odd
  · exact Or.inl (zero_mem_selfInvRes d)
  · intro i hi hiI
    rw [hi_zero i hi hiI, hcnt 0 (by omega), ite_eq_right (by omega)]
    exact hq3

/-! ### Small fixed divisors ($2 \leq d \leq 6$) -/

/-- On a three-element board $\{a, b, c\}$ with $2 \mid (b + c)$, removing $a$ wins immediately
for Player $A$ at divisor $2$. -/
private lemma aWinsFrom_two_of_triple {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdvd : 2 ∣ (b + c)) : AWinsFrom 2 {a, b, c} .A := by
  have hnotMem : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
  have hcard3 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_pair hbc]
  have hE : ({a, b, c} : Finset ℕ).erase a = {b, c} := Finset.erase_insert hnotMem
  refine .stepA (by omega) (Finset.mem_insert_self a {b, c}) (.term ?_ ?_)
  · rw [hE, Finset.card_pair hbc]
  · rw [hE, Finset.sum_pair hbc]; exact hdvd

/-- From any odd-cardinality board $|M| = 2k + 3$ with Player $A$ to move, Player $A$ can force a
win at divisor $d = 2$. -/
private lemma aWinsFrom_two_of_odd_card :
    ∀ k, ∀ (M : Finset ℕ), M.card = 2 * k + 3 → AWinsFrom 2 M .A := by
  intro k
  induction k with
  | zero =>
    intro M hcard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have hpair : (2 ∣ (y + z)) ∨ (2 ∣ (x + z)) ∨ (2 ∣ (x + y)) := by omega
    rcases hpair with h1 | h2 | h3
    · exact aWinsFrom_two_of_triple hxy hxz hyz h1
    · rw [Finset.insert_comm x y {z}]
      exact aWinsFrom_two_of_triple hxy.symm hyz hxz h2
    · have hperm : ({x, y, z} : Finset ℕ) = {z, x, y} := by
        ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hperm]
      exact aWinsFrom_two_of_triple hxz.symm hyz.symm hxy h3
  | succ k ih =>
    intro M hcard
    obtain ⟨a, ha⟩ : M.Nonempty := Finset.card_pos.mp (by omega)
    refine .stepA (by omega) ha (.stepB ?_ fun b hb ↦ ?_)
    · rw [Finset.card_erase_of_mem ha]; omega
    · refine ih ((M.erase a).erase b) ?_
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hcard]; omega

/-- For every odd natural number $n \geq 5$ and divisor $d \in \{2, 3\}$, Player $A$ has a winning
strategy in the game $Z(n, d)$. -/
theorem aWins_of_d_two_three {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd : d = 2 ∨ d = 3) : AWins n d := by
  rcases hd with rfl | rfl
  · obtain ⟨k, rfl⟩ := hn_odd
    have hk : 1 ≤ k := by omega
    refine aWinsFrom_two_of_odd_card (k - 1) (initBoard (2 * k + 1)) ?_
    rw [card_initBoard]; omega
  · have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact AWins.of_dvd (Nat.dvd_of_mod_eq_zero h0)
        (aWins_of_d_mem_basic hn_ge hn_odd (Or.inr (Or.inr (Or.inl rfl))))
    · exact AWins.of_dvd (by omega : 3 ∣ (n + 2))
        (aWins_of_d_mem_basic hn_ge hn_odd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact AWins.of_dvd (by omega : 3 ∣ (n + 1))
        (aWins_of_d_mem_basic hn_ge hn_odd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- For every odd natural number $n \geq 11$, Player $A$ has a winning strategy in $Z(n, 4)$. -/
private lemma aWins_of_d_eq_four {n : ℕ} (hn_ge : 11 ≤ n) (hn_odd : Odd n) : AWins n 4 := by
  have hn5 : 5 ≤ n := by omega
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨m, rfl⟩ := hn_odd; omega
  rcases hmod with h1 | h3
  · set k := n / 4
    by_cases hk : Even k
    · obtain ⟨j, hj⟩ := hk
      exact AWins.of_dvd ⟨j, by omega⟩ (aWins_of_d_mem_basic hn5 hn_odd (Or.inl rfl))
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk
      have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := hk_odd; omega
      exact aWins_of_xyz_zero_one_half (by omega) ⟨2, rfl⟩ hk3 hk_odd (by omega : n = k * 4 + 1)
  · exact AWins.of_dvd (by omega : 4 ∣ (n + 1))
      (aWins_of_d_mem_basic hn5 hn_odd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- For every odd natural number $n \geq 11$, Player $A$ has a winning strategy in $Z(n, 5)$. -/
private lemma aWins_of_d_eq_five {n : ℕ} (hn_ge : 11 ≤ n) (hn_odd : Odd n) : AWins n 5 := by
  have hn5 : 5 ≤ n := by omega
  have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4
  · exact AWins.of_dvd (by omega : 5 ∣ n)
      (aWins_of_d_mem_basic hn5 hn_odd (Or.inr (Or.inr (Or.inl rfl))))
  · have hdvd : 5 ∣ ((n - 1) / 2) := by obtain ⟨m, rfl⟩ := hn_odd; exact ⟨m / 5, by omega⟩
    exact AWins.of_dvd hdvd (aWins_of_d_mem_basic hn5 hn_odd (Or.inl rfl))
  · set k := n / 5
    have hk_odd : Odd k := by obtain ⟨m, hm⟩ := hn_odd; exact ⟨(k - 1) / 2, by omega⟩
    have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := hk_odd; omega
    exact aWins_of_xyz_zero_one_two (by omega) hk3 hk_odd (by omega : n = k * 5 + 2)
      (Or.inl ⟨⟨2, rfl⟩, rfl⟩)
  · exact AWins.of_dvd (by omega : 5 ∣ (n + 2))
      (aWins_of_d_mem_basic hn5 hn_odd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact AWins.of_dvd (by omega : 5 ∣ (n + 1))
      (aWins_of_d_mem_basic hn5 hn_odd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- For every odd natural number $n \geq 11$, Player $A$ has a winning strategy in $Z(n, 6)$. -/
private lemma aWins_of_d_eq_six {n : ℕ} (hn_ge : 11 ≤ n) (hn_odd : Odd n) : AWins n 6 := by
  have hn5 : 5 ≤ n := by omega
  have hmod : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by obtain ⟨m, rfl⟩ := hn_odd; omega
  rcases hmod with h1 | h3 | h5
  · set k := n / 6
    by_cases hk : Even k
    · exact aWins_of_eq_mul_add_one_even (by omega) (by omega) hk (by omega : n = k * 6 + 1)
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk
      have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := hk_odd; omega
      exact aWins_of_xyz_zero_one_half (by omega) ⟨3, rfl⟩ hk3 hk_odd (by omega : n = k * 6 + 1)
  · set k := n / 6
    by_cases hk : Even k
    · have hk2 : 2 ≤ k := by obtain ⟨j, hj⟩ := hk; omega
      exact aWins_of_xyz_one_two_half (by omega) ⟨3, rfl⟩ hk2 hk
        (by omega : n = k * 6 + (6 - 3))
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk
      have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := hk_odd; omega
      exact aWins_of_xyz_zero_one_two (by omega) hk3 hk_odd (by omega : n = k * 6 + (6 - 3))
        (Or.inr ⟨by omega, rfl⟩)
  · exact AWins.of_dvd (by omega : 6 ∣ (n + 1))
      (aWins_of_d_mem_basic hn5 hn_odd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- For every odd natural number $n \geq 11$ and divisor $d \in \{2, 3, 4, 5, 6\}$, Player $A$ has
a winning strategy in the game $Z(n, d)$. -/
theorem aWins_of_d_le_six {n d : ℕ} (hn_ge : 11 ≤ n) (hn_odd : Odd n)
    (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) : AWins n d := by
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact aWins_of_d_two_three (by omega) hn_odd (Or.inl rfl)
  · exact aWins_of_d_two_three (by omega) hn_odd (Or.inr rfl)
  · exact aWins_of_d_eq_four hn_ge hn_odd
  · exact aWins_of_d_eq_five hn_ge hn_odd
  · exact aWins_of_d_eq_six hn_ge hn_odd

/-! ### Infinite winning families for fixed divisors $d \geq 7$ -/

/-- For even $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z(k d - 1, d)$. -/
private lemma aWins_of_even_mul_sub_one {d k : ℕ} (hd : 7 ≤ d) (hd_even : Even d) (hk : 1 ≤ k) :
    AWins (k * d - 1) d := by
  have hd8 : 8 ≤ d := by obtain ⟨m, rfl⟩ := hd_even; omega
  have hd_pos : 0 < d := by omega
  have hsplit : k * d - 1 = (k - 1) * d + (d - 1) := by
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have hmul : (k' + 1) * d = k' * d + d := by ring
      omega
  by_cases hk_even : Even k
  · have hk2 : 2 ≤ k := by obtain ⟨j, rfl⟩ := hk_even; omega
    have hq_odd : Odd (k - 1) := by obtain ⟨j, rfl⟩ := hk_even; exact ⟨j - 1, by omega⟩
    exact aWins_of_eq_mul_add_pred_odd (by omega) (by omega) hq_odd hsplit
  · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
    have hI : selfInvRes d = {0, d / 2} := selfInvRes_of_even hd_even
    have hhalf : 2 * (d / 2) = d := by obtain ⟨m, rfl⟩ := hd_even; omega
    have hcnt : ∀ r < d, resCount d (initBoard (k * d - 1)) r = if r = 0 then k - 1 else k := by
      intro r hr
      rw [resCount_initBoard_of_eq_mul_add hsplit (by omega) hr]
      by_cases h0 : r = 0
      · subst h0; simp
      · rw [ite_eq_left (by omega : 1 ≤ r ∧ r ≤ d - 1), ite_eq_right h0]
        omega
    have hkd_ge : d ≤ k * d := Nat.le_mul_of_pos_left d hk
    have hhalf_mem : d / 2 ∈ initBoard (k * d - 1) := by rw [mem_initBoard]; omega
    have hcard : 3 ≤ (initBoard (k * d - 1)).card := by rw [card_initBoard]; omega
    refine aWinsFrom_A_of_exists_erase_isASituation hd_pos hcard ⟨d / 2, hhalf_mem, ?_⟩
    refine isASituation_erase_of_single_excess (by omega : d / 2 < d) hhalf_mem
      (Nat.mod_eq_of_lt (by omega)) ?_ ?_
    · intro r hrd hrI
      have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
      have hne_half : r ≠ d / 2 := fun h ↦ hrI (h ▸ half_mem_selfInvRes hd_even)
      rw [ite_eq_right hne_half, ite_eq_right (by omega : r ≠ d - d / 2), hcnt r hrd,
          hcnt (d - r) (by omega), ite_eq_right hr0, ite_eq_right (by omega : d - r ≠ 0)]
    · intro r hrI
      rw [hI] at hrI
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrI
      rcases hrI with rfl | rfl
      · rw [ite_eq_right (by omega : (0 : ℕ) ≠ d / 2), hcnt 0 hd_pos, ite_eq_left rfl]
        obtain ⟨j, rfl⟩ := hk_odd; exact ⟨j, by omega⟩
      · rw [ite_eq_left rfl, hcnt (d / 2) (by omega), ite_eq_right (by omega : d / 2 ≠ 0)]
        exact hk_odd

/-- For even $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z((k + 1) d + 1, d)$. -/
private lemma aWins_of_even_succ_mul_add_one {d k : ℕ} (hd : 7 ≤ d) (hd_even : Even d)
    (hk : 1 ≤ k) : AWins ((k + 1) * d + 1) d := by
  by_cases hk_even : Even k
  · have hk2 : 2 ≤ k := by obtain ⟨j, rfl⟩ := hk_even; omega
    exact aWins_of_xyz_zero_one_half (by omega) hd_even (by omega) (Even.add_one hk_even) rfl
  · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
    exact aWins_of_eq_mul_add_one_even (by omega) (by omega) (Odd.add_one hk_odd) rfl

/-- For even $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z((k + 3) d - 3, d)$. -/
private lemma aWins_of_even_add_three_mul_sub_three {d k : ℕ} (hd : 7 ≤ d) (hd_even : Even d)
    (hk : 1 ≤ k) : AWins ((k + 3) * d - 3) d := by
  have hsplit : (k + 3) * d - 3 = (k + 2) * d + (d - 3) := by
    have hmul : (k + 3) * d = (k + 2) * d + d := by ring
    omega
  by_cases hk_even : Even k
  · have hq_even : Even (k + 2) := by obtain ⟨j, rfl⟩ := hk_even; exact ⟨j + 1, by omega⟩
    exact aWins_of_xyz_one_two_half (by omega) hd_even (by omega) hq_even hsplit
  · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
    have hq_odd : Odd (k + 2) := by obtain ⟨j, rfl⟩ := hk_odd; exact ⟨j + 1, by omega⟩
    exact aWins_of_xyz_zero_one_two (by omega) (by omega) hq_odd hsplit
      (Or.inr ⟨by omega, rfl⟩)

/-- For every even divisor $d \geq 7$ and natural number $k \geq 1$, every board size
$n \in \{k d - 1, (k + 1) d + 1, (k + 3) d - 3\}$ satisfies $5 \leq n$ and is odd. -/
theorem odd_and_five_le_of_even_divisor_family {d k n : ℕ} (hd : 7 ≤ d) (hd_even : Even d)
    (hk : 1 ≤ k) (hn : n = k * d - 1 ∨ n = (k + 1) * d + 1 ∨ n = (k + 3) * d - 3) :
    5 ≤ n ∧ Odd n := by
  obtain ⟨m, rfl⟩ := hd_even
  have hm : 4 ≤ m := by omega
  rcases hn with rfl | rfl | rfl
  · have hge : 8 ≤ k * (m + m) := by
      have hle := Nat.mul_le_mul hk (by omega : 8 ≤ m + m)
      omega
    have heq : k * (m + m) = 2 * (k * m) := by ring
    exact ⟨by omega, ⟨k * m - 1, by omega⟩⟩
  · have hge : 16 ≤ (k + 1) * (m + m) := by
      have hle := Nat.mul_le_mul (by omega : 2 ≤ k + 1) (by omega : 8 ≤ m + m)
      omega
    have heq : (k + 1) * (m + m) = 2 * ((k + 1) * m) := by ring
    exact ⟨by omega, ⟨(k + 1) * m, by omega⟩⟩
  · have hge : 32 ≤ (k + 3) * (m + m) := by
      have hle := Nat.mul_le_mul (by omega : 4 ≤ k + 3) (by omega : 8 ≤ m + m)
      omega
    have heq : (k + 3) * (m + m) = 2 * ((k + 3) * m) := by ring
    exact ⟨by omega, ⟨(k + 3) * m - 2, by omega⟩⟩

/-- For every even divisor $d \geq 7$ and natural number $k \geq 1$, Player $A$ has a winning
strategy in the game $Z(n, d)$ whenever $n \in \{k d - 1, (k + 1) d + 1, (k + 3) d - 3\}$. -/
theorem aWins_of_even_divisor_family {d k n : ℕ} (hd : 7 ≤ d) (hd_even : Even d) (hk : 1 ≤ k)
    (hn : n = k * d - 1 ∨ n = (k + 1) * d + 1 ∨ n = (k + 3) * d - 3) : AWins n d := by
  rcases hn with rfl | rfl | rfl
  · exact aWins_of_even_mul_sub_one hd hd_even hk
  · exact aWins_of_even_succ_mul_add_one hd hd_even hk
  · exact aWins_of_even_add_three_mul_sub_three hd hd_even hk

/-- For odd $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z((2k - 1) d - 2, d)$. -/
private lemma aWins_of_odd_odd_mul_sub_two {d k : ℕ} (hd : 7 ≤ d) (hd_odd : Odd d) (hk : 1 ≤ k) :
    AWins ((2 * k - 1) * d - 2) d := by
  have hd_pos : 0 < d := by omega
  have hI : selfInvRes d = {0} := selfInvRes_of_odd hd_odd
  have hsplit : (2 * k - 1) * d - 2 = (2 * k - 2) * d + (d - 2) := by
    cases k with
    | zero => omega
    | succ k' =>
      have ha : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
      have hb : 2 * (k' + 1) - 2 = 2 * k' := by omega
      rw [ha, hb]
      have hmul : (2 * k' + 1) * d = 2 * k' * d + d := by ring
      omega
  have hcnt : ∀ r < d, resCount d (initBoard ((2 * k - 1) * d - 2)) r =
      if r = 0 ∨ r = d - 1 then 2 * k - 2 else 2 * k - 1 := by
    intro r hr
    rw [resCount_initBoard_of_eq_mul_add hsplit (by omega) hr]
    by_cases h0 : r = 0
    · rw [ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ d - 2)), ite_eq_left (Or.inl h0)]
    · by_cases h1 : r = d - 1
      · rw [ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ d - 2)), ite_eq_left (Or.inr h1)]
      · rw [ite_eq_left (by omega : 1 ≤ r ∧ r ≤ d - 2),
            ite_eq_right (by tauto : ¬ (r = 0 ∨ r = d - 1))]
        omega
  have hprod_ge : d ≤ (2 * k - 1) * d := Nat.le_mul_of_pos_left d (by omega)
  have h1_mem : (1 : ℕ) ∈ initBoard ((2 * k - 1) * d - 2) := by rw [mem_initBoard]; omega
  have hcard : 3 ≤ (initBoard ((2 * k - 1) * d - 2)).card := by rw [card_initBoard]; omega
  refine aWinsFrom_A_of_exists_erase_isASituation hd_pos hcard ⟨1, h1_mem, ?_⟩
  refine isASituation_erase_of_single_excess (by omega : 1 < d) h1_mem
    (Nat.mod_eq_of_lt (by omega)) ?_ ?_
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
    rw [hcnt r hrd, hcnt (d - r) (by omega)]
    by_cases hr1 : r = 1
    · subst hr1
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ ((1 : ℕ) = 0 ∨ 1 = d - 1)),
          ite_eq_left (Or.inr rfl)]
      omega
    · by_cases hr2 : r = d - 1
      · subst hr2
        rw [ite_eq_right hr1, ite_eq_left rfl, ite_eq_left (Or.inr rfl),
            ite_eq_right (by omega : ¬ (d - (d - 1) = 0 ∨ d - (d - 1) = d - 1))]
        omega
      · rw [ite_eq_right hr1, ite_eq_right hr2,
            ite_eq_right (by omega : ¬ (r = 0 ∨ r = d - 1)),
            ite_eq_right (by omega : ¬ (d - r = 0 ∨ d - r = d - 1))]
  · intro r hrI
    rw [hI, Finset.mem_singleton] at hrI
    subst hrI
    rw [ite_eq_right (by omega : (0 : ℕ) ≠ 1), hcnt 0 hd_pos, ite_eq_left (Or.inl rfl)]
    exact ⟨k - 1, by omega⟩

/-- For odd $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z((2k - 1) d, d)$. -/
private lemma aWins_of_odd_odd_mul {d k : ℕ} (hd : 7 ≤ d) (hd_odd : Odd d) (hk : 1 ≤ k) :
    AWins ((2 * k - 1) * d) d := by
  have hprod_ge : d ≤ (2 * k - 1) * d := Nat.le_mul_of_pos_left d (by omega)
  have hn_odd : Odd ((2 * k - 1) * d) := Odd.mul ⟨k - 1, by omega⟩ hd_odd
  exact AWins.of_dvd (dvd_mul_left d (2 * k - 1))
    (aWins_of_d_mem_basic (by omega) hn_odd (Or.inr (Or.inr (Or.inl rfl))))

/-- For $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z(2 k d - 1, d)$. -/
private lemma aWins_of_odd_even_mul_sub_one {d k : ℕ} (hd : 7 ≤ d) (hk : 1 ≤ k) :
    AWins (2 * k * d - 1) d := by
  have hsplit : 2 * k * d - 1 = (2 * k - 1) * d + (d - 1) := by
    cases k with
    | zero => omega
    | succ k' =>
      have ha : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
      rw [ha]
      have hmul : 2 * (k' + 1) * d = (2 * k' + 1) * d + d := by ring
      omega
  exact aWins_of_eq_mul_add_pred_odd (by omega) (by omega) ⟨k - 1, by omega⟩ hsplit

/-- For $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z(2 k d + 1, d)$. -/
private lemma aWins_of_odd_even_mul_add_one {d k : ℕ} (hd : 7 ≤ d) (hk : 1 ≤ k) :
    AWins (2 * k * d + 1) d :=
  aWins_of_eq_mul_add_one_even (by omega) (by omega) ⟨k, by omega⟩ rfl

/-- For odd $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z((2k + 1) d + 2, d)$. -/
private lemma aWins_of_odd_odd_mul_add_two {d k : ℕ} (hd : 7 ≤ d) (hd_odd : Odd d) (hk : 1 ≤ k) :
    AWins ((2 * k + 1) * d + 2) d :=
  aWins_of_xyz_zero_one_two (by omega) (by omega) ⟨k, rfl⟩ rfl (Or.inl ⟨hd_odd, rfl⟩)

/-- For $d \geq 7$ and $k \geq 1$, Player $A$ wins $Z((k + 1)(2d) - 3, d)$. -/
private lemma aWins_of_odd_succ_two_mul_sub_three {d k : ℕ} (hd : 7 ≤ d) (hk : 1 ≤ k) :
    AWins ((k + 1) * (2 * d) - 3) d := by
  have hsplit : (k + 1) * (2 * d) - 3 = (2 * k + 1) * d + (d - 3) := by
    have hmul : (k + 1) * (2 * d) = (2 * k + 1) * d + d := by ring
    omega
  exact aWins_of_xyz_zero_one_two (by omega) (by omega) ⟨k, rfl⟩ hsplit
    (Or.inr ⟨by omega, rfl⟩)

/-- For every odd divisor $d \geq 7$ and natural number $k \geq 1$, every board size
$n \in \{(2k - 1) d - 2, (2k - 1) d, 2 k d - 1, 2 k d + 1, (2k + 1) d + 2, (k + 1)(2d) - 3\}$
satisfies $5 \leq n$ and is odd. -/
theorem odd_and_five_le_of_odd_divisor_family {d k n : ℕ} (hd : 7 ≤ d) (hd_odd : Odd d)
    (hk : 1 ≤ k)
    (hn : n = (2 * k - 1) * d - 2 ∨ n = (2 * k - 1) * d ∨ n = 2 * k * d - 1 ∨
      n = 2 * k * d + 1 ∨ n = (2 * k + 1) * d + 2 ∨ n = (k + 1) * (2 * d) - 3) :
    5 ≤ n ∧ Odd n := by
  have hodd_sub : Odd ((2 * k - 1) * d) := Odd.mul ⟨k - 1, by omega⟩ hd_odd
  have hge_sub : 7 ≤ (2 * k - 1) * d := by
    have hle := Nat.mul_le_mul (by omega : 1 ≤ 2 * k - 1) hd
    omega
  have hodd_add : Odd ((2 * k + 1) * d) := Odd.mul ⟨k, rfl⟩ hd_odd
  have hge_add : 21 ≤ (2 * k + 1) * d := by
    have hle := Nat.mul_le_mul (by omega : 3 ≤ 2 * k + 1) hd
    omega
  have hge_even : 14 ≤ 2 * k * d := by
    have hle := Nat.mul_le_mul (by omega : 2 ≤ 2 * k) hd
    omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, ht⟩ := hodd_sub
    exact ⟨by omega, ⟨t - 1, by omega⟩⟩
  · exact ⟨by omega, hodd_sub⟩
  · have heq : 2 * k * d = 2 * (k * d) := by ring
    exact ⟨by omega, ⟨k * d - 1, by omega⟩⟩
  · have heq : 2 * k * d = 2 * (k * d) := by ring
    exact ⟨by omega, ⟨k * d, by omega⟩⟩
  · obtain ⟨t, ht⟩ := hodd_add
    exact ⟨by omega, ⟨t + 1, by omega⟩⟩
  · have hge6 : 28 ≤ (k + 1) * (2 * d) := by
      have hle := Nat.mul_le_mul (by omega : 2 ≤ k + 1) (by omega : 14 ≤ 2 * d)
      omega
    have heq : (k + 1) * (2 * d) = 2 * ((k + 1) * d) := by ring
    exact ⟨by omega, ⟨(k + 1) * d - 2, by omega⟩⟩

/-- For every odd divisor $d \geq 7$ and natural number $k \geq 1$, Player $A$ has a winning
strategy in the game $Z(n, d)$ whenever
$n \in \{(2k - 1) d - 2, (2k - 1) d, 2 k d - 1, 2 k d + 1, (2k + 1) d + 2, (k + 1)(2d) - 3\}$. -/
theorem aWins_of_odd_divisor_family {d k n : ℕ} (hd : 7 ≤ d) (hd_odd : Odd d) (hk : 1 ≤ k)
    (hn : n = (2 * k - 1) * d - 2 ∨ n = (2 * k - 1) * d ∨ n = 2 * k * d - 1 ∨
      n = 2 * k * d + 1 ∨ n = (2 * k + 1) * d + 2 ∨ n = (k + 1) * (2 * d) - 3) :
    AWins n d := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact aWins_of_odd_odd_mul_sub_two hd hd_odd hk
  · exact aWins_of_odd_odd_mul hd hd_odd hk
  · exact aWins_of_odd_even_mul_sub_one hd hk
  · exact aWins_of_odd_even_mul_add_one hd hk
  · exact aWins_of_odd_odd_mul_add_two hd hd_odd hk
  · exact aWins_of_odd_succ_two_mul_sub_three hd hk

end Papers.arxiv_2508_00246
