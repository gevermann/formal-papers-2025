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

/-!
# Zahlenschlacht: The $\{x, y, z\}$-Strategy

Formalization of the explicit $\{x, y, z\}$-strategy and its sufficient residue-count criterion
for Player $A$ from Section 3.1 of Tim Rammenstein, *On the Existence of Optimal Strategies in a
Combinatorial Game* (`arXiv:2508.00246v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00246.AWinsByYZPhaseState`,
  `Papers.arxiv_2508_00246.AWinsByYZPhase`,
  `Papers.arxiv_2508_00246.AWinsByYZPhase.symm`,
  `Papers.arxiv_2508_00246.AWinsByYZPhase.to_aWinsFrom`: explicit state-indexed two-residue
  continuation phase of the $\{x, y, z\}$-strategy after Player $A$'s opening move.
- `Papers.arxiv_2508_00246.AWinsByXYZStrategy`,
  `Papers.arxiv_2508_00246.AWinsByXYZStrategy.to_aWinsFrom`: explicit formulation of Player $A$'s
  $\{x, y, z\}$-strategy on a board $M$.
- `Papers.arxiv_2508_00246.IsXYZSituation`,
  `Papers.arxiv_2508_00246.isXYZSituation_def`,
  `Papers.arxiv_2508_00246.isXYZSituation_iff_meetsACriterion`,
  `Papers.arxiv_2508_00246.isXYZSituation_iff_modRel`: sufficient residue-count conditions for
  the $\{x, y, z\}$-strategy and their equivalence with both the `MeetsACriterion` divisibility
  characterization and the literal `modRel` characterization on subsets of `initBoard n`.
- `Papers.arxiv_2508_00246.aWinsByXYZStrategy_of_isXYZSituation`,
  `Papers.arxiv_2508_00246.aWinsByXYZStrategy_of_modRel`,
  `Papers.arxiv_2508_00246.aWinsFrom_of_isXYZSituation`: under `IsXYZSituation` (or the
  equivalent `modRel` conditions on `M ⊆ initBoard n`), Player $A$ forces a win via the explicit
  $\{x, y, z\}$-strategy.
- `Papers.arxiv_2508_00246.not_isXYZSituation_of_selfInv_lt_three`: contrapositive of the
  self-inverse count lower bound $a_i \geq 3$ for $i \in \{x, y, z\} \cap I_d$.
- `Papers.arxiv_2508_00246.exists_erase_aWinsByYZPhase_of_two_mem_selfInvRes`,
  `Papers.arxiv_2508_00246.exists_erase_selfInv_aWinsFrom_of_isXYZSituation`: when two residues
  in $\{x, y, z\}$ lie in $I_d$, Player $A$ can alternatively open by removing an element with
  either self-inverse residue and still force a win.

## Source correspondence

References are to Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game*, `arXiv:2508.00246v1`
(`Section_3-Optimal_Strategies/Optimal_Strategies.tex`):
- Definition `\label{3.1.6}`: `AWinsByYZPhaseState`, `AWinsByYZPhase`, `AWinsByXYZStrategy`,
  `AWinsByYZPhase.to_aWinsFrom`, `AWinsByXYZStrategy.to_aWinsFrom`.
- Lemma `\label{3.1.7}`:
  `IsXYZSituation`, `isXYZSituation_iff_meetsACriterion`, `isXYZSituation_iff_modRel`,
  `aWinsByXYZStrategy_of_isXYZSituation`, `aWinsByXYZStrategy_of_modRel`,
  `aWinsFrom_of_isXYZSituation`, `not_isXYZSituation_of_selfInv_lt_three`.
- Remark following Lemma `\label{3.1.7}` (`Optimal_Strategies.tex:110`):
  `exists_erase_aWinsByYZPhase_of_two_mem_selfInvRes`,
  `exists_erase_selfInv_aWinsFrom_of_isXYZSituation`.
-/

public section

namespace Papers.arxiv_2508_00246

/-! ### Explicit $\{x, y, z\}$-strategy -/

/-- State-indexed inductive formulation of the two-residue continuation phase of Player $A$'s
$\{x, y, z\}$-strategy with remaining target residues $y$ and $z$:
- `none`: Player $B$ is to move on board $M$ with $|M| > 2$, and every move $b \in M$ transitions
  to `some (b % d)` on $M \setminus \{b\}$.
- `some y` (`hitY`): when Player $B$ first removes an element of residue $y$, Player $A$ removes
  an element $a \in M$ of residue $z$ and wins the resulting $A$-situation via `AWinsByPairing`.
- `some z` (`hitZ`): when Player $B$ first removes an element of residue $z$, Player $A$ removes
  an element $a \in M$ of residue $y$ and wins the resulting $A$-situation via `AWinsByPairing`.
- `some r` (`pairOther`) for $r \notin \{y, z\}$: Player $A$ responds by modular pairing (choosing
  residue $r$ when $r \in I_d$ or $d - r$ when $r \notin I_d$) and returns to `none`. -/
inductive AWinsByYZPhaseState (d y z : ℕ) : Finset ℕ → Option ℕ → Prop
  | stepB {M : Finset ℕ} :
      2 < M.card →
      (∀ b ∈ M, AWinsByYZPhaseState d y z (M.erase b) (some (b % d))) →
      AWinsByYZPhaseState d y z M none
  | hitY {M : Finset ℕ} {a : ℕ} :
      2 < M.card → a ∈ M → a % d = z → AWinsByPairing d (M.erase a) →
      AWinsByYZPhaseState d y z M (some y)
  | hitZ {M : Finset ℕ} {a : ℕ} :
      2 < M.card → a ∈ M → a % d = y → AWinsByPairing d (M.erase a) →
      AWinsByYZPhaseState d y z M (some z)
  | pairOther {M : Finset ℕ} {r a : ℕ} :
      2 < M.card → r ≠ y → r ≠ z → a ∈ M →
      ((r ∈ selfInvRes d ∧ a % d = r) ∨ (r ∉ selfInvRes d ∧ a % d = d - r)) →
      AWinsByYZPhaseState d y z (M.erase a) none →
      AWinsByYZPhaseState d y z M (some r)

/-- Explicit two-residue continuation strategy for Player $A$ from board $M$ with Player $B$ to
move and remaining unbalanced target residues $y$ and $z$. -/
@[expose]
def AWinsByYZPhase (d y z : ℕ) (M : Finset ℕ) : Prop :=
  AWinsByYZPhaseState d y z M none

theorem aWinsByYZPhase_def (d y z : ℕ) (M : Finset ℕ) :
    AWinsByYZPhase d y z M ↔ AWinsByYZPhaseState d y z M none := Iff.rfl

private lemma AWinsByYZPhaseState.symm {d y z : ℕ} {M : Finset ℕ} {st : Option ℕ}
    (h : AWinsByYZPhaseState d z y M st) : AWinsByYZPhaseState d y z M st := by
  induction h with
  | stepB hgt _ ih => exact .stepB hgt fun b hb ↦ ih b hb
  | hitY hgt ha hamod hpair => exact .hitZ hgt ha hamod hpair
  | hitZ hgt ha hamod hpair => exact .hitY hgt ha hamod hpair
  | pairOther hgt hrz hry ha hcond _ ih => exact .pairOther hgt hry hrz ha hcond ih

/-- Symmetry of `AWinsByYZPhase` in the two remaining target residues $y$ and $z$. -/
theorem AWinsByYZPhase.symm {d y z : ℕ} {M : Finset ℕ}
    (h : AWinsByYZPhase d z y M) : AWinsByYZPhase d y z M :=
  AWinsByYZPhaseState.symm h

private lemma AWinsByYZPhaseState.to_aWinsFrom {d y z : ℕ} {M : Finset ℕ} {st : Option ℕ}
    (h : AWinsByYZPhaseState d y z M st) :
    AWinsFrom d M (match st with | none => .B | some _ => .A) := by
  induction h with
  | stepB hgt _ ih => exact .stepB hgt fun b hb ↦ ih b hb
  | hitY hgt ha _ hpair => exact .stepA hgt ha hpair.to_aWinsFrom
  | hitZ hgt ha _ hpair => exact .stepA hgt ha hpair.to_aWinsFrom
  | pairOther hgt _ _ ha _ _ ih => exact .stepA hgt ha ih

/-- Any board from which Player $A$ wins via `AWinsByYZPhase` gives a winning strategy
`AWinsFrom d M .B` for Player $A$ when Player $B$ is to move. -/
theorem AWinsByYZPhase.to_aWinsFrom {d y z : ℕ} {M : Finset ℕ}
    (h : AWinsByYZPhase d y z M) : AWinsFrom d M .B :=
  AWinsByYZPhaseState.to_aWinsFrom h

/-- Explicit $\{x, y, z\}$-strategy for Player $A$ from board $M$ with Player $A$ to move:
Player $A$ first removes an element $a \in M$ whose residue modulo $d$ lies in
$\{x, y, z\} \setminus I_d$, and then wins the resulting two-residue phase via `AWinsByYZPhase` on
the remaining two residues of $\{x, y, z\}$. -/
@[expose]
def AWinsByXYZStrategy (d x y z : ℕ) (M : Finset ℕ) : Prop :=
  2 < M.card ∧ ∃ a ∈ M, a % d ∉ selfInvRes d ∧
    ((a % d = x ∧ AWinsByYZPhase d y z (M.erase a)) ∨
     (a % d = y ∧ AWinsByYZPhase d x z (M.erase a)) ∨
     (a % d = z ∧ AWinsByYZPhase d x y (M.erase a)))

theorem aWinsByXYZStrategy_def (d x y z : ℕ) (M : Finset ℕ) :
    AWinsByXYZStrategy d x y z M ↔
      2 < M.card ∧ ∃ a ∈ M, a % d ∉ selfInvRes d ∧
        ((a % d = x ∧ AWinsByYZPhase d y z (M.erase a)) ∨
         (a % d = y ∧ AWinsByYZPhase d x z (M.erase a)) ∨
         (a % d = z ∧ AWinsByYZPhase d x y (M.erase a))) := Iff.rfl

/-- Any board from which Player $A$ wins via `AWinsByXYZStrategy` gives a winning strategy
`AWinsFrom d M .A` for Player $A$ when Player $A$ is to move. -/
theorem AWinsByXYZStrategy.to_aWinsFrom {d x y z : ℕ} {M : Finset ℕ}
    (h : AWinsByXYZStrategy d x y z M) : AWinsFrom d M .A := by
  rcases h with ⟨hgt, a, ha, _, ⟨_, hyz⟩ | ⟨_, hxz⟩ | ⟨_, hxy⟩⟩
  · exact .stepA hgt ha hyz.to_aWinsFrom
  · exact .stepA hgt ha hxz.to_aWinsFrom
  · exact .stepA hgt ha hxy.to_aWinsFrom

/-! ### Sufficient conditions for the $\{x, y, z\}$-strategy -/

/-- Sufficient residue-count conditions for the $\{x, y, z\}$-strategy on a finite board $M$ modulo
$d$, for pairwise distinct residues $x, y, z < d$:
- Every non-self-inverse residue $r < d$ outside $\{x, y, z, d - x, d - y, d - z\}$ satisfies
  $a_r = a_{d - r}$, and every self-inverse residue $r \in I_d \setminus \{x, y, z\}$ has even
  count $a_r$.
- Every $s \in \{x, y, z\} \setminus I_d$ satisfies $a_s = a_{d - s} + 1$, and every
  $i \in \{x, y, z\} \cap I_d$ has odd count $a_i$.
- At least one of $x, y, z$ belongs to $I_d$, and every $i \in \{x, y, z\} \cap I_d$ satisfies
  $a_i \geq 3$. -/
def IsXYZSituation (d x y z : ℕ) (M : Finset ℕ) : Prop :=
  x < d ∧ y < d ∧ z < d ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  (∀ r < d, r ∉ selfInvRes d →
    r ≠ x → r ≠ y → r ≠ z →
    r ≠ d - x → r ≠ d - y → r ≠ d - z →
    resCount d M r = resCount d M (d - r)) ∧
  (∀ r ∈ selfInvRes d, r ≠ x → r ≠ y → r ≠ z → Even (resCount d M r)) ∧
  (∀ s, (s = x ∨ s = y ∨ s = z) → s ∉ selfInvRes d →
    resCount d M s = resCount d M (d - s) + 1) ∧
  (∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → Odd (resCount d M i)) ∧
  (x ∈ selfInvRes d ∨ y ∈ selfInvRes d ∨ z ∈ selfInvRes d) ∧
  (∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → 3 ≤ resCount d M i)

theorem isXYZSituation_def (d x y z : ℕ) (M : Finset ℕ) :
    IsXYZSituation d x y z M ↔
      x < d ∧ y < d ∧ z < d ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (∀ r < d, r ∉ selfInvRes d →
        r ≠ x → r ≠ y → r ≠ z →
        r ≠ d - x → r ≠ d - y → r ≠ d - z →
        resCount d M r = resCount d M (d - r)) ∧
      (∀ r ∈ selfInvRes d, r ≠ x → r ≠ y → r ≠ z → Even (resCount d M r)) ∧
      (∀ s, (s = x ∨ s = y ∨ s = z) → s ∉ selfInvRes d →
        resCount d M s = resCount d M (d - s) + 1) ∧
      (∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → Odd (resCount d M i)) ∧
      (x ∈ selfInvRes d ∨ y ∈ selfInvRes d ∨ z ∈ selfInvRes d) ∧
      (∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → 3 ≤ resCount d M i) := by rfl

private lemma ne_and_not_dvd_add_iff {d r w : ℕ} (hr : r < d) (hw : w < d) :
    (r ≠ w ∧ ¬ d ∣ (r + w)) ↔ (r ≠ w ∧ r ≠ d - w) := by
  refine and_congr_right fun hrw ↦ not_congr ?_
  rw [dvd_add_iff_mod (by omega : 0 < d), Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hw]
  omega

private lemma not_meetsACriterion_of_eq_or_sub {d x y z : ℕ} {M : Finset ℕ}
    (hnonI_s : ∀ s, (s = x ∨ s = y ∨ s = z) → s ∉ selfInvRes d →
      resCount d M s = resCount d M (d - s) + 1)
    (hI_odd : ∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → Odd (resCount d M i))
    {r w : ℕ} (hr : r < d) (hw : w < d) (hw_mem : w = x ∨ w = y ∨ w = z)
    (hrw : r = w ∨ r = d - w) :
    ¬ MeetsACriterion d M r := by
  have hnot_at_w : ¬ MeetsACriterion d M w := by
    by_cases hwI : w ∈ selfInvRes d
    · rw [meetsACriterion_of_mem_selfInvRes hwI]
      exact Nat.not_even_iff_odd.mpr (hI_odd w hw_mem hwI)
    · rw [meetsACriterion_of_notMem_selfInvRes hwI]
      have heq := hnonI_s w hw_mem hwI
      omega
  rcases hrw with rfl | rfl
  · exact hnot_at_w
  · by_cases hwI : w ∈ selfInvRes d
    · have hw0 : w ≠ 0 := by omega
      have hself := (mem_selfInvRes_iff_eq_sub hw).mp hwI
      have hweq : d - w = w := by omega
      rwa [hweq]
    · have hsub_notI : d - w ∉ selfInvRes d := by
        intro hI'
        have hself := (mem_selfInvRes_iff_eq_sub hr).mp hI'
        exact hwI ((mem_selfInvRes_iff_eq_sub hw).mpr (by omega))
      rw [meetsACriterion_of_notMem_selfInvRes hsub_notI]
      have hdd : d - (d - w) = w := by omega
      rw [hdd]
      have heq := hnonI_s w hw_mem hwI
      omega

/-- For $d \geq 3$, `IsXYZSituation d x y z M` is equivalent to the characterization via
`MeetsACriterion`: the residues $r < d$ meeting the $A$-situation criterion are precisely those
satisfying $r \notin \{x, y, z\}$ and $d \nmid (r + x)$, $d \nmid (r + y)$, $d \nmid (r + z)$,
together with $a_s = a_{d - s} + 1$ for $s \in \{x, y, z\} \setminus I_d$,
$\{x, y, z\} \cap I_d \neq \emptyset$, and $a_i \geq 3$ for $i \in \{x, y, z\} \cap I_d$. -/
theorem isXYZSituation_iff_meetsACriterion {d x y z : ℕ} (hd : 3 ≤ d) {M : Finset ℕ} :
    IsXYZSituation d x y z M ↔
      x < d ∧ y < d ∧ z < d ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (∀ r < d, MeetsACriterion d M r ↔
        (r ≠ x ∧ r ≠ y ∧ r ≠ z ∧ ¬ d ∣ (r + x) ∧ ¬ d ∣ (r + y) ∧ ¬ d ∣ (r + z))) ∧
      (∀ s, (s = x ∨ s = y ∨ s = z) → s ∉ selfInvRes d →
        resCount d M s = resCount d M (d - s) + 1) ∧
      (x ∈ selfInvRes d ∨ y ∈ selfInvRes d ∨ z ∈ selfInvRes d) ∧
      (∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → 3 ≤ resCount d M i) := by
  rw [isXYZSituation_def]
  constructor
  · rintro ⟨hx, hy, hz, hxy, hxz, hyz, hnonI, hI, hnonI_s, hI_odd, hexI, hI3⟩
    refine ⟨hx, hy, hz, hxy, hxz, hyz, ?_, hnonI_s, hexI, hI3⟩
    intro r hr
    have hrew : (r ≠ x ∧ r ≠ y ∧ r ≠ z ∧ ¬ d ∣ (r + x) ∧ ¬ d ∣ (r + y) ∧ ¬ d ∣ (r + z)) ↔
        (r ≠ x ∧ r ≠ y ∧ r ≠ z ∧ r ≠ d - x ∧ r ≠ d - y ∧ r ≠ d - z) := by
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3,
          ((ne_and_not_dvd_add_iff hr hx).mp ⟨h1, h4⟩).2,
          ((ne_and_not_dvd_add_iff hr hy).mp ⟨h2, h5⟩).2,
          ((ne_and_not_dvd_add_iff hr hz).mp ⟨h3, h6⟩).2⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3,
          ((ne_and_not_dvd_add_iff hr hx).mpr ⟨h1, h4⟩).2,
          ((ne_and_not_dvd_add_iff hr hy).mpr ⟨h2, h5⟩).2,
          ((ne_and_not_dvd_add_iff hr hz).mpr ⟨h3, h6⟩).2⟩
    rw [hrew]
    constructor
    · intro hm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun h ↦
          not_meetsACriterion_of_eq_or_sub hnonI_s hI_odd hr hx (Or.inl rfl) (Or.inl h) hm
      · exact fun h ↦
          not_meetsACriterion_of_eq_or_sub hnonI_s hI_odd hr hy
            (Or.inr (Or.inl rfl)) (Or.inl h) hm
      · exact fun h ↦
          not_meetsACriterion_of_eq_or_sub hnonI_s hI_odd hr hz
            (Or.inr (Or.inr rfl)) (Or.inl h) hm
      · exact fun h ↦
          not_meetsACriterion_of_eq_or_sub hnonI_s hI_odd hr hx (Or.inl rfl) (Or.inr h) hm
      · exact fun h ↦
          not_meetsACriterion_of_eq_or_sub hnonI_s hI_odd hr hy
            (Or.inr (Or.inl rfl)) (Or.inr h) hm
      · exact fun h ↦
          not_meetsACriterion_of_eq_or_sub hnonI_s hI_odd hr hz
            (Or.inr (Or.inr rfl)) (Or.inr h) hm
    · rintro ⟨hrx, hry, hrz, hrsubx, hrsuby, hrsubz⟩
      by_cases hrI : r ∈ selfInvRes d
      · exact (meetsACriterion_of_mem_selfInvRes hrI).mpr (hI r hrI hrx hry hrz)
      · exact (meetsACriterion_of_notMem_selfInvRes hrI).mpr
          (hnonI r hr hrI hrx hry hrz hrsubx hrsuby hrsubz)
  · rintro ⟨hx, hy, hz, hxy, hxz, hyz, hcrit, hnonI_s, hexI, hI3⟩
    refine ⟨hx, hy, hz, hxy, hxz, hyz, ?_, ?_, hnonI_s, ?_, hexI, hI3⟩
    · intro r hr hrI hrx hry hrz hrsubx hrsuby hrsubz
      have hdx : ¬ d ∣ (r + x) := ((ne_and_not_dvd_add_iff hr hx).mpr ⟨hrx, hrsubx⟩).2
      have hdy : ¬ d ∣ (r + y) := ((ne_and_not_dvd_add_iff hr hy).mpr ⟨hry, hrsuby⟩).2
      have hdz : ¬ d ∣ (r + z) := ((ne_and_not_dvd_add_iff hr hz).mpr ⟨hrz, hrsubz⟩).2
      exact (meetsACriterion_of_notMem_selfInvRes hrI).mp
        ((hcrit r hr).mpr ⟨hrx, hry, hrz, hdx, hdy, hdz⟩)
    · intro r hrI hrx hry hrz
      have hr : r < d := mem_selfInvRes_lt (by omega) hrI
      have hsub_ne : ∀ w < d, r ≠ w → r ≠ d - w := by
        intro w hw hrw heq
        have hself := (mem_selfInvRes_iff_eq_sub hr).mp hrI
        exact hrw (by omega)
      have hdx : ¬ d ∣ (r + x) :=
        ((ne_and_not_dvd_add_iff hr hx).mpr ⟨hrx, hsub_ne x hx hrx⟩).2
      have hdy : ¬ d ∣ (r + y) :=
        ((ne_and_not_dvd_add_iff hr hy).mpr ⟨hry, hsub_ne y hy hry⟩).2
      have hdz : ¬ d ∣ (r + z) :=
        ((ne_and_not_dvd_add_iff hr hz).mpr ⟨hrz, hsub_ne z hz hrz⟩).2
      exact (meetsACriterion_of_mem_selfInvRes hrI).mp
        ((hcrit r hr).mpr ⟨hrx, hry, hrz, hdx, hdy, hdz⟩)
    · intro i hi hiI
      have hi_lt : i < d := by rcases hi with rfl | rfl | rfl <;> assumption
      have hnot : ¬ MeetsACriterion d M i := by
        intro hm
        have h6 := (hcrit i hi_lt).mp hm
        rcases hi with rfl | rfl | rfl
        · exact h6.1 rfl
        · exact h6.2.1 rfl
        · exact h6.2.2.1 rfl
      rw [meetsACriterion_of_mem_selfInvRes hiI] at hnot
      exact Nat.not_even_iff_odd.mp hnot

private lemma le_of_resCount_ge_three_of_subset_initBoard {n d i : ℕ} (hd : 0 < d) (hi : i < d)
    {M : Finset ℕ} (hM : M ⊆ initBoard n) (h3 : 3 ≤ resCount d M i) : d ≤ n := by
  have hle : resCount d M i ≤ resCount d (initBoard n) i := resCount_le_of_subset hM i
  have hinit := resCount_initBoard n d i hd hi
  have hdiv : 2 ≤ n / d := by split_ifs at hinit <;> omega
  have hmul : d * 2 ≤ d * (n / d) := Nat.mul_le_mul_left d hdiv
  have hdm := Nat.mul_div_le n d
  omega

private lemma not_mem_modRel_iff_not_dvd {n d r w : ℕ} (hdn : d ≤ n) (hr : r < d) (hw : w < d)
    (hrw : r ≠ w) : (r, w) ∉ modRel n d ↔ ¬ d ∣ (r + w) := by
  rw [mem_modRel]
  constructor
  · intro hnot hdvd
    apply hnot
    rcases (dvd_add_iff_mod (by omega : 0 < d)).mp hdvd with ⟨hr0, hw0⟩ | ⟨hrpos, hw_eq⟩
    · rw [Nat.mod_eq_of_lt hr] at hr0
      rw [Nat.mod_eq_of_lt hw] at hw0
      omega
    · rw [Nat.mod_eq_of_lt hr] at hrpos hw_eq
      rw [Nat.mod_eq_of_lt hw] at hw_eq
      exact ⟨mem_initBoard.mpr ⟨by omega, by omega⟩,
        mem_initBoard.mpr ⟨by omega, by omega⟩, hrw, hdvd⟩
  · intro hndvd ⟨_, _, _, hdvd⟩
    exact hndvd hdvd

/-- For $d \geq 3$ and any board $M \subseteq \{1, \dots, n\}$, `IsXYZSituation d x y z M` is
equivalent to the characterization in terms of `modRel n d`: the residues $r < d$ meeting the
$A$-situation criterion are precisely those with $r \notin \{x, y, z\}$ and
$(r, x), (r, y), (r, z) \notin R_d$, together with $a_s = a_{d - s} + 1$ for
$s \in \{x, y, z\} \setminus I_d$, $\{x, y, z\} \cap I_d \neq \emptyset$, and $a_i \geq 3$ for
$i \in \{x, y, z\} \cap I_d$. -/
theorem isXYZSituation_iff_modRel {n d x y z : ℕ} (hd : 3 ≤ d) {M : Finset ℕ}
    (hM : M ⊆ initBoard n) :
    IsXYZSituation d x y z M ↔
      x < d ∧ y < d ∧ z < d ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (∀ r < d, MeetsACriterion d M r ↔
        (r ≠ x ∧ r ≠ y ∧ r ≠ z ∧
          (r, x) ∉ modRel n d ∧ (r, y) ∉ modRel n d ∧ (r, z) ∉ modRel n d)) ∧
      (∀ s, (s = x ∨ s = y ∨ s = z) → s ∉ selfInvRes d →
        resCount d M s = resCount d M (d - s) + 1) ∧
      (x ∈ selfInvRes d ∨ y ∈ selfInvRes d ∨ z ∈ selfInvRes d) ∧
      (∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → 3 ≤ resCount d M i) := by
  rw [isXYZSituation_iff_meetsACriterion hd]
  have hd_pos : 0 < d := by omega
  have hdn_of : x < d → y < d → z < d →
      (x ∈ selfInvRes d ∨ y ∈ selfInvRes d ∨ z ∈ selfInvRes d) →
      (∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → 3 ≤ resCount d M i) → d ≤ n := by
    rintro hx hy hz (hxI | hyI | hzI) hI3
    · exact le_of_resCount_ge_three_of_subset_initBoard hd_pos hx hM (hI3 x (Or.inl rfl) hxI)
    · exact le_of_resCount_ge_three_of_subset_initBoard hd_pos hy hM
        (hI3 y (Or.inr (Or.inl rfl)) hyI)
    · exact le_of_resCount_ge_three_of_subset_initBoard hd_pos hz hM
        (hI3 z (Or.inr (Or.inr rfl)) hzI)
  constructor
  · rintro ⟨hx, hy, hz, hxy, hxz, hyz, hcrit, hnonI_s, hexI, hI3⟩
    have hdn := hdn_of hx hy hz hexI hI3
    refine ⟨hx, hy, hz, hxy, hxz, hyz, fun r hr ↦ ?_, hnonI_s, hexI, hI3⟩
    rw [hcrit r hr]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3,
        (not_mem_modRel_iff_not_dvd hdn hr hx h1).mpr h4,
        (not_mem_modRel_iff_not_dvd hdn hr hy h2).mpr h5,
        (not_mem_modRel_iff_not_dvd hdn hr hz h3).mpr h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3,
        (not_mem_modRel_iff_not_dvd hdn hr hx h1).mp h4,
        (not_mem_modRel_iff_not_dvd hdn hr hy h2).mp h5,
        (not_mem_modRel_iff_not_dvd hdn hr hz h3).mp h6⟩
  · rintro ⟨hx, hy, hz, hxy, hxz, hyz, hcrit, hnonI_s, hexI, hI3⟩
    have hdn := hdn_of hx hy hz hexI hI3
    refine ⟨hx, hy, hz, hxy, hxz, hyz, fun r hr ↦ ?_, hnonI_s, hexI, hI3⟩
    rw [hcrit r hr]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3,
        (not_mem_modRel_iff_not_dvd hdn hr hx h1).mp h4,
        (not_mem_modRel_iff_not_dvd hdn hr hy h2).mp h5,
        (not_mem_modRel_iff_not_dvd hdn hr hz h3).mp h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3,
        (not_mem_modRel_iff_not_dvd hdn hr hx h1).mpr h4,
        (not_mem_modRel_iff_not_dvd hdn hr hy h2).mpr h5,
        (not_mem_modRel_iff_not_dvd hdn hr hz h3).mpr h6⟩

/-! ### Winning guarantee of the $\{x, y, z\}$-strategy -/

/-- Auxiliary invariant after Player $A$'s opening move in the $\{x, y, z\}$-strategy:
only two distinct residues $y, z < d$ remain unbalanced, with $z \in I_d$, $a_z$ odd,
$a_z \geq 3$, and for $y$: either $y \in I_d$ with $a_y$ odd and $a_y \geq 3$, or
$y \notin I_d$ with $a_y = a_{d - y} + 1$. All other residues satisfy the $A$-situation
conditions. -/
private def IsTwoUnbalanced (d y z : ℕ) (M : Finset ℕ) : Prop :=
  y < d ∧ z < d ∧ y ≠ z ∧ z ∈ selfInvRes d ∧
  Odd (resCount d M z) ∧ 3 ≤ resCount d M z ∧
  (if y ∈ selfInvRes d then Odd (resCount d M y) ∧ 3 ≤ resCount d M y
   else resCount d M y = resCount d M (d - y) + 1) ∧
  (∀ r < d, r ∉ selfInvRes d → r ≠ y → r ≠ d - y → resCount d M r = resCount d M (d - r)) ∧
  (∀ r ∈ selfInvRes d, r ≠ y → r ≠ z → Even (resCount d M r))

private lemma four_le_card_of_isTwoUnbalanced {d y z : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (h : IsTwoUnbalanced d y z M) : 4 ≤ M.card := by
  rcases h with ⟨hy, hz, hyz, _, _, hz3, hycond, _, _⟩
  have hsum := sum_resCount_eq_card hd M
  have hy_mem : y ∈ Finset.range d := Finset.mem_range.mpr hy
  have hz_mem : z ∈ (Finset.range d).erase y :=
    Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_range.mpr hz⟩
  have hle : resCount d M y + resCount d M z ≤ M.card := by
    rw [← hsum, ← Finset.add_sum_erase _ _ hy_mem, ← Finset.add_sum_erase _ _ hz_mem]
    omega
  split_ifs at hycond <;> omega

private lemma isASituation_of_twoUnbalanced_hit {d y z : ℕ} {M : Finset ℕ}
    (h : IsTwoUnbalanced d y z M) {b a : ℕ} (hb : b ∈ M) (ha : a ∈ M.erase b)
    (hpair : (b % d = y ∧ a % d = z) ∨ (b % d = z ∧ a % d = y)) :
    IsASituation d ((M.erase b).erase a) := by
  rw [isASituation_def]
  rcases h with ⟨hy, hz, hyz, hzI, hz_odd, _, hycond, hnonI, hI⟩
  have hcnt : ∀ r, resCount d ((M.erase b).erase a) r =
      if r = y ∨ r = z then resCount d M r - 1 else resCount d M r := by
    intro r
    rw [resCount_erase_eq ha, resCount_erase_eq hb]
    rcases hpair with ⟨hby, haz⟩ | ⟨hbz, hay⟩
    · rw [haz, hby]
      by_cases hry : r = y
      · subst hry; rw [ite_eq_right (Ne.symm hyz), ite_eq_left rfl, ite_eq_left (Or.inl rfl)]
      · by_cases hrz : r = z
        · subst hrz; rw [ite_eq_left rfl, ite_eq_right hyz, ite_eq_left (Or.inr rfl)]
        · rw [ite_eq_right (Ne.symm hrz), ite_eq_right (Ne.symm hry),
              ite_eq_right (by tauto : ¬ (r = y ∨ r = z))]
    · rw [hay, hbz]
      by_cases hry : r = y
      · subst hry; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hyz), ite_eq_left (Or.inl rfl)]
      · by_cases hrz : r = z
        · subst hrz; rw [ite_eq_right hyz, ite_eq_left rfl, ite_eq_left (Or.inr rfl)]
        · rw [ite_eq_right (Ne.symm hry), ite_eq_right (Ne.symm hrz),
              ite_eq_right (by tauto : ¬ (r = y ∨ r = z))]
  constructor
  · intro r hrd hrI
    have hrz : r ≠ z := fun heq ↦ hrI (heq ▸ hzI)
    have hsub_ne_z : d - r ≠ z := by
      intro heq
      have hr0 : r ≠ 0 := fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
      have hself := (mem_selfInvRes_iff_eq_sub (by omega : d - r < d)).mp (heq ▸ hzI)
      exact hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (by omega))
    rw [hcnt r, hcnt (d - r)]
    by_cases hry : r = y
    · subst hry
      rw [ite_eq_right hrI] at hycond
      have hne_sub : d - r ≠ r := fun heq ↦
        hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (Or.inr heq.symm))
      rw [ite_eq_left (Or.inl rfl), ite_eq_right (by tauto : ¬ (d - r = r ∨ d - r = z)), hycond]
      omega
    · by_cases hrsub : r = d - y
      · have hy_notI : y ∉ selfInvRes d := by
          intro hyI
          have hself := (mem_selfInvRes_iff_eq_sub hy).mp hyI
          have hr0 : r ≠ 0 := fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
          exact hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (by omega))
        rw [ite_eq_right hy_notI] at hycond
        have hdd : d - r = y := by omega
        rw [ite_eq_right (by tauto : ¬ (r = y ∨ r = z)), ite_eq_left (Or.inl hdd),
            hdd, hrsub, hycond]
        omega
      · have hsub_ne_y : d - r ≠ y := by intro heq; apply hrsub; omega
        rw [ite_eq_right (by tauto : ¬ (r = y ∨ r = z)),
            ite_eq_right (by tauto : ¬ (d - r = y ∨ d - r = z))]
        exact hnonI r hrd hrI hry hrsub
  · intro r hrI
    rw [hcnt r]
    by_cases hrz : r = z
    · subst hrz
      rw [ite_eq_left (Or.inr rfl)]
      obtain ⟨m, hm⟩ := hz_odd
      exact ⟨m, by omega⟩
    · by_cases hry : r = y
      · subst hry
        rw [ite_eq_left (Or.inl rfl)]
        rw [ite_eq_left hrI] at hycond
        obtain ⟨m, hm⟩ := hycond.1
        exact ⟨m, by omega⟩
      · rw [ite_eq_right (by tauto : ¬ (r = y ∨ r = z))]
        exact hI r hrI hry hrz

private lemma isTwoUnbalanced_of_step_mem_selfInvRes {d y z : ℕ} {M : Finset ℕ}
    (h : IsTwoUnbalanced d y z M) {b : ℕ} (hb : b ∈ M)
    (hby : b % d ≠ y) (hbz : b % d ≠ z) (hbI : b % d ∈ selfInvRes d) :
    ∃ a ∈ M.erase b,
      ((b % d ∈ selfInvRes d ∧ a % d = b % d) ∨
       (b % d ∉ selfInvRes d ∧ a % d = d - b % d)) ∧
      IsTwoUnbalanced d y z ((M.erase b).erase a) := by
  rcases h with ⟨hy, hz, hyz, hzI, hz_odd, hz3, hycond, hnonI, hI⟩
  have hev : Even (resCount d M (b % d)) := hI (b % d) hbI hby hbz
  have hb_pos : 0 < resCount d M (b % d) := resCount_pos_iff.mpr ⟨b, hb, rfl⟩
  have hpos' : 0 < resCount d (M.erase b) (b % d) := by
    rw [resCount_erase_same hb]
    obtain ⟨m, hm⟩ := hev; omega
  obtain ⟨a, ha, hamod⟩ := resCount_pos_iff.mp hpos'
  refine ⟨a, ha, Or.inl ⟨hbI, hamod⟩, hy, hz, hyz, hzI, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [resCount_erase_ne (hamod ▸ hbz), resCount_erase_ne hbz]
  · rwa [resCount_erase_ne (hamod ▸ hbz), resCount_erase_ne hbz]
  · by_cases hyI : y ∈ selfInvRes d
    · rw [ite_eq_left hyI] at hycond ⊢
      rwa [resCount_erase_ne (hamod ▸ hby), resCount_erase_ne hby]
    · rw [ite_eq_right hyI] at hycond ⊢
      have hsub_ne : b % d ≠ d - y := by
        intro heq
        have hy0 : y ≠ 0 := fun h0 ↦ hyI (h0 ▸ zero_mem_selfInvRes d)
        have hself := (mem_selfInvRes_iff_eq_sub (by omega : d - y < d)).mp (heq ▸ hbI)
        exact hyI ((mem_selfInvRes_iff_eq_sub hy).mpr (by omega))
      rw [resCount_erase_ne (hamod ▸ hby), resCount_erase_ne hby,
          resCount_erase_ne (hamod ▸ hsub_ne), resCount_erase_ne hsub_ne]
      exact hycond
  · intro r hrd hrI hry hrsub
    have hne1 : b % d ≠ r := fun heq ↦ hrI (heq ▸ hbI)
    have hne2 : b % d ≠ d - r := by
      intro heq
      have hr0 : r ≠ 0 := fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
      have hself := (mem_selfInvRes_iff_eq_sub (by omega : d - r < d)).mp (heq ▸ hbI)
      exact hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (by omega))
    rw [resCount_erase_ne (hamod ▸ hne1), resCount_erase_ne hne1,
        resCount_erase_ne (hamod ▸ hne2), resCount_erase_ne hne2]
    exact hnonI r hrd hrI hry hrsub
  · intro r hrI hry hrz
    by_cases hbr : b % d = r
    · subst hbr
      rw [resCount_erase_eq ha, ite_eq_left hamod, resCount_erase_same hb]
      obtain ⟨m, hm⟩ := hev
      exact ⟨m - 1, by omega⟩
    · rw [resCount_erase_ne (hamod ▸ hbr), resCount_erase_ne hbr]
      exact hI r hrI hry hrz

private lemma isTwoUnbalanced_of_step {d y z : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (h : IsTwoUnbalanced d y z M) {b : ℕ} (hb : b ∈ M)
    (hby : b % d ≠ y) (hbz : b % d ≠ z) :
    ∃ a ∈ M.erase b,
      ((b % d ∈ selfInvRes d ∧ a % d = b % d) ∨
       (b % d ∉ selfInvRes d ∧ a % d = d - b % d)) ∧
      IsTwoUnbalanced d y z ((M.erase b).erase a) := by
  by_cases hbI : b % d ∈ selfInvRes d
  · exact isTwoUnbalanced_of_step_mem_selfInvRes h hb hby hbz hbI
  rcases h with ⟨hy, hz, hyz, hzI, hz_odd, hz3, hycond, hnonI, hI⟩
  have hbmod : b % d < d := Nat.mod_lt b hd
  have hb0 : b % d ≠ 0 := fun h0 ↦ hbI (h0 ▸ zero_mem_selfInvRes d)
  have hcomp_ne : d - b % d ≠ b % d := fun heq ↦
    hbI ((mem_selfInvRes_iff_eq_sub hbmod).mpr (Or.inr heq.symm))
  have hcomp_notI : d - b % d ∉ selfInvRes d := by
    intro hI'
    have hself := (mem_selfInvRes_iff_eq_sub (by omega : d - b % d < d)).mp hI'
    exact hbI ((mem_selfInvRes_iff_eq_sub hbmod).mpr (by omega))
  have hpos' : 0 < resCount d (M.erase b) (d - b % d) := by
    rw [resCount_erase_ne hcomp_ne.symm]
    have hb_pos : 0 < resCount d M (b % d) := resCount_pos_iff.mpr ⟨b, hb, rfl⟩
    by_cases hbsub : b % d = d - y
    · have hy_notI : y ∉ selfInvRes d := by
        intro hyI
        have hself := (mem_selfInvRes_iff_eq_sub hy).mp hyI
        exact hbI ((mem_selfInvRes_iff_eq_sub hbmod).mpr (by omega))
      rw [ite_eq_right hy_notI] at hycond
      have hdd : d - b % d = y := by omega
      rw [hdd, hycond, ← hbsub]
      omega
    · rw [← hnonI (b % d) hbmod hbI hby hbsub]
      exact hb_pos
  obtain ⟨a, ha, hamod⟩ := resCount_pos_iff.mp hpos'
  have hcomp_ne_z : d - b % d ≠ z := fun heq ↦ hcomp_notI (heq ▸ hzI)
  refine ⟨a, ha, Or.inr ⟨hbI, hamod⟩, hy, hz, hyz, hzI, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [resCount_erase_ne (hamod ▸ hcomp_ne_z), resCount_erase_ne hbz]
  · rwa [resCount_erase_ne (hamod ▸ hcomp_ne_z), resCount_erase_ne hbz]
  · by_cases hyI : y ∈ selfInvRes d
    · rw [ite_eq_left hyI] at hycond ⊢
      have hcomp_ne_y : d - b % d ≠ y := fun heq ↦ hcomp_notI (heq ▸ hyI)
      rwa [resCount_erase_ne (hamod ▸ hcomp_ne_y), resCount_erase_ne hby]
    · rw [ite_eq_right hyI] at hycond ⊢
      by_cases hbsub : b % d = d - y
      · have hdd : d - b % d = y := by omega
        have hb_pos : 0 < resCount d M (d - y) := by
          rw [← hbsub]; exact resCount_pos_iff.mpr ⟨b, hb, rfl⟩
        rw [resCount_erase_eq ha, ite_eq_left (hamod.trans hdd), resCount_erase_ne hby,
            resCount_erase_ne (by rw [hamod, hdd]; omega),
            resCount_erase_eq hb, ite_eq_left hbsub, hycond]
        omega
      · have hcomp_ne_y : d - b % d ≠ y := by intro heq; apply hbsub; omega
        rw [resCount_erase_ne (hamod ▸ hcomp_ne_y), resCount_erase_ne hby,
            resCount_erase_ne (by rw [hamod]; intro heq; exact hby (by omega)),
            resCount_erase_ne hbsub]
        exact hycond
  · intro r hrd hrI hry hrsub
    have hne_both : ∀ s,
        resCount d ((M.erase b).erase a) s =
          if s = b % d ∨ s = d - b % d then resCount d M s - 1 else resCount d M s := by
      intro s
      rw [resCount_erase_eq ha, resCount_erase_eq hb, hamod]
      by_cases hs1 : s = b % d
      · subst hs1; rw [ite_eq_right hcomp_ne, ite_eq_left rfl, ite_eq_left (Or.inl rfl)]
      · by_cases hs2 : s = d - b % d
        · subst hs2; rw [ite_eq_left rfl, ite_eq_right hcomp_ne.symm, ite_eq_left (Or.inr rfl)]
        · rw [ite_eq_right (Ne.symm hs2), ite_eq_right (Ne.symm hs1),
              ite_eq_right (by tauto : ¬ (s = b % d ∨ s = d - b % d))]
    rw [hne_both r, hne_both (d - r), hnonI r hrd hrI hry hrsub]
    have hcond_eq : (r = b % d ∨ r = d - b % d) ↔ (d - r = b % d ∨ d - r = d - b % d) := by
      omega
    by_cases hcase : r = b % d ∨ r = d - b % d
    · rw [ite_eq_left hcase, ite_eq_left (hcond_eq.mp hcase)]
    · rw [ite_eq_right hcase, ite_eq_right (fun h' ↦ hcase (hcond_eq.mpr h'))]
  · intro r hrI hry hrz
    have hne1 : b % d ≠ r := fun heq ↦ hbI (heq ▸ hrI)
    have hne2 : d - b % d ≠ r := fun heq ↦ hcomp_notI (heq ▸ hrI)
    rw [resCount_erase_ne (hamod ▸ hne2), resCount_erase_ne hne1]
    exact hI r hrI hry hrz

private lemma aWinsByYZPhase_of_isTwoUnbalanced {d y z : ℕ} (hd : 0 < d) :
    ∀ k, ∀ (M : Finset ℕ), M.card = k → IsTwoUnbalanced d y z M → AWinsByYZPhase d y z M := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M hcard h2
    have h4 : 4 ≤ M.card := four_le_card_of_isTwoUnbalanced hd h2
    refine .stepB (by omega) fun b hb ↦ ?_
    have hgt1 : 2 < (M.erase b).card := by
      rw [Finset.card_erase_of_mem hb]; omega
    have ⟨_, _, hyz, _, _, hz3, hycond, _, _⟩ := h2
    by_cases hby : b % d = y
    · have hpos_z : 0 < resCount d (M.erase b) z := by
        rw [resCount_erase_ne (by omega : b % d ≠ z)]; omega
      obtain ⟨a, ha, haz⟩ := resCount_pos_iff.mp hpos_z
      have hcard' : 2 ≤ ((M.erase b).erase a).card := by
        rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]; omega
      rw [hby]
      exact .hitY hgt1 ha haz
        (aWinsByPairing_of_isASituation hd hcard'
          (isASituation_of_twoUnbalanced_hit h2 hb ha (Or.inl ⟨hby, haz⟩)))
    · by_cases hbz : b % d = z
      · have hpos_y : 0 < resCount d (M.erase b) y := by
          rw [resCount_erase_ne (by omega : b % d ≠ y)]
          split_ifs at hycond <;> omega
        obtain ⟨a, ha, hay⟩ := resCount_pos_iff.mp hpos_y
        have hcard' : 2 ≤ ((M.erase b).erase a).card := by
          rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]; omega
        rw [hbz]
        exact .hitZ hgt1 ha hay
          (aWinsByPairing_of_isASituation hd hcard'
            (isASituation_of_twoUnbalanced_hit h2 hb ha (Or.inr ⟨hbz, hay⟩)))
      · obtain ⟨a, ha, hpair_cond, h2'⟩ := isTwoUnbalanced_of_step hd h2 hb hby hbz
        have hcard' : ((M.erase b).erase a).card = k - 2 := by
          rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb, hcard]; omega
        exact .pairOther hgt1 hby hbz ha hpair_cond (ih (k - 2) (by omega) _ hcard' h2')

private lemma IsXYZSituation.perm {d x y z x' y' z' : ℕ} {M : Finset ℕ}
    (h : IsXYZSituation d x y z M)
    (heq : ({x', y', z'} : Finset ℕ) = {x, y, z})
    (hd1 : x' ≠ y') (hd2 : x' ≠ z') (hd3 : y' ≠ z') :
    IsXYZSituation d x' y' z' M := by
  rw [isXYZSituation_def] at h ⊢
  have hmem : ∀ w, (w = x' ∨ w = y' ∨ w = z') ↔ (w = x ∨ w = y ∨ w = z) := by
    intro w
    have hiff := Finset.ext_iff.mp heq w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hiff
  rcases h with ⟨hx, hy, hz, hxy, hxz, hyz, hnonI, hI, hnonI_s, hI_odd, hexI, hI3⟩
  have hlt : ∀ w, w = x ∨ w = y ∨ w = z → w < d := by
    rintro w (rfl | rfl | rfl) <;> assumption
  refine ⟨hlt x' ((hmem x').mp (Or.inl rfl)),
    hlt y' ((hmem y').mp (Or.inr (Or.inl rfl))),
    hlt z' ((hmem z').mp (Or.inr (Or.inr rfl))),
    hd1, hd2, hd3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hrd hrI h1 h2 h3 h4 h5 h6
    have hnot : ¬ (r = x ∨ r = y ∨ r = z) := by rw [← hmem]; tauto
    have hnot_sub : ¬ (d - r = x ∨ d - r = y ∨ d - r = z) := by
      rw [← hmem]
      rintro (he | he | he)
      · exact h4 (by omega)
      · exact h5 (by omega)
      · exact h6 (by omega)
    exact hnonI r hrd hrI (by tauto) (by tauto) (by tauto)
      (fun he ↦ hnot_sub (Or.inl (by omega)))
      (fun he ↦ hnot_sub (Or.inr (Or.inl (by omega))))
      (fun he ↦ hnot_sub (Or.inr (Or.inr (by omega))))
  · intro r hrI h1 h2 h3
    have hnot : ¬ (r = x ∨ r = y ∨ r = z) := by rw [← hmem]; tauto
    exact hI r hrI (by tauto) (by tauto) (by tauto)
  · intro s hs; exact hnonI_s s ((hmem s).mp hs)
  · intro i hi; exact hI_odd i ((hmem i).mp hi)
  · rcases hexI with h1 | h2 | h3
    · rcases (hmem x).mpr (Or.inl rfl) with rfl | rfl | rfl <;> tauto
    · rcases (hmem y).mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> tauto
    · rcases (hmem z).mpr (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> tauto
  · intro i hi; exact hI3 i ((hmem i).mp hi)

private lemma exists_erase_yZPhase_of_isXYZSituation_ordered {d x y z : ℕ} (hd : 3 ≤ d)
    {M : Finset ℕ} (h : IsXYZSituation d x y z M)
    (hx_notI : x ∉ selfInvRes d) (hzI : z ∈ selfInvRes d) :
    2 < M.card ∧ ∃ a ∈ M, a % d = x ∧ AWinsByYZPhase d y z (M.erase a) := by
  have hd_pos : 0 < d := by omega
  rw [isXYZSituation_def] at h
  rcases h with ⟨hx, hy, hz, hxy, hxz, hyz, hnonI, hI, hnonI_s, hI_odd, _, hI3⟩
  have hx_eq : resCount d M x = resCount d M (d - x) + 1 :=
    hnonI_s x (Or.inl rfl) hx_notI
  have hx_pos : 0 < resCount d M x := by omega
  obtain ⟨a, ha, hamod⟩ := resCount_pos_iff.mp hx_pos
  have hz3 : 3 ≤ resCount d M z := hI3 z (Or.inr (Or.inr rfl)) hzI
  have hcard_ge : 4 ≤ M.card := by
    have hsum := sum_resCount_eq_card hd_pos M
    have hx_mem : x ∈ Finset.range d := Finset.mem_range.mpr hx
    have hz_mem : z ∈ (Finset.range d).erase x :=
      Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_range.mpr hz⟩
    have hle : resCount d M x + resCount d M z ≤ M.card := by
      rw [← hsum, ← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hz_mem]
      omega
    omega
  refine ⟨by omega, a, ha, hamod, ?_⟩
  have hx_ne_suby : x ≠ d - y := by
    intro heq
    by_cases hyI : y ∈ selfInvRes d
    · have hself := (mem_selfInvRes_iff_eq_sub hy).mp hyI
      exact hxy (by omega)
    · have hy_eq : resCount d M y = resCount d M (d - y) + 1 :=
        hnonI_s y (Or.inr (Or.inl rfl)) hyI
      have hsubx : d - x = y := by omega
      rw [hsubx] at hx_eq
      rw [← heq] at hy_eq
      omega
  have hx_ne_subx : x ≠ d - x := fun heq ↦
    hx_notI ((mem_selfInvRes_iff_eq_sub hx).mpr (Or.inr heq))
  have h2 : IsTwoUnbalanced d y z (M.erase a) := by
    refine ⟨hy, hz, hyz, hzI, ?_, ?_, ?_, ?_, ?_⟩
    · rw [resCount_erase_ne (hamod ▸ hxz)]
      exact hI_odd z (Or.inr (Or.inr rfl)) hzI
    · rw [resCount_erase_ne (hamod ▸ hxz)]
      exact hz3
    · by_cases hyI : y ∈ selfInvRes d
      · rw [ite_eq_left hyI, resCount_erase_ne (hamod ▸ hxy)]
        exact ⟨hI_odd y (Or.inr (Or.inl rfl)) hyI, hI3 y (Or.inr (Or.inl rfl)) hyI⟩
      · rw [ite_eq_right hyI, resCount_erase_ne (hamod ▸ hxy),
            resCount_erase_ne (hamod ▸ hx_ne_suby)]
        exact hnonI_s y (Or.inr (Or.inl rfl)) hyI
    · intro r hrd hrI hry hrsub
      by_cases hrx : r = x
      · subst hrx
        rw [resCount_erase_eq ha, ite_eq_left hamod,
            resCount_erase_ne (hamod ▸ hx_ne_subx), hx_eq]
        omega
      · by_cases hrsubx : r = d - x
        · subst hrsubx
          have hdd : d - (d - x) = x := by omega
          rw [hdd, resCount_erase_ne (hamod ▸ hx_ne_subx), resCount_erase_eq ha,
              ite_eq_left hamod, hx_eq]
          omega
        · have hne_subx : x ≠ d - r := by intro h; apply hrsubx; omega
          have hne_subz : r ≠ d - z := by
            intro h
            have hr0 : r ≠ 0 := fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
            have hself := (mem_selfInvRes_iff_eq_sub hz).mp hzI
            rcases hself with hz0 | hz_eq
            · omega
            · exact hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (Or.inr (by omega)))
          have hrz : r ≠ z := fun h ↦ hrI (h ▸ hzI)
          rw [resCount_erase_ne (hamod ▸ Ne.symm hrx), resCount_erase_ne (hamod ▸ hne_subx)]
          exact hnonI r hrd hrI hrx hry hrz hrsubx hrsub hne_subz
    · intro r hrI hry hrz
      have hrx : x ≠ r := fun h ↦ hx_notI (h ▸ hrI)
      rw [resCount_erase_ne (hamod ▸ hrx)]
      exact hI r hrI (Ne.symm hrx) hry hrz
  exact aWinsByYZPhase_of_isTwoUnbalanced hd_pos _ (M.erase a) rfl h2

/-- For $d \geq 3$, if a finite board $M$ satisfies `IsXYZSituation d x y z M`, then Player $A$
wins via the explicit $\{x, y, z\}$-strategy `AWinsByXYZStrategy d x y z M`. -/
theorem aWinsByXYZStrategy_of_isXYZSituation {d x y z : ℕ} (hd : 3 ≤ d) {M : Finset ℕ}
    (h : IsXYZSituation d x y z M) : AWinsByXYZStrategy d x y z M := by
  have ⟨_, _, _, hxy, hxz, hyz, _, _, _, _, hexI, _⟩ := (isXYZSituation_def d x y z M).mp h
  have hnot_all : x ∉ selfInvRes d ∨ y ∉ selfInvRes d ∨ z ∉ selfInvRes d := by
    by_contra hall
    push Not at hall
    have hsub : ({x, y, z} : Finset ℕ) ⊆ selfInvRes d := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> tauto
    have hcard3 : ({x, y, z} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
      simp [hxy, hxz]
    have hle := Finset.card_le_card hsub
    have hle2 := card_selfInvRes_le_two d
    omega
  rcases hnot_all with hx0 | hy0 | hz0
  · rcases hexI with hx1 | hy1 | hz1
    · exact False.elim (hx0 hx1)
    · have hperm : IsXYZSituation d x z y M :=
        h.perm (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          hxz hxy hyz.symm
      obtain ⟨hgt, a, ha, hamod, hzy⟩ :=
        exists_erase_yZPhase_of_isXYZSituation_ordered hd hperm hx0 hy1
      exact ⟨hgt, a, ha, hamod ▸ hx0, Or.inl ⟨hamod, hzy.symm⟩⟩
    · obtain ⟨hgt, a, ha, hamod, hyz'⟩ :=
        exists_erase_yZPhase_of_isXYZSituation_ordered hd h hx0 hz1
      exact ⟨hgt, a, ha, hamod ▸ hx0, Or.inl ⟨hamod, hyz'⟩⟩
  · rcases hexI with hx1 | hy1 | hz1
    · have hperm : IsXYZSituation d y z x M :=
        h.perm (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          hyz hxy.symm hxz.symm
      obtain ⟨hgt, a, ha, hamod, hzx⟩ :=
        exists_erase_yZPhase_of_isXYZSituation_ordered hd hperm hy0 hx1
      exact ⟨hgt, a, ha, hamod ▸ hy0, Or.inr (Or.inl ⟨hamod, hzx.symm⟩)⟩
    · exact False.elim (hy0 hy1)
    · have hperm : IsXYZSituation d y x z M :=
        h.perm (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          hxy.symm hyz hxz
      obtain ⟨hgt, a, ha, hamod, hxz'⟩ :=
        exists_erase_yZPhase_of_isXYZSituation_ordered hd hperm hy0 hz1
      exact ⟨hgt, a, ha, hamod ▸ hy0, Or.inr (Or.inl ⟨hamod, hxz'⟩)⟩
  · rcases hexI with hx1 | hy1 | hz1
    · have hperm : IsXYZSituation d z y x M :=
        h.perm (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          hyz.symm hxz.symm hxy.symm
      obtain ⟨hgt, a, ha, hamod, hyx⟩ :=
        exists_erase_yZPhase_of_isXYZSituation_ordered hd hperm hz0 hx1
      exact ⟨hgt, a, ha, hamod ▸ hz0, Or.inr (Or.inr ⟨hamod, hyx.symm⟩)⟩
    · have hperm : IsXYZSituation d z x y M :=
        h.perm (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          hxz.symm hyz.symm hxy
      obtain ⟨hgt, a, ha, hamod, hxy'⟩ :=
        exists_erase_yZPhase_of_isXYZSituation_ordered hd hperm hz0 hy1
      exact ⟨hgt, a, ha, hamod ▸ hz0, Or.inr (Or.inr ⟨hamod, hxy'⟩)⟩
    · exact False.elim (hz0 hz1)

/-- For $d \geq 3$ and any board $M \subseteq \{1, \dots, n\}$, if pairwise distinct residues
$x, y, z < d$ satisfy the `modRel n d` conditions for the $\{x, y, z\}$-strategy, then Player $A$
wins via `AWinsByXYZStrategy d x y z M`. -/
theorem aWinsByXYZStrategy_of_modRel {n d x y z : ℕ} (hd : 3 ≤ d) {M : Finset ℕ}
    (hM : M ⊆ initBoard n) (hx : x < d) (hy : y < d) (hz : z < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcrit : ∀ r < d, MeetsACriterion d M r ↔
      (r ≠ x ∧ r ≠ y ∧ r ≠ z ∧
        (r, x) ∉ modRel n d ∧ (r, y) ∉ modRel n d ∧ (r, z) ∉ modRel n d))
    (hnonI_s : ∀ s, (s = x ∨ s = y ∨ s = z) → s ∉ selfInvRes d →
      resCount d M s = resCount d M (d - s) + 1)
    (hexI : x ∈ selfInvRes d ∨ y ∈ selfInvRes d ∨ z ∈ selfInvRes d)
    (hI3 : ∀ i, (i = x ∨ i = y ∨ i = z) → i ∈ selfInvRes d → 3 ≤ resCount d M i) :
    AWinsByXYZStrategy d x y z M :=
  aWinsByXYZStrategy_of_isXYZSituation hd
    ((isXYZSituation_iff_modRel hd hM).mpr
      ⟨hx, hy, hz, hxy, hxz, hyz, hcrit, hnonI_s, hexI, hI3⟩)

/-- For $d \geq 3$, if a finite board $M$ satisfies `IsXYZSituation d x y z M`, then Player $A$ has
a winning strategy from $M$ when it is Player $A$'s turn to move. -/
theorem aWinsFrom_of_isXYZSituation {d x y z : ℕ} (hd : 3 ≤ d) {M : Finset ℕ}
    (h : IsXYZSituation d x y z M) : AWinsFrom d M .A :=
  (aWinsByXYZStrategy_of_isXYZSituation hd h).to_aWinsFrom

/-- If some self-inverse residue $i \in \{x, y, z\} \cap I_d$ has residue count strictly less
than $3$ on $M$, then `IsXYZSituation d x y z M` does not hold. -/
theorem not_isXYZSituation_of_selfInv_lt_three {d x y z i : ℕ} {M : Finset ℕ}
    (hi_mem : i = x ∨ i = y ∨ i = z) (hiI : i ∈ selfInvRes d)
    (hlt : resCount d M i < 3) : ¬ IsXYZSituation d x y z M := by
  intro h
  rcases (isXYZSituation_def d x y z M).mp h with ⟨_, _, _, _, _, _, _, _, _, _, _, hI3⟩
  have hge := hI3 i hi_mem hiI
  omega

/-- When `IsXYZSituation d x y z M` holds with $d \geq 3$ and two of the residues—`y` and `z`—lie
in $I_d$, Player $A$ can alternatively begin by removing an element `a ∈ M` with self-inverse
residue `a % d = z` and then win via `AWinsByYZPhase d x y (M.erase a)`. -/
theorem exists_erase_aWinsByYZPhase_of_two_mem_selfInvRes {d x y z : ℕ} (hd : 3 ≤ d)
    {M : Finset ℕ} (h : IsXYZSituation d x y z M)
    (hyI : y ∈ selfInvRes d) (hzI : z ∈ selfInvRes d) :
    2 < M.card ∧ ∃ a ∈ M, a % d = z ∧ AWinsByYZPhase d x y (M.erase a) := by
  have hd_pos : 0 < d := by omega
  rw [isXYZSituation_def] at h
  rcases h with ⟨hx, hy, hz, hxy, hxz, hyz, hnonI, _, hnonI_s, hI_odd, _, hI3⟩
  have hyz_sub : ({y, z} : Finset ℕ) ⊆ selfInvRes d := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hself_eq : selfInvRes d = ({y, z} : Finset ℕ) :=
    (Finset.eq_of_subset_of_card_le hyz_sub
      (by rw [Finset.card_pair hyz]; exact card_selfInvRes_le_two d)).symm
  have hx_notI : x ∉ selfInvRes d := by
    rw [hself_eq, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hxy, hxz⟩
  have hx_eq : resCount d M x = resCount d M (d - x) + 1 :=
    hnonI_s x (Or.inl rfl) hx_notI
  have hz3 : 3 ≤ resCount d M z := hI3 z (Or.inr (Or.inr rfl)) hzI
  have hz_pos : 0 < resCount d M z := by omega
  obtain ⟨a, ha, hamod⟩ := resCount_pos_iff.mp hz_pos
  have hcard_ge : 4 ≤ M.card := by
    have hsum := sum_resCount_eq_card hd_pos M
    have hx_mem : x ∈ Finset.range d := Finset.mem_range.mpr hx
    have hz_mem : z ∈ (Finset.range d).erase x :=
      Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_range.mpr hz⟩
    have hle : resCount d M x + resCount d M z ≤ M.card := by
      rw [← hsum, ← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hz_mem]
      omega
    omega
  refine ⟨by omega, a, ha, hamod, ?_⟩
  have hz_ne_subx : z ≠ d - x := by
    intro heq
    have hself := (mem_selfInvRes_iff_eq_sub hz).mp hzI
    omega
  have h2 : IsTwoUnbalanced d x y (M.erase a) := by
    refine ⟨hx, hy, hxy, hyI, ?_, ?_, ?_, ?_, ?_⟩
    · rw [resCount_erase_ne (hamod ▸ hyz.symm)]
      exact hI_odd y (Or.inr (Or.inl rfl)) hyI
    · rw [resCount_erase_ne (hamod ▸ hyz.symm)]
      exact hI3 y (Or.inr (Or.inl rfl)) hyI
    · rw [ite_eq_right hx_notI, resCount_erase_ne (hamod ▸ hxz.symm),
          resCount_erase_ne (hamod ▸ hz_ne_subx)]
      exact hx_eq
    · intro r hrd hrI hrx hrsubx
      have hry : r ≠ y := fun heq ↦ hrI (heq ▸ hyI)
      have hrz : r ≠ z := fun heq ↦ hrI (heq ▸ hzI)
      have hrsuby : r ≠ d - y := by
        intro heq
        have hself := (mem_selfInvRes_iff_eq_sub hy).mp hyI
        omega
      have hrsubz : r ≠ d - z := by
        intro heq
        have hself := (mem_selfInvRes_iff_eq_sub hz).mp hzI
        omega
      rw [resCount_erase_ne (hamod ▸ hrz.symm),
          resCount_erase_ne (hamod ▸ (by omega : z ≠ d - r))]
      exact hnonI r hrd hrI hrx hry hrz hrsubx hrsuby hrsubz
    · intro r hrI _ hry
      have hrz : r = z := by
        rw [hself_eq, Finset.mem_insert, Finset.mem_singleton] at hrI
        exact hrI.resolve_left hry
      rw [hrz, ← hamod, resCount_erase_same ha, hamod]
      obtain ⟨m, hm⟩ := hI_odd z (Or.inr (Or.inr rfl)) hzI
      exact ⟨m, by omega⟩
  exact aWinsByYZPhase_of_isTwoUnbalanced hd_pos _ (M.erase a) rfl h2

/-- When `IsXYZSituation d x y z M` holds with $d \geq 3$ and two distinct residues `i, j` in
`{x, y, z}` belong to $I_d$, Player $A$ can remove an element `a ∈ M` with `a % d = i` and force
a win from `(M.erase a, B)`. -/
theorem exists_erase_selfInv_aWinsFrom_of_isXYZSituation {d x y z : ℕ} (hd : 3 ≤ d)
    {M : Finset ℕ} (h : IsXYZSituation d x y z M)
    {i j : ℕ} (hi_mem : i = x ∨ i = y ∨ i = z) (hj_mem : j = x ∨ j = y ∨ j = z)
    (hij : i ≠ j) (hiI : i ∈ selfInvRes d) (hjI : j ∈ selfInvRes d) :
    2 < M.card ∧ ∃ a ∈ M, a % d = i ∧ AWinsFrom d (M.erase a) .B := by
  have ⟨_, _, _, hxy, hxz, hyz, _⟩ := (isXYZSituation_def d x y z M).mp h
  have hwin : ∀ k, ({k, j, i} : Finset ℕ) = {x, y, z} → k ≠ j → k ≠ i →
      2 < M.card ∧ ∃ a ∈ M, a % d = i ∧ AWinsFrom d (M.erase a) .B := by
    intro k heq hkj hki
    obtain ⟨hgt, a, ha, hamod, hphase⟩ :=
      exists_erase_aWinsByYZPhase_of_two_mem_selfInvRes hd
        (h.perm heq hkj hki hij.symm) hjI hiI
    exact ⟨hgt, a, ha, hamod, hphase.to_aWinsFrom⟩
  rcases hi_mem with rfl | rfl | rfl <;> rcases hj_mem with rfl | rfl | rfl
  · exact False.elim (hij rfl)
  · exact hwin z (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hyz.symm hxz.symm
  · exact hwin y (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hyz hxy.symm
  · exact hwin z (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hxz.symm hyz.symm
  · exact False.elim (hij rfl)
  · exact hwin x (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hxz hxy
  · exact hwin y (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      hxy.symm hyz
  · exact hwin x rfl hxy hxz
  · exact False.elim (hij rfl)

end Papers.arxiv_2508_00246
