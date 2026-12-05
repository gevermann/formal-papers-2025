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

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2508_00246.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Zahlenschlacht: Residue Counts, Self-Inverse Residues, and $A$-Situations

Residue-count invariants $a_r$, initial-board residue distribution, the self-inverse residue set
$I_d$, superfluous-element characterizations via residue counts, and $A$-situations for the
combinatorial game *Zahlenschlacht* $Z(n, d)$ (`arXiv:2508.00246v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2508_00246.resCount`, `Papers.arxiv_2508_00246.resCount_eq_card_modEq`,
  `Papers.arxiv_2508_00246.resCount_eq_count_map_residueMap`,
  `Papers.arxiv_2508_00246.resCount_empty`, `Papers.arxiv_2508_00246.sum_resCount_eq_card`:
  the residue count $a_r(M) = |\{x \in M : x \equiv r \pmod d\}|$ and its partition properties.
- `Papers.arxiv_2508_00246.rem`: the remainder $\tilde{r}(n, d) = n \bmod d$.
- `Papers.arxiv_2508_00246.selfInvRes`, `Papers.arxiv_2508_00246.zero_mem_selfInvRes`,
  `Papers.arxiv_2508_00246.mem_selfInvRes_iff`: the set $I_d$ of self-inverse residues modulo
  $d$ and its characterization by $d \mid 2 \hat{r}$.
- `Papers.arxiv_2508_00246.isSuperfluous_iff_resCount`: characterization of superfluous elements
  via residue counts.
- `Papers.arxiv_2508_00246.MeetsACriterion`, `Papers.arxiv_2508_00246.IsASituation`,
  `Papers.arxiv_2508_00246.isASituation_iff_forall_meetsACriterion`: per-residue and global
  $A$-situation invariants on a board $M$.
- `Papers.arxiv_2508_00246.aWinsFrom_congr_resCount`,
  `Papers.arxiv_2508_00246.bWinsFrom_congr_resCount`,
  `Papers.arxiv_2508_00246.aWinsFrom_congr_map_residueMap`,
  `Papers.arxiv_2508_00246.bWinsFrom_congr_map_residueMap`: boards with identical residue counts
  (or identical multisets of images under `residueMap d`) modulo $d > 0$ have equivalent
  winning-strategy predicates for both players.
- `Papers.arxiv_2508_00246.resCount_initBoard`: initial residue counts before the first move.

## Source correspondence

References are to Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game*, `arXiv:2508.00246v1`:
- `Section_2-Foundations_of_the_Game/Foundations_of_the_Game.tex`:
  - Section 2.4 (modular replacement invariance) and Definition `\label{2.4.2}`(3)–(4): `resCount`,
    `resCount_eq_card_modEq`, `resCount_eq_count_map_residueMap`,
    `aWinsFrom_congr_resCount`, `bWinsFrom_congr_resCount`,
    `aWinsFrom_congr_map_residueMap`, `bWinsFrom_congr_map_residueMap`, `rem`.
  - Lemma `\label{2.4.3}`: `resCount_initBoard`.
- `Section_3-Optimal_Strategies/Optimal_Strategies.tex`:
  - Definition `\label{3.1.1}`: `selfInvRes`, `mem_selfInvRes_iff`, `MeetsACriterion`,
    `IsASituation`.
-/

public section

namespace Papers.arxiv_2508_00246

/-- The residue count $a_r(M) = |\{x \in M : x \bmod d = r\}|$ of elements in $M$ leaving
remainder $r$ modulo $d$. -/
def resCount (d : ℕ) (M : Finset ℕ) (r : ℕ) : ℕ :=
  (M.filter fun x ↦ x % d = r).card

theorem resCount_def (d : ℕ) (M : Finset ℕ) (r : ℕ) :
    resCount d M r = (M.filter fun x ↦ x % d = r).card := by
  unfold resCount; omega

@[simp]
theorem resCount_empty (d r : ℕ) : resCount d ∅ r = 0 := by
  simp [resCount]

/-- For any residue $r < d$, `resCount d M r` equals the cardinality of $\{x \in M : x \equiv r
\pmod d\}$. -/
theorem resCount_eq_card_modEq {d : ℕ} (M : Finset ℕ) {r : ℕ} (hr : r < d) :
    resCount d M r = (M.filter fun x ↦ x ≡ r [MOD d]).card := by
  unfold resCount
  congr 1
  ext x
  simp [Nat.ModEq, Nat.mod_eq_of_lt hr]

/-- For any divisor `d`, board `M`, and target value `r`, `resCount d M r` is at most `M.card`. -/
theorem resCount_le_card (d : ℕ) (M : Finset ℕ) (r : ℕ) :
    resCount d M r ≤ M.card :=
  Finset.card_filter_le M _

/-- Any subset `s` of the elements of `M` leaving remainder `r` modulo `d` has cardinality at most
`resCount d M r`. -/
theorem card_le_resCount_of_subset_filter {d : ℕ} {M s : Finset ℕ} {r : ℕ}
    (hs : s ⊆ M.filter (fun x ↦ x % d = r)) : s.card ≤ resCount d M r :=
  Finset.card_le_card hs

/-- Positivity of `resCount d M r` characterizes existence of an element of `M` with remainder
`r` modulo `d`. -/
theorem resCount_pos_iff {d : ℕ} {M : Finset ℕ} {r : ℕ} :
    0 < resCount d M r ↔ ∃ x ∈ M, x % d = r := by
  simp [resCount, Finset.card_pos, Finset.filter_nonempty_iff]

/-- Vanishing of `resCount d M r` characterizes absence of elements of `M` with remainder `r`
modulo `d`. -/
theorem resCount_eq_zero_iff {d : ℕ} {M : Finset ℕ} {r : ℕ} :
    resCount d M r = 0 ↔ ∀ x ∈ M, x % d ≠ r := by
  simp [resCount, Finset.filter_eq_empty_iff]

/-- If `resCount d M r` equals `M.card`, then every element of `M` has remainder `r` modulo `d`. -/
theorem eq_of_resCount_eq_card {d : ℕ} {M : Finset ℕ} {r : ℕ}
    (h : resCount d M r = M.card) : ∀ x ∈ M, x % d = r := by
  have hsub : M.filter (fun x ↦ x % d = r) = M :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq h.symm)
  intro x hx
  have hx' : x ∈ M.filter (fun x ↦ x % d = r) := by rw [hsub]; exact hx
  exact (Finset.mem_filter.mp hx').2

/-- If every element of `M` has remainder `r` modulo `d`, then `resCount d M r` equals `M.card`. -/
theorem resCount_eq_card_of_forall {d : ℕ} {M : Finset ℕ} {r : ℕ}
    (h : ∀ x ∈ M, x % d = r) : resCount d M r = M.card := by
  unfold resCount
  rw [Finset.filter_true_of_mem h]

/-- Removing an element `a ∈ M` decreases the residue count of `a % d` by `1`. -/
theorem resCount_erase_same {d : ℕ} {M : Finset ℕ} {a : ℕ} (ha : a ∈ M) :
    resCount d (M.erase a) (a % d) = resCount d M (a % d) - 1 := by
  unfold resCount
  have h : (M.erase a).filter (fun x ↦ x % d = a % d) =
      (M.filter (fun x ↦ x % d = a % d)).erase a := by
    ext x
    simp [Finset.mem_erase, and_assoc]
  have ha_f : a ∈ M.filter (fun x ↦ x % d = a % d) := Finset.mem_filter.mpr ⟨ha, rfl⟩
  rw [h, Finset.card_erase_of_mem ha_f]

/-- Removing `a` leaves `resCount d M r` unchanged whenever `a % d ≠ r`. -/
theorem resCount_erase_ne {d : ℕ} {M : Finset ℕ} {a r : ℕ} (hne : a % d ≠ r) :
    resCount d (M.erase a) r = resCount d M r := by
  unfold resCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxM⟩, hxr⟩; exact ⟨hxM, hxr⟩
  · rintro ⟨hxM, hxr⟩
    refine ⟨⟨?_, hxM⟩, hxr⟩
    rintro rfl
    exact hne hxr

/-- Effect of erasing `a ∈ M` on the residue count for any `r`: it decreases by `1` when
`a % d = r` and is unchanged otherwise. -/
theorem resCount_erase_eq {d : ℕ} {M : Finset ℕ} {a r : ℕ} (ha : a ∈ M) :
    resCount d (M.erase a) r = if a % d = r then resCount d M r - 1 else resCount d M r := by
  split_ifs with h
  · subst h; exact resCount_erase_same ha
  · exact resCount_erase_ne h

/-- Residue counts are monotone with respect to board inclusion `M₁ ⊆ M₂`. -/
theorem resCount_le_of_subset {d : ℕ} {M₁ M₂ : Finset ℕ} (h : M₁ ⊆ M₂) (r : ℕ) :
    resCount d M₁ r ≤ resCount d M₂ r :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- For any positive divisor $d > 0$, the sum of residue counts over $\{0, \dots, d - 1\}$ equals
the cardinality of the board $M$. -/
theorem sum_resCount_eq_card {d : ℕ} (hd : 0 < d) (M : Finset ℕ) :
    ∑ r ∈ Finset.range d, resCount d M r = M.card := by
  unfold resCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx; exact ⟨x % d, Nat.mod_lt x hd, hx, rfl⟩
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)

/-- The remainder $\tilde{r}(n, d) = n \bmod d$ of $n$ modulo $d$. -/
def rem (n d : ℕ) : ℕ :=
  n % d

theorem rem_def : rem = fun n d ↦ n % d := by
  funext n d; simp [rem]

@[simp]
theorem rem_apply (n d : ℕ) : rem n d = n % d := by
  unfold rem; omega

/-- The finite set $I_d$ of self-inverse residues modulo $d$, defined as $\{0, d / 2\}$ when $d$
is even and $\{0\}$ when $d$ is odd (lying in $\{0, \dots, d - 1\}$ for $d > 0$). -/
def selfInvRes (d : ℕ) : Finset ℕ :=
  if d % 2 = 0 then {0, d / 2} else {0}

theorem selfInvRes_def (d : ℕ) :
    selfInvRes d = if d % 2 = 0 then {0, d / 2} else {0} := by
  ext r; simp [selfInvRes]

/-- When `d` is even, `selfInvRes d` equals `{0, d / 2}`. -/
theorem selfInvRes_of_even {d : ℕ} (hd : Even d) :
    selfInvRes d = {0, d / 2} := by
  simp [selfInvRes, Nat.even_iff.mp hd]

/-- When `d` is odd, `selfInvRes d` equals `{0}`. -/
theorem selfInvRes_of_odd {d : ℕ} (hd : Odd d) :
    selfInvRes d = {0} := by
  have hne : d % 2 ≠ 0 := by obtain ⟨k, rfl⟩ := hd; omega
  simp [selfInvRes, hne]

/-- For `d > 0`, every element of `selfInvRes d` is strictly less than `d`. -/
theorem mem_selfInvRes_lt {d r : ℕ} (hd : 0 < d) (hr : r ∈ selfInvRes d) : r < d := by
  unfold selfInvRes at hr
  split_ifs at hr <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  · rcases hr with rfl | rfl <;> omega
  · rcases hr with rfl; exact hd

/-- For $r < d$, $r \in I_d$ holds if and only if $d \mid (r + r)$. -/
theorem mem_selfInvRes_iff {d r : ℕ} (hr : r < d) :
    r ∈ selfInvRes d ↔ d ∣ (r + r) := by
  unfold selfInvRes
  split_ifs with heven
  · have hdiv : 2 * (d / 2) = d := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact dvd_zero _
      · exact ⟨1, by omega⟩
    · intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      have hk_lt : k < 2 := by nlinarith
      interval_cases k
      · left; omega
      · right; omega
  · simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact dvd_zero _
    · intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      have hk_lt : k < 2 := by nlinarith
      interval_cases k
      · omega
      · omega

/-- For $r < d$, $r \in I_d$ holds if and only if $r = 0$ or $r = d - r$. -/
theorem mem_selfInvRes_iff_eq_sub {d r : ℕ} (hr : r < d) :
    r ∈ selfInvRes d ↔ r = 0 ∨ r = d - r := by
  rw [mem_selfInvRes_iff hr]
  constructor
  · intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hk_lt : k < 2 := by nlinarith
    interval_cases k
    · left; omega
    · right; omega
  · rintro (rfl | h)
    · exact dvd_zero _
    · exact ⟨1, by omega⟩

@[simp]
theorem zero_mem_selfInvRes (d : ℕ) : 0 ∈ selfInvRes d := by
  unfold selfInvRes
  split_ifs <;> simp

/-- When `d` is even, `d / 2` belongs to `selfInvRes d`. -/
theorem half_mem_selfInvRes {d : ℕ} (hd : Even d) : d / 2 ∈ selfInvRes d := by
  have hmod : d % 2 = 0 := Nat.even_iff.mp hd
  simp [selfInvRes, hmod]

/-- For every `d`, the set `selfInvRes d` has at most two elements. -/
theorem card_selfInvRes_le_two (d : ℕ) : (selfInvRes d).card ≤ 2 := by
  unfold selfInvRes
  split_ifs
  · exact Finset.card_le_two
  · simp

/-- For $d > 0$ and $a \in M$, the element $a$ is superfluous in $M$ with respect to $d$ if and
only if either $a \bmod d \in I_d$ with $a_{a \bmod d}(M) = 1$, or $a \bmod d \notin I_d$ with
$a_{d - (a \bmod d)}(M) = 0$. -/
theorem isSuperfluous_iff_resCount {d : ℕ} (hd : 0 < d) {M : Finset ℕ} {a : ℕ} (ha : a ∈ M) :
    IsSuperfluous d M a ↔
      (a % d ∈ selfInvRes d ∧ resCount d M (a % d) = 1) ∨
      (a % d ∉ selfInvRes d ∧ resCount d M (d - a % d) = 0) := by
  rw [isSuperfluous_def]
  have hamod : a % d < d := Nat.mod_lt a hd
  by_cases hI : a % d ∈ selfInvRes d
  · constructor
    · intro hsup
      left
      refine ⟨hI, ?_⟩
      have hdvd_self : d ∣ (a % d + a % d) := (mem_selfInvRes_iff hamod).mp hI
      have hsub : M.filter (fun x ↦ x % d = a % d) = {a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxM, hxmod⟩
          by_contra hxa
          have hxe : x ∈ M.erase a := Finset.mem_erase.mpr ⟨hxa, hxM⟩
          have hdvd : d ∣ (a + x) := by
            rw [← dvd_add_mod_iff, hxmod]
            exact hdvd_self
          exact hsup.2 x hxe hdvd
        · rintro rfl; exact ⟨ha, rfl⟩
      simp [resCount, hsub]
    · rintro (⟨_, hcnt⟩ | ⟨hnotI, _⟩)
      · refine ⟨ha, fun b hb hdvd ↦ ?_⟩
        have hbmod : b % d = a % d := by
          rcases (dvd_add_iff_mod hd).mp hdvd with ⟨ha0, hb0⟩ | ⟨hapos, hb_eq⟩
          · omega
          · have hself := (mem_selfInvRes_iff_eq_sub hamod).mp hI
            omega
        have hb_in : b ∈ M.filter (fun x ↦ x % d = a % d) :=
          Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hb, hbmod⟩
        have ha_in : a ∈ M.filter (fun x ↦ x % d = a % d) :=
          Finset.mem_filter.mpr ⟨ha, rfl⟩
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        have h2 : 2 ≤ (M.filter (fun x ↦ x % d = a % d)).card :=
          Finset.one_lt_card.mpr ⟨b, hb_in, a, ha_in, hne⟩
        unfold resCount at hcnt
        omega
      · exact False.elim (hnotI hI)
  · have ha0 : a % d ≠ 0 := fun h0 ↦ hI (h0 ▸ zero_mem_selfInvRes d)
    have hcomp_ne : d - a % d ≠ a % d := fun heq ↦
      hI ((mem_selfInvRes_iff_eq_sub hamod).mpr (Or.inr heq.symm))
    constructor
    · intro hsup
      right
      refine ⟨hI, ?_⟩
      rw [resCount_eq_zero_iff]
      intro b hbM hbmod
      have hba : b ≠ a := by
        rintro rfl
        exact hcomp_ne hbmod.symm
      have hbe : b ∈ M.erase a := Finset.mem_erase.mpr ⟨hba, hbM⟩
      have hdvd : d ∣ (a + b) :=
        (dvd_add_iff_mod hd).mpr (Or.inr ⟨Nat.pos_of_ne_zero ha0, hbmod⟩)
      exact hsup.2 b hbe hdvd
    · rintro (⟨hI', _⟩ | ⟨_, hcnt⟩)
      · exact False.elim (hI hI')
      · rw [resCount_eq_zero_iff] at hcnt
        refine ⟨ha, fun b hb hdvd ↦ ?_⟩
        rcases (dvd_add_iff_mod hd).mp hdvd with ⟨h0, _⟩ | ⟨_, hbmod⟩
        · exact ha0 h0
        · exact hcnt b (Finset.mem_of_mem_erase hb) hbmod

/-- Per-residue $A$-situation criterion at residue $r$ on board $M$ modulo $d$: `Even (a_r)` when
$r \in I_d$, and $a_r = a_{d - r}$ when $r \notin I_d$. -/
def MeetsACriterion (d : ℕ) (M : Finset ℕ) (r : ℕ) : Prop :=
  if r ∈ selfInvRes d then Even (resCount d M r)
  else resCount d M r = resCount d M (d - r)

theorem meetsACriterion_def (d : ℕ) (M : Finset ℕ) (r : ℕ) :
    MeetsACriterion d M r ↔
      (if r ∈ selfInvRes d then Even (resCount d M r)
       else resCount d M r = resCount d M (d - r)) := by rfl

@[simp]
theorem meetsACriterion_of_mem_selfInvRes {d : ℕ} {M : Finset ℕ} {r : ℕ}
    (hr : r ∈ selfInvRes d) :
    MeetsACriterion d M r ↔ Even (resCount d M r) := by
  simp [MeetsACriterion, hr]

@[simp]
theorem meetsACriterion_of_notMem_selfInvRes {d : ℕ} {M : Finset ℕ} {r : ℕ}
    (hr : r ∉ selfInvRes d) :
    MeetsACriterion d M r ↔ resCount d M r = resCount d M (d - r) := by
  simp [MeetsACriterion, hr]

/-- An *$A$-situation* on board $M$ for divisor $d$: every residue $r < d$ outside $I_d$ satisfies
$a_r(M) = a_{d - r}(M)$, and every self-inverse residue $r \in I_d$ has even residue count
$a_r(M)$. -/
def IsASituation (d : ℕ) (M : Finset ℕ) : Prop :=
  (∀ r < d, r ∉ selfInvRes d → resCount d M r = resCount d M (d - r)) ∧
  (∀ r ∈ selfInvRes d, Even (resCount d M r))

theorem isASituation_def (d : ℕ) (M : Finset ℕ) :
    IsASituation d M ↔
      (∀ r < d, r ∉ selfInvRes d → resCount d M r = resCount d M (d - r)) ∧
      (∀ r ∈ selfInvRes d, Even (resCount d M r)) := by rfl

/-- For $d > 0$, `IsASituation d M` holds if and only if every residue $r < d$ satisfies
`MeetsACriterion d M r`. -/
theorem isASituation_iff_forall_meetsACriterion {d : ℕ} (hd : 0 < d) {M : Finset ℕ} :
    IsASituation d M ↔ ∀ r < d, MeetsACriterion d M r := by
  rw [isASituation_def]
  constructor
  · rintro ⟨hnonI, hI⟩ r hrd
    by_cases hrI : r ∈ selfInvRes d
    · exact (meetsACriterion_of_mem_selfInvRes hrI).mpr (hI r hrI)
    · exact (meetsACriterion_of_notMem_selfInvRes hrI).mpr (hnonI r hrd hrI)
  · intro hall
    refine ⟨fun r hrd hrI ↦ ?_, fun r hrI ↦ ?_⟩
    · exact (meetsACriterion_of_notMem_selfInvRes hrI).mp (hall r hrd)
    · exact (meetsACriterion_of_mem_selfInvRes hrI).mp (hall r (mem_selfInvRes_lt hd hrI))

/-- Two boards having identical residue counts modulo $d$ for all $r < d$ have equivalent
`IsASituation` predicates whenever $d > 0$. -/
theorem isASituation_congr {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ}
    (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) :
    IsASituation d M₁ ↔ IsASituation d M₂ := by
  rw [isASituation_def, isASituation_def]
  have hI : ∀ r ∈ selfInvRes d, resCount d M₁ r = resCount d M₂ r := fun r hr ↦
    hcnt r (mem_selfInvRes_lt hd hr)
  have hnonI : ∀ r < d, r ∉ selfInvRes d →
      (resCount d M₁ r = resCount d M₁ (d - r) ↔ resCount d M₂ r = resCount d M₂ (d - r)) := by
    intro r hrd hrI
    have hr0 : r ≠ 0 := fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
    rw [hcnt r hrd, hcnt (d - r) (by omega)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r hrd hrI ↦ (hnonI r hrd hrI).mp (h1 r hrd hrI),
      fun r hrI ↦ hI r hrI ▸ h2 r hrI⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun r hrd hrI ↦ (hnonI r hrd hrI).mpr (h1 r hrd hrI),
      fun r hrI ↦ (hI r hrI).symm ▸ h2 r hrI⟩

/-- For any $n \in \mathbb{N}$, positive divisor $d > 0$, and residue $r < d$, the number of
elements in `initBoard n` congruent to $r$ modulo $d$ equals $\lfloor n / d \rfloor + 1$ when
$1 \leq r \leq n \bmod d$, and $\lfloor n / d \rfloor$ otherwise. -/
theorem resCount_initBoard (n d r : ℕ) (hd : 0 < d) (hr : r < d) :
    resCount d (initBoard n) r =
      if 1 ≤ r ∧ r ≤ rem n d then n / d + 1 else n / d := by
  induction n with
  | zero =>
    have hrem : rem 0 d = 0 := by simp
    rw [hrem, ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ 0))]
    simp [initBoard_def]
  | succ m ih =>
    have hboard : initBoard (m + 1) = insert (m + 1) (initBoard m) := by
      ext x
      simp only [mem_initBoard, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ initBoard m := by
      simp [mem_initBoard]
    have hstep : resCount d (initBoard (m + 1)) r =
        resCount d (initBoard m) r + if (m + 1) % d = r then 1 else 0 := by
      unfold resCount
      rw [hboard, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem]
        simp [hnotmem]
      · simp
    rw [hstep, ih]
    unfold rem
    have hdivmod : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
    have hmodlt : m % d < d := Nat.mod_lt m hd
    by_cases hwrap : m % d + 1 = d
    · have hdiv_succ : (m + 1) / d = m / d + 1 := by
        have h1 : m + 1 = d * (m / d + 1) := by linarith
        rw [h1, Nat.mul_div_cancel_left _ hd]
      have hmod_succ : (m + 1) % d = 0 := by
        have h1 : m + 1 = d * (m / d + 1) := by linarith
        rw [h1, Nat.mul_mod_right]
      rw [hdiv_succ, hmod_succ]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have h1r : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hrle : r ≤ m % d := by omega
        have hne0 : (0 : ℕ) ≠ r := Ne.symm hr0
        rw [ite_eq_left ⟨h1r, hrle⟩, ite_eq_right hne0,
            ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ 0)), Nat.add_zero]
    · have hlt : m % d + 1 < d := by omega
      have hdiv_succ : (m + 1) / d = m / d := by
        have h1 : m + 1 = (m % d + 1) + d * (m / d) := by linarith
        rw [h1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hmod_succ : (m + 1) % d = m % d + 1 := by
        have h1 : m + 1 = (m % d + 1) + d * (m / d) := by linarith
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hdiv_succ, hmod_succ]
      split_ifs <;> omega

private lemma card_eq_of_resCount_eq {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ}
    (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) : M₁.card = M₂.card := by
  rw [← sum_resCount_eq_card hd M₁, ← sum_resCount_eq_card hd M₂]
  exact Finset.sum_congr rfl fun r hr ↦ hcnt r (Finset.mem_range.mp hr)

private lemma exists_mem_mod_eq_of_resCount_eq {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ}
    (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) {a₁ : ℕ} (ha₁ : a₁ ∈ M₁) :
    ∃ a₂ ∈ M₂, a₁ % d = a₂ % d := by
  have hpos : 0 < resCount d M₂ (a₁ % d) := by
    rw [← hcnt (a₁ % d) (Nat.mod_lt a₁ hd)]
    exact resCount_pos_iff.mpr ⟨a₁, ha₁, rfl⟩
  obtain ⟨a₂, ha₂, hmod⟩ := resCount_pos_iff.mp hpos
  exact ⟨a₂, ha₂, hmod.symm⟩

private lemma resCount_erase_congr {d : ℕ} {M₁ M₂ : Finset ℕ}
    (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) {a₁ a₂ : ℕ}
    (ha₁ : a₁ ∈ M₁) (ha₂ : a₂ ∈ M₂) (hmod : a₁ % d = a₂ % d) :
    ∀ r < d, resCount d (M₁.erase a₁) r = resCount d (M₂.erase a₂) r := by
  intro r hr
  rw [resCount_erase_eq ha₁, resCount_erase_eq ha₂, hmod, hcnt r hr]

private lemma dvd_sum_iff_of_resCount_eq {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ}
    (hcard₁ : M₁.card = 2) (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) :
    d ∣ M₁.sum id ↔ d ∣ M₂.sum id := by
  have hcard₂ : M₂.card = 2 := (card_eq_of_resCount_eq hd hcnt).symm.trans hcard₁
  obtain ⟨x₁, hx₁⟩ : M₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₂, hx₂, hxmod⟩ := exists_mem_mod_eq_of_resCount_eq hd hcnt hx₁
  have hcnt' := resCount_erase_congr hcnt hx₁ hx₂ hxmod
  have hc₁ : (M₁.erase x₁).card = 1 := by rw [Finset.card_erase_of_mem hx₁, hcard₁]
  obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp hc₁
  have hy₁ : y₁ ∈ M₁.erase x₁ := by rw [hy₁_eq]; simp
  obtain ⟨y₂, hy₂, hymod⟩ := exists_mem_mod_eq_of_resCount_eq hd hcnt' hy₁
  have hc₂ : (M₂.erase x₂).card = 1 := by rw [Finset.card_erase_of_mem hx₂, hcard₂]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc₂
  have hy₂_eq : M₂.erase x₂ = {y₂} := by
    rw [hz_eq] at hy₂ ⊢
    simp only [Finset.mem_singleton] at hy₂
    subst hy₂
    rfl
  have hsum₁ : M₁.sum id = x₁ + y₁ := by
    rw [← Finset.add_sum_erase _ _ hx₁, hy₁_eq, Finset.sum_singleton]; rfl
  have hsum₂ : M₂.sum id = x₂ + y₂ := by
    rw [← Finset.add_sum_erase _ _ hx₂, hy₂_eq, Finset.sum_singleton]; rfl
  rw [hsum₁, hsum₂, ← dvd_add_mod_iff, hxmod, hymod, dvd_add_mod_iff]

private lemma aWinsFrom_of_resCount_eq {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ} {turn : Player}
    (hA : AWinsFrom d M₁ turn) (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) :
    AWinsFrom d M₂ turn := by
  induction hA generalizing M₂ with
  | term h2 hdvd =>
    exact .term ((card_eq_of_resCount_eq hd hcnt).symm.trans h2)
      ((dvd_sum_iff_of_resCount_eq hd h2 hcnt).mp hdvd)
  | stepA hgt ha _ ih =>
    obtain ⟨a₂, ha₂, hmod⟩ := exists_mem_mod_eq_of_resCount_eq hd hcnt ha
    exact .stepA (card_eq_of_resCount_eq hd hcnt ▸ hgt) ha₂
      (ih (resCount_erase_congr hcnt ha ha₂ hmod))
  | stepB hgt _ ih =>
    refine .stepB (card_eq_of_resCount_eq hd hcnt ▸ hgt) fun b₂ hb₂ ↦ ?_
    obtain ⟨b₁, hb₁, hmod⟩ :=
      exists_mem_mod_eq_of_resCount_eq hd (fun r hr ↦ (hcnt r hr).symm) hb₂
    exact ih b₁ hb₁ (resCount_erase_congr hcnt hb₁ hb₂ hmod.symm)

/-- Modular reduction invariance for Player $A$: for $d > 0$, two boards with identical residue
counts modulo $d$ have equivalent `AWinsFrom` predicates for either player to move. -/
theorem aWinsFrom_congr_resCount {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ} {turn : Player}
    (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) :
    AWinsFrom d M₁ turn ↔ AWinsFrom d M₂ turn :=
  ⟨fun h ↦ aWinsFrom_of_resCount_eq hd h hcnt,
   fun h ↦ aWinsFrom_of_resCount_eq hd h fun r hr ↦ (hcnt r hr).symm⟩

private lemma bWinsFrom_of_resCount_eq {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ} {turn : Player}
    (hB : BWinsFrom d M₁ turn) (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) :
    BWinsFrom d M₂ turn := by
  induction hB generalizing M₂ with
  | term h2 hndvd =>
    exact .term ((card_eq_of_resCount_eq hd hcnt).symm.trans h2) fun hdvd ↦
      hndvd ((dvd_sum_iff_of_resCount_eq hd h2 hcnt).mpr hdvd)
  | stepA hgt _ ih =>
    refine .stepA (card_eq_of_resCount_eq hd hcnt ▸ hgt) fun a₂ ha₂ ↦ ?_
    obtain ⟨a₁, ha₁, hmod⟩ :=
      exists_mem_mod_eq_of_resCount_eq hd (fun r hr ↦ (hcnt r hr).symm) ha₂
    exact ih a₁ ha₁ (resCount_erase_congr hcnt ha₁ ha₂ hmod.symm)
  | stepB hgt hb _ ih =>
    obtain ⟨b₂, hb₂, hmod⟩ := exists_mem_mod_eq_of_resCount_eq hd hcnt hb
    exact .stepB (card_eq_of_resCount_eq hd hcnt ▸ hgt) hb₂
      (ih (resCount_erase_congr hcnt hb hb₂ hmod))

/-- Modular reduction invariance for Player $B$: for $d > 0$, two boards with identical residue
counts modulo $d$ have equivalent `BWinsFrom` predicates for either player to move. -/
theorem bWinsFrom_congr_resCount {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ} {turn : Player}
    (hcnt : ∀ r < d, resCount d M₁ r = resCount d M₂ r) :
    BWinsFrom d M₁ turn ↔ BWinsFrom d M₂ turn :=
  ⟨fun h ↦ bWinsFrom_of_resCount_eq hd h hcnt,
   fun h ↦ bWinsFrom_of_resCount_eq hd h fun r hr ↦ (hcnt r hr).symm⟩

/-- For any divisor `d`, board `M`, and target `r`, the residue count `resCount d M r` equals the
multiplicity of `r` in the multiset `M.val.map (residueMap d)`. -/
theorem resCount_eq_count_map_residueMap (d : ℕ) (M : Finset ℕ) (r : ℕ) :
    resCount d M r = (M.val.map (residueMap d)).count r := by
  rw [resCount_def, Finset.card_def, Finset.filter_val, Multiset.count_map]
  congr 1
  ext x
  simp [residueMap_apply, eq_comm]

/-- Modular replacement invariance for Player $A$: for $d > 0$, two boards whose elements yield
the same multiset of remainders under `residueMap d` have equivalent `AWinsFrom` predicates for
either player to move. -/
theorem aWinsFrom_congr_map_residueMap {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ} {turn : Player}
    (hmap : M₁.val.map (residueMap d) = M₂.val.map (residueMap d)) :
    AWinsFrom d M₁ turn ↔ AWinsFrom d M₂ turn := by
  refine aWinsFrom_congr_resCount hd fun r _ ↦ ?_
  rw [resCount_eq_count_map_residueMap, resCount_eq_count_map_residueMap, hmap]

/-- Modular replacement invariance for Player $B$: for $d > 0$, two boards whose elements yield
the same multiset of remainders under `residueMap d` have equivalent `BWinsFrom` predicates for
either player to move. -/
theorem bWinsFrom_congr_map_residueMap {d : ℕ} (hd : 0 < d) {M₁ M₂ : Finset ℕ} {turn : Player}
    (hmap : M₁.val.map (residueMap d) = M₂.val.map (residueMap d)) :
    BWinsFrom d M₁ turn ↔ BWinsFrom d M₂ turn := by
  refine bWinsFrom_congr_resCount hd fun r _ ↦ ?_
  rw [resCount_eq_count_map_residueMap, resCount_eq_count_map_residueMap, hmap]

end Papers.arxiv_2508_00246
