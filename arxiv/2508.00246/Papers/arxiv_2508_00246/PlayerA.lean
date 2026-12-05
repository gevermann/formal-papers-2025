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

/-!
# Zahlenschlacht: $A$-Situation Pairing Strategy and Basic Winning Divisors

Formalization of the $A$-situation pairing strategy and the five basic $n$-dependent winning
divisors for Player $A$ from Section 3.1 of Tim Rammenstein, *On the Existence of Optimal
Strategies in a Combinatorial Game* (`arXiv:2508.00246v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00246.card_even_of_isASituation`: every $A$-situation has even board
  cardinality.
- `Papers.arxiv_2508_00246.isASituation_iff_exists_partition_pairs`: characterization of
  $A$-situations by partitions into pairwise disjoint two-element subsets whose sums are
  divisible by $d$.
- `Papers.arxiv_2508_00246.AWinsByPairing`,
  `Papers.arxiv_2508_00246.AWinsByPairing.to_aWinsFrom`: explicit inductive formulation of
  Player $A$'s modular pairing response strategy from an $A$-situation.
- `Papers.arxiv_2508_00246.aWinsByPairing_of_isASituation`,
  `Papers.arxiv_2508_00246.aWinsFrom_of_isASituation`: from any board $M$ with $|M| \geq 2$ in
  an $A$-situation, Player $A$ forces a win via modular pairing when it is Player $B$'s turn.
- `Papers.arxiv_2508_00246.exists_erase_isASituation_of_isASituation_erase`: after any move by
  Player $B$ from an $A$-situation with $|M| \geq 4$, Player $A$ has a move restoring an
  $A$-situation.
- `Papers.arxiv_2508_00246.aWinsFrom_A_of_exists_erase_isASituation`: one-move reduction from
  Player $A$'s turn to an $A$-situation.
- `Papers.arxiv_2508_00246.isASituation_erase_of_single_excess`: single-residue excess
  elimination into an $A$-situation.
- `Papers.arxiv_2508_00246.exists_erase_isASituation_of_d_mem_basic`: on `initBoard n` for odd
  $n \geq 5$ and $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, Player $A$ can create an
  $A$-situation on the first move.
- `Papers.arxiv_2508_00246.aWins_of_d_mem_basic`: for odd $n \geq 5$, Player $A$ wins $Z(n, d)$
  for $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$.

## Source correspondence

References are to Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game*, `arXiv:2508.00246v1`
(`Section_3-Optimal_Strategies/Optimal_Strategies.tex`):
- Section 3.1 (pair-partition characterization of $A$-situations):
  `isASituation_iff_exists_partition_pairs`.
- Lemma `\label{3.1.2}`: `card_even_of_isASituation`, `AWinsByPairing`,
  `aWinsByPairing_of_isASituation`, `aWinsFrom_of_isASituation`,
  `exists_erase_isASituation_of_isASituation_erase`.
- Theorem `\label{3.1.4}`: `exists_erase_isASituation_of_d_mem_basic`, `aWins_of_d_mem_basic`.
-/

public section

namespace Papers.arxiv_2508_00246

/-! ### $A$-situation parity and modular pairing strategy -/

private lemma even_sum_nat {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- For $d > 0$, every finite board $M$ in an $A$-situation modulo $d$ has even cardinality. -/
theorem card_even_of_isASituation {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hA : IsASituation d M) : Even M.card := by
  rw [isASituation_def] at hA
  have hsum : ∑ r ∈ Finset.range d, resCount d M r = M.card := sum_resCount_eq_card hd M
  rw [← hsum]
  have hsplit : ∑ r ∈ Finset.range d, resCount d M r =
      ∑ r ∈ (Finset.range d).filter (· ∈ selfInvRes d), resCount d M r +
      ∑ r ∈ (Finset.range d).filter (· ∉ selfInvRes d), resCount d M r :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range d) (· ∈ selfInvRes d) _).symm
  rw [hsplit]
  apply Even.add
  · refine even_sum_nat _ _ fun r hr ↦ ?_
    exact hA.2 r (Finset.mem_filter.mp hr).2
  · set S := (Finset.range d).filter (· ∉ selfInvRes d)
    have hinv : ∀ r ∈ S, d - r ∈ S := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrd, hrI⟩
      rw [Finset.mem_range] at hrd
      have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hI ↦ hrI ?_⟩
      rw [mem_selfInvRes_iff_eq_sub hrd]
      have hsub := (mem_selfInvRes_iff_eq_sub (by omega : d - r < d)).mp hI
      omega
    have hlow : ∑ r ∈ S, resCount d M r =
        ∑ r ∈ S.filter (fun r ↦ r < d - r), resCount d M r +
        ∑ r ∈ S.filter (fun r ↦ ¬ r < d - r), resCount d M r :=
      (Finset.sum_filter_add_sum_filter_not S (fun r ↦ r < d - r) _).symm
    rw [hlow]
    have hbij : ∑ r ∈ S.filter (fun r ↦ ¬ r < d - r), resCount d M r =
        ∑ r ∈ S.filter (fun r ↦ r < d - r), resCount d M r := by
      refine Finset.sum_bij (fun r _ ↦ d - r) ?_ ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hrge⟩
        rcases Finset.mem_filter.mp hrS with ⟨hrd, hrI⟩
        rw [Finset.mem_range] at hrd
        have hne : r ≠ d - r := fun h ↦
          hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (Or.inr h))
        refine Finset.mem_filter.mpr ⟨hinv r hrS, ?_⟩
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1 with ⟨hr₁d, _⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1 with ⟨hr₂d, _⟩
        rw [Finset.mem_range] at hr₁d hr₂d
        omega
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hrlt⟩
        rcases Finset.mem_filter.mp hrS with ⟨hrd, _⟩
        rw [Finset.mem_range] at hrd
        refine ⟨d - r, Finset.mem_filter.mpr ⟨hinv r hrS, by omega⟩, by omega⟩
      · intro r hr
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hrd, hrI⟩
        rw [Finset.mem_range] at hrd
        exact hA.1 r hrd hrI
    rw [hbij]
    exact ⟨_, rfl⟩

/-- State-indexed inductive formulation of Player $A$'s modular pairing response strategy:
- `none`: Player $B$ is to move on board $M$ (either $|M| = 2$ with $d \mid \sum M$, or $|M| > 2$
  and every move $b \in M$ transitions to `some (b % d)` on $M \setminus \{b\}$).
- `some r`: Player $A$ is to move on board $M$ in response to Player $B$ having removed an element
  of residue $r \bmod d$, choosing $a \in M$ with residue $r$ when $r \in I_d$ or $d - r$ when
  $r \notin I_d$, and returning to `none` on $M \setminus \{a\}$. -/
inductive AWinsByPairingState (d : ℕ) : Finset ℕ → Option ℕ → Prop
  | term {M : Finset ℕ} :
      M.card = 2 → d ∣ M.sum id → AWinsByPairingState d M none
  | stepB {M : Finset ℕ} :
      2 < M.card → (∀ b ∈ M, AWinsByPairingState d (M.erase b) (some (b % d))) →
      AWinsByPairingState d M none
  | stepA {M : Finset ℕ} {r a : ℕ} :
      2 < M.card → a ∈ M →
      ((r ∈ selfInvRes d ∧ a % d = r) ∨ (r ∉ selfInvRes d ∧ a % d = d - r)) →
      AWinsByPairingState d (M.erase a) none →
      AWinsByPairingState d M (some r)

/-- Explicit modular pairing winning strategy for Player $A$ from board $M$ with Player $B$ to
move. -/
@[expose]
def AWinsByPairing (d : ℕ) (M : Finset ℕ) : Prop :=
  AWinsByPairingState d M none

theorem aWinsByPairing_def (d : ℕ) (M : Finset ℕ) :
    AWinsByPairing d M ↔ AWinsByPairingState d M none := Iff.rfl

private lemma AWinsByPairingState.to_aWinsFrom {d : ℕ} {M : Finset ℕ} {st : Option ℕ}
    (h : AWinsByPairingState d M st) :
    AWinsFrom d M (match st with | none => .B | some _ => .A) := by
  induction h with
  | term h2 hdvd => exact .term h2 hdvd
  | stepB hgt _ ih => exact .stepB hgt fun b hb ↦ ih b hb
  | stepA hgt ha _ _ ih => exact .stepA hgt ha ih

/-- Any board from which Player $A$ wins via `AWinsByPairing` gives a winning strategy
`AWinsFrom d M .B` for Player $A$ when Player $B$ is to move. -/
theorem AWinsByPairing.to_aWinsFrom {d : ℕ} {M : Finset ℕ}
    (h : AWinsByPairing d M) : AWinsFrom d M .B :=
  AWinsByPairingState.to_aWinsFrom h

private lemma isASituation_erase_pair {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hA : IsASituation d M) {b a : ℕ} (hb : b ∈ M) (ha : a ∈ M.erase b)
    (hpair : (b % d ∈ selfInvRes d ∧ a % d = b % d) ∨
      (b % d ∉ selfInvRes d ∧ a % d = d - b % d)) :
    IsASituation d ((M.erase b).erase a) := by
  rw [isASituation_def] at hA ⊢
  have hbmod : b % d < d := Nat.mod_lt b hd
  rcases hpair with ⟨hbI, hab⟩ | ⟨hbI, hab⟩
  · constructor
    · intro r hrd hrI
      have hne1 : b % d ≠ r := fun h ↦ hrI (h ▸ hbI)
      have hne2 : b % d ≠ d - r := by
        intro h
        have hr0 : r ≠ 0 := fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
        have hself := (mem_selfInvRes_iff_eq_sub (by omega : d - r < d)).mp (h ▸ hbI)
        exact hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (by omega))
      rw [resCount_erase_ne (hab ▸ hne1), resCount_erase_ne hne1,
          resCount_erase_ne (hab ▸ hne2), resCount_erase_ne hne2]
      exact hA.1 r hrd hrI
    · intro r hrI
      by_cases hbr : b % d = r
      · subst hbr
        have hpos : 2 ≤ resCount d M (b % d) := by
          rw [resCount_def]
          have hb_f : b ∈ M.filter (fun x ↦ x % d = b % d) := Finset.mem_filter.mpr ⟨hb, rfl⟩
          have ha_f : a ∈ M.filter (fun x ↦ x % d = b % d) :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha, hab⟩
          exact Finset.one_lt_card.mpr ⟨a, ha_f, b, hb_f, (Finset.mem_erase.mp ha).1⟩
        rw [resCount_erase_eq ha, ite_eq_left hab, resCount_erase_same hb]
        obtain ⟨k, hk⟩ := hA.2 (b % d) hrI
        exact ⟨k - 1, by omega⟩
      · rw [resCount_erase_ne (hab ▸ hbr), resCount_erase_ne hbr]
        exact hA.2 r hrI
  · have hb0 : b % d ≠ 0 := fun h ↦ hbI (h ▸ zero_mem_selfInvRes d)
    have hcomp_ne : d - b % d ≠ b % d := fun h ↦
      hbI ((mem_selfInvRes_iff_eq_sub hbmod).mpr (Or.inr h.symm))
    have hcomp_notI : d - b % d ∉ selfInvRes d := by
      intro hI
      have hself := (mem_selfInvRes_iff_eq_sub (by omega : d - b % d < d)).mp hI
      exact hbI ((mem_selfInvRes_iff_eq_sub hbmod).mpr (by omega))
    constructor
    · intro r hrd hrI
      by_cases hbr : b % d = r
      · subst hbr
        rw [resCount_erase_ne (hab ▸ hcomp_ne), resCount_erase_same hb,
            resCount_erase_eq ha, ite_eq_left hab, resCount_erase_ne hcomp_ne.symm,
            hA.1 (b % d) hrd hrI]
      · by_cases hcr : d - b % d = r
        · subst hcr
          have hdd : d - (d - b % d) = b % d := by omega
          rw [hdd, resCount_erase_eq ha, ite_eq_left hab, resCount_erase_ne hcomp_ne.symm,
              resCount_erase_ne (hab ▸ hcomp_ne), resCount_erase_same hb,
              hA.1 (b % d) hbmod hbI]
        · have hne1 : b % d ≠ d - r := fun h ↦ hcr (by omega)
          have hne2 : d - b % d ≠ d - r := fun h ↦ hbr (by omega)
          rw [resCount_erase_ne (hab ▸ hcr), resCount_erase_ne hbr,
              resCount_erase_ne (hab ▸ hne2), resCount_erase_ne hne1]
          exact hA.1 r hrd hrI
    · intro r hrI
      have hne1 : b % d ≠ r := fun h ↦ hbI (h ▸ hrI)
      have hne2 : d - b % d ≠ r := fun h ↦ hcomp_notI (h ▸ hrI)
      rw [resCount_erase_ne (hab ▸ hne2), resCount_erase_ne hne1]
      exact hA.2 r hrI

private lemma exists_partner_of_isASituation {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hA : IsASituation d M) {b : ℕ} (hb : b ∈ M) :
    ∃ a ∈ M.erase b,
      ((b % d ∈ selfInvRes d ∧ a % d = b % d) ∨
       (b % d ∉ selfInvRes d ∧ a % d = d - b % d)) ∧
      IsASituation d ((M.erase b).erase a) := by
  have hA' := (isASituation_def d M).mp hA
  have hbmod : b % d < d := Nat.mod_lt b hd
  have hstep : ∃ a ∈ M.erase b,
      (b % d ∈ selfInvRes d ∧ a % d = b % d) ∨
      (b % d ∉ selfInvRes d ∧ a % d = d - b % d) := by
    by_cases hbI : b % d ∈ selfInvRes d
    · have hev := hA'.2 (b % d) hbI
      have hb_pos : 0 < resCount d M (b % d) := resCount_pos_iff.mpr ⟨b, hb, rfl⟩
      have hpos' : 0 < resCount d (M.erase b) (b % d) := by
        rw [resCount_erase_same hb]
        obtain ⟨m, hm⟩ := hev; omega
      obtain ⟨a, ha, hamod⟩ := resCount_pos_iff.mp hpos'
      exact ⟨a, ha, Or.inl ⟨hbI, hamod⟩⟩
    · have hne_mod : b % d ≠ d - b % d := fun h ↦
        hbI ((mem_selfInvRes_iff_eq_sub hbmod).mpr (Or.inr h))
      have hb_pos : 0 < resCount d M (b % d) := resCount_pos_iff.mpr ⟨b, hb, rfl⟩
      have hpos' : 0 < resCount d (M.erase b) (d - b % d) := by
        rw [resCount_erase_ne hne_mod, ← hA'.1 (b % d) hbmod hbI]
        exact hb_pos
      obtain ⟨a, ha, hamod⟩ := resCount_pos_iff.mp hpos'
      exact ⟨a, ha, Or.inr ⟨hbI, hamod⟩⟩
  obtain ⟨a, ha, hpair⟩ := hstep
  exact ⟨a, ha, hpair, isASituation_erase_pair hd hA hb ha hpair⟩

/-- After any move $b \in M$ by Player $B$ from an $A$-situation $M$ with $d > 0$, Player $A$ has
a partner move $a \in M \setminus \{b\}$ that restores an $A$-situation. -/
theorem exists_erase_isASituation_of_isASituation_erase {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hA : IsASituation d M) {b : ℕ} (hb : b ∈ M) :
    ∃ a ∈ M.erase b, IsASituation d ((M.erase b).erase a) := by
  obtain ⟨a, ha, _, hA'⟩ := exists_partner_of_isASituation hd hA hb
  exact ⟨a, ha, hA'⟩

private lemma resCount_insert_of_notMem {d a r : ℕ} {M : Finset ℕ} (ha : a ∉ M) :
    resCount d (insert a M) r = resCount d M r + if a % d = r then 1 else 0 := by
  rw [resCount_def, resCount_def, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hmem ↦ ha (Finset.mem_of_mem_filter a hmem))]
  · simp

private lemma isASituation_insert_pair {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hA : IsASituation d M) {x y : ℕ} (hxy : x ≠ y)
    (hxM : x ∉ M) (hyM : y ∉ M) (hdvd : d ∣ (x + y)) :
    IsASituation d (insert x (insert y M)) := by
  have hx_not : x ∉ insert y M := by simp [hxy, hxM]
  have hcnt_ins : ∀ r,
      resCount d (insert x (insert y M)) r =
        resCount d M r + (if x % d = r then 1 else 0) + (if y % d = r then 1 else 0) :=
    fun r ↦ by
      rw [resCount_insert_of_notMem hx_not, resCount_insert_of_notMem hyM]
      omega
  rw [isASituation_def] at hA ⊢
  have hxmod : x % d < d := Nat.mod_lt x hd
  rcases (dvd_add_iff_mod hd).mp hdvd with ⟨hx0, hy0⟩ | ⟨_, hy_eq⟩
  · constructor
    · intro r hrd hrI
      have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
      have hsub0 : d - r ≠ 0 := by omega
      rw [hcnt_ins r, hcnt_ins (d - r), hx0, hy0,
          ite_eq_right hr0.symm, ite_eq_right hsub0.symm]
      exact hA.1 r hrd hrI
    · intro r hrI
      rw [hcnt_ins r, hx0, hy0]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [↓reduceIte]
        obtain ⟨k, hk⟩ := hA.2 0 hrI
        exact ⟨k + 1, by omega⟩
      · have hne0 : (0 : ℕ) ≠ r := Ne.symm hr0
        rw [ite_eq_right hne0]
        simpa using hA.2 r hrI
  · by_cases hxI : x % d ∈ selfInvRes d
    · have hself : x % d = d - x % d := by
        have := (mem_selfInvRes_iff_eq_sub hxmod).mp hxI
        omega
      have hyx : y % d = x % d := hy_eq.trans hself.symm
      constructor
      · intro r hrd hrI
        have hne1 : x % d ≠ r := fun h ↦ hrI (h ▸ hxI)
        have hne2 : x % d ≠ d - r := by
          intro h
          have hr0 : r ≠ 0 := fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
          have hsub := (mem_selfInvRes_iff_eq_sub (by omega : d - r < d)).mp (h ▸ hxI)
          exact hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (by omega))
        rw [hcnt_ins r, hcnt_ins (d - r), hyx, ite_eq_right hne1, ite_eq_right hne2]
        exact hA.1 r hrd hrI
      · intro r hrI
        rw [hcnt_ins r, hyx]
        by_cases hxr : x % d = r
        · subst hxr
          simp only [↓reduceIte]
          obtain ⟨k, hk⟩ := hA.2 (x % d) hrI
          exact ⟨k + 1, by omega⟩
        · rw [ite_eq_right hxr]
          simpa using hA.2 r hrI
    · have hcomp_ne : x % d ≠ d - x % d := fun h ↦
        hxI ((mem_selfInvRes_iff_eq_sub hxmod).mpr (Or.inr h))
      have hcomp_notI : d - x % d ∉ selfInvRes d := by
        intro hI
        have hsub := (mem_selfInvRes_iff_eq_sub (by omega : d - x % d < d)).mp hI
        exact hxI ((mem_selfInvRes_iff_eq_sub hxmod).mpr (by omega))
      constructor
      · intro r hrd hrI
        rw [hcnt_ins r, hcnt_ins (d - r), hy_eq]
        by_cases hrx : x % d = r
        · subst hrx
          rw [ite_eq_left rfl, ite_eq_right hcomp_ne.symm,
              ite_eq_right hcomp_ne, ite_eq_left rfl, hA.1 (x % d) hrd hrI]
        · by_cases hrc : d - x % d = r
          · subst hrc
            have hdd : d - (d - x % d) = x % d := by omega
            rw [hdd, ite_eq_right hcomp_ne, ite_eq_left rfl,
                ite_eq_left rfl, ite_eq_right hcomp_ne.symm, hA.1 (x % d) hxmod hxI]
          · have hne1 : x % d ≠ d - r := fun h ↦ hrc (by omega)
            have hne2 : d - x % d ≠ d - r := fun h ↦ hrx (by omega)
            rw [ite_eq_right hrx, ite_eq_right hrc,
                ite_eq_right hne1, ite_eq_right hne2, hA.1 r hrd hrI]
      · intro r hrI
        have hne1 : x % d ≠ r := fun h ↦ hxI (h ▸ hrI)
        have hne2 : d - x % d ≠ r := fun h ↦ hcomp_notI (h ▸ hrI)
        rw [hcnt_ins r, hy_eq, ite_eq_right hne1, ite_eq_right hne2]
        simpa using hA.2 r hrI

private lemma isASituation_biUnion_of_pairs {d : ℕ} (hd : 0 < d) (P : Finset (Finset ℕ))
    (hP_pair : ∀ p ∈ P, p.card = 2 ∧ d ∣ p.sum id)
    (hP_disj : (P : Set (Finset ℕ)).PairwiseDisjoint id) :
    IsASituation d (P.biUnion id) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [isASituation_def]
    exact ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | insert p P hp_not_mem ih =>
    have hP'_pair : ∀ q ∈ P, q.card = 2 ∧ d ∣ q.sum id := fun q hq ↦
      hP_pair q (Finset.mem_insert_of_mem hq)
    have hP'_disj : (P : Set (Finset ℕ)).PairwiseDisjoint id :=
      hP_disj.subset (Finset.coe_subset.mpr (Finset.subset_insert p P))
    have hA' : IsASituation d (P.biUnion id) := ih hP'_pair hP'_disj
    obtain ⟨hp_card, hp_dvd⟩ := hP_pair p (Finset.mem_insert_self p P)
    obtain ⟨x, y, hxy, hp_eq⟩ := Finset.card_eq_two.mp hp_card
    have hdvd_xy : d ∣ (x + y) := by
      rw [hp_eq, Finset.sum_pair hxy] at hp_dvd
      exact hp_dvd
    have hp_disj_union : Disjoint p (P.biUnion id) := by
      rw [Finset.disjoint_left]
      intro z hzp hzU
      obtain ⟨q, hqP, hzq⟩ := Finset.mem_biUnion.mp hzU
      have hpq : p ≠ q := fun h ↦ hp_not_mem (h ▸ hqP)
      have hdisj := hP_disj (Finset.mem_coe.mpr (Finset.mem_insert_self p P))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hqP)) hpq
      exact Finset.disjoint_left.mp hdisj hzp hzq
    have hxM' : x ∉ P.biUnion id :=
      Finset.disjoint_left.mp hp_disj_union (by simp [hp_eq])
    have hyM' : y ∉ P.biUnion id :=
      Finset.disjoint_left.mp hp_disj_union (by simp [hp_eq])
    have hunion : (insert p P).biUnion id = insert x (insert y (P.biUnion id)) := by
      rw [Finset.biUnion_insert, id_eq, hp_eq]
      ext z
      simp
    rw [hunion]
    exact isASituation_insert_pair hd hA' hxy hxM' hyM' hdvd_xy

private lemma exists_partition_pairs_of_isASituation_aux {d : ℕ} (hd : 0 < d) :
    ∀ k, ∀ (M : Finset ℕ), M.card = k → IsASituation d M →
      ∃ P : Finset (Finset ℕ),
        (∀ p ∈ P, p.card = 2 ∧ d ∣ p.sum id) ∧
        (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        P.biUnion id = M := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M hcard hA
    rcases M.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · obtain ⟨a, ha, hpair, hA'⟩ := exists_partner_of_isASituation hd hA hb
      have hab : a ≠ b := (Finset.mem_erase.mp ha).1
      have haM : a ∈ M := Finset.mem_of_mem_erase ha
      set M' := (M.erase b).erase a
      have hcard_lt : M'.card < k := by
        have : M'.card + 2 = M.card := by
          rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]
          have : 2 ≤ M.card := by
            have h1 : 1 ≤ (M.erase b).card := Finset.card_pos.mpr ⟨a, ha⟩
            rw [Finset.card_erase_of_mem hb] at h1
            omega
          omega
        omega
      obtain ⟨P', hP'_pair, hP'_disj, hP'_union⟩ := ih M'.card hcard_lt M' rfl hA'
      set p : Finset ℕ := {b, a}
      have hp_card : p.card = 2 := Finset.card_pair hab.symm
      have hp_dvd : d ∣ p.sum id := by
        rw [Finset.sum_pair hab.symm, id_eq, id_eq]
        rcases hpair with ⟨hbI, hab_mod⟩ | ⟨hbI, hab_mod⟩
        · rw [← dvd_add_mod_iff, hab_mod]
          exact (mem_selfInvRes_iff (Nat.mod_lt b hd)).mp hbI
        · have hb0 : 0 < b % d :=
            Nat.pos_of_ne_zero fun h0 ↦ hbI (h0 ▸ zero_mem_selfInvRes d)
          exact (dvd_add_iff_mod hd).mpr (Or.inr ⟨hb0, hab_mod⟩)
      have hp_disj_union : Disjoint p (P'.biUnion id) := by
        rw [hP'_union, Finset.disjoint_left]
        intro z hzp hzM'
        simp only [p, Finset.mem_insert, Finset.mem_singleton] at hzp
        rcases hzp with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzM')).1 rfl
        · exact (Finset.mem_erase.mp hzM').1 rfl
      refine ⟨insert p P', ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqP'
        · exact ⟨hp_card, hp_dvd⟩
        · exact hP'_pair q hqP'
      · intro q₁ hq₁ q₂ hq₂ hne
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq₁) with rfl | hq₁'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq₂) with rfl | hq₂'
          · exact False.elim (hne rfl)
          · exact hp_disj_union.mono_right (Finset.subset_biUnion_of_mem id hq₂')
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq₂) with rfl | hq₂'
          · exact (hp_disj_union.mono_right (Finset.subset_biUnion_of_mem id hq₁')).symm
          · exact hP'_disj (Finset.mem_coe.mpr hq₁') (Finset.mem_coe.mpr hq₂') hne
      · rw [Finset.biUnion_insert, id_eq, hP'_union]
        ext z
        simp only [p, M', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase]
        constructor
        · rintro ((rfl | rfl) | ⟨_, _, hzM⟩)
          · exact hb
          · exact haM
          · exact hzM
        · intro hzM
          by_cases hzb : z = b
          · exact Or.inl (Or.inl hzb)
          · by_cases hza : z = a
            · exact Or.inl (Or.inr hza)
            · exact Or.inr ⟨hza, hzb, hzM⟩

/-- For $d > 0$, a finite board $M$ is an $A$-situation modulo $d$ if and only if $M$ admits a
partition into pairwise disjoint two-element subsets whose sums are each divisible by $d$. -/
theorem isASituation_iff_exists_partition_pairs {d : ℕ} (hd : 0 < d) {M : Finset ℕ} :
    IsASituation d M ↔
      ∃ P : Finset (Finset ℕ),
        (∀ p ∈ P, p.card = 2 ∧ d ∣ p.sum id) ∧
        (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        P.biUnion id = M := by
  constructor
  · exact exists_partition_pairs_of_isASituation_aux hd M.card M rfl
  · rintro ⟨P, hP_pair, hP_disj, rfl⟩
    exact isASituation_biUnion_of_pairs hd P hP_pair hP_disj

private lemma aWinsByPairing_of_isASituation_aux {d : ℕ} (hd : 0 < d) :
    ∀ k, ∀ (M : Finset ℕ), M.card = k → 2 ≤ k → IsASituation d M →
      AWinsByPairing d M := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M hcard hk hA
    by_cases hk2 : k = 2
    · have hA' := (isASituation_def d M).mp hA
      have hM2 : M.card = 2 := hcard.trans hk2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hM2
      refine .term hM2 ?_
      rw [Finset.sum_pair hxy]
      have hxmod : x % d < d := Nat.mod_lt x hd
      have hx_pos : 0 < resCount d {x, y} (x % d) :=
        resCount_pos_iff.mpr ⟨x, by simp, rfl⟩
      by_cases hxI : x % d ∈ selfInvRes d
      · have heven := hA'.2 (x % d) hxI
        have hge2 : 2 ≤ resCount d {x, y} (x % d) := by
          obtain ⟨m, hm⟩ := heven; omega
        have hle := resCount_le_card d ({x, y} : Finset ℕ) (x % d)
        have hcard2 : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
        have heq_card : resCount d ({x, y} : Finset ℕ) (x % d) = ({x, y} : Finset ℕ).card := by
          omega
        have hymod : y % d = x % d := eq_of_resCount_eq_card heq_card y (by simp)
        change d ∣ (x + y)
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hymod, ← Nat.dvd_iff_mod_eq_zero]
        exact (mem_selfInvRes_iff hxmod).mp hxI
      · have hcomp_pos : 0 < resCount d {x, y} (d - x % d) := by
          rw [← hA'.1 (x % d) hxmod hxI]; exact hx_pos
        obtain ⟨z, hz_mem, hz_mod⟩ := resCount_pos_iff.mp hcomp_pos
        have hne_mod : x % d ≠ d - x % d := fun h ↦
          hxI ((mem_selfInvRes_iff_eq_sub hxmod).mpr (Or.inr h))
        have hz_eq_y : z = y := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl
          · exact False.elim (hne_mod hz_mod)
          · rfl
        subst hz_eq_y
        have hx0 : 0 < x % d := Nat.pos_of_ne_zero fun h ↦ hxI (h ▸ zero_mem_selfInvRes d)
        exact (dvd_add_iff_mod hd).mpr (Or.inr ⟨hx0, hz_mod⟩)
    · have hgt : 2 < M.card := by omega
      have hevenM : Even M.card := card_even_of_isASituation hd hA
      have hge4 : 4 ≤ M.card := by obtain ⟨m, hm⟩ := hevenM; omega
      refine .stepB hgt fun b hb ↦ ?_
      obtain ⟨a, ha, hpair, hA'⟩ := exists_partner_of_isASituation hd hA hb
      have hgt1 : 2 < (M.erase b).card := by
        rw [Finset.card_erase_of_mem hb]; omega
      have hcard' : ((M.erase b).erase a).card = k - 2 := by
        rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb, hcard]; omega
      exact .stepA hgt1 ha hpair
        (ih (k - 2) (by omega) ((M.erase b).erase a) hcard' (by omega) hA')

/-- For $d > 0$, from any finite board $M$ with $|M| \geq 2$ in an $A$-situation modulo $d$,
Player $A$ wins via the explicit modular pairing strategy `AWinsByPairing d M`. -/
theorem aWinsByPairing_of_isASituation {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hM : 2 ≤ M.card) (hA : IsASituation d M) : AWinsByPairing d M :=
  aWinsByPairing_of_isASituation_aux hd M.card M rfl hM hA

/-- For $d > 0$, from any finite board $M$ with $|M| \geq 2$ in an $A$-situation modulo $d$,
Player $A$ has a winning strategy when it is Player $B$'s turn to move. -/
theorem aWinsFrom_of_isASituation {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hM : 2 ≤ M.card) (hA : IsASituation d M) : AWinsFrom d M .B :=
  (aWinsByPairing_of_isASituation hd hM hA).to_aWinsFrom

/-- For $d > 0$ and a finite board $M$ with $|M| \geq 3$, if Player $A$ can erase one element
$a \in M$ to obtain an $A$-situation modulo $d$, then Player $A$ has a winning strategy when it is
Player $A$'s turn to move. -/
theorem aWinsFrom_A_of_exists_erase_isASituation {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hM : 3 ≤ M.card) (hex : ∃ a ∈ M, IsASituation d (M.erase a)) : AWinsFrom d M .A := by
  obtain ⟨a, ha, hA⟩ := hex
  refine .stepA (by omega) ha ?_
  have hcard' : 2 ≤ (M.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  exact aWinsFrom_of_isASituation hd hcard' hA

/-- Erasing an element $a \in M$ with residue $r_0 = a \bmod d < d$ yields an $A$-situation modulo
$d$ whenever all residues outside $\{r_0, d - r_0\}$ already satisfy the $A$-situation conditions
and the count at $r_0$ exceeds its target by one (namely $a_{r_0}$ is odd if $r_0 \in I_d$, or
$a_{r_0} = a_{d - r_0} + 1$ if $r_0 \notin I_d$). -/
theorem isASituation_erase_of_single_excess {d r₀ : ℕ} (hr₀ : r₀ < d)
    {M : Finset ℕ} {a : ℕ} (ha : a ∈ M) (hamod : a % d = r₀)
    (hnonI : ∀ r < d, r ∉ selfInvRes d →
      if r = r₀ then resCount d M r = resCount d M (d - r) + 1
      else if r = d - r₀ then resCount d M (d - r) = resCount d M r + 1
      else resCount d M r = resCount d M (d - r))
    (hI : ∀ r ∈ selfInvRes d,
      if r = r₀ then Odd (resCount d M r) else Even (resCount d M r)) :
    IsASituation d (M.erase a) := by
  rw [isASituation_def]
  constructor
  · intro r hrd hrI
    have h0ne : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
    have hselfne : r ≠ d - r := fun h ↦ hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (Or.inr h))
    rw [resCount_erase_eq ha, resCount_erase_eq ha, hamod]
    have hspec := hnonI r hrd hrI
    by_cases hr1 : r = r₀
    · subst hr1
      rw [ite_eq_left rfl, ite_eq_right hselfne]
      rw [ite_eq_left rfl] at hspec
      omega
    · by_cases hr2 : r = d - r₀
      · have hsub : r₀ = d - r := by omega
        rw [ite_eq_right (Ne.symm hr1), ite_eq_left hsub]
        rw [ite_eq_right hr1, ite_eq_left hr2] at hspec
        omega
      · have hsub : r₀ ≠ d - r := fun h ↦ hr2 (by omega)
        rw [ite_eq_right (Ne.symm hr1), ite_eq_right hsub]
        rw [ite_eq_right hr1, ite_eq_right hr2] at hspec
        exact hspec
  · intro r hrI
    rw [resCount_erase_eq ha, hamod]
    have hspec := hI r hrI
    by_cases hrr : r = r₀
    · subst hrr
      rw [ite_eq_left rfl]
      rw [ite_eq_left rfl] at hspec
      obtain ⟨k, hk⟩ := hspec
      exact ⟨k, by omega⟩
    · rw [ite_eq_right (Ne.symm hrr)]
      rw [ite_eq_right hrr] at hspec
      exact hspec

/-! ### Basic winning divisors depending on $n$ -/

private lemma exists_erase_isASituation_of_d_eq_sub_one_div_two {n : ℕ}
    (hn_ge : 5 ≤ n) (hn_odd : Odd n) :
    ∃ a ∈ initBoard n, IsASituation ((n - 1) / 2) ((initBoard n).erase a) := by
  set d := (n - 1) / 2
  have h2d : 2 * d + 1 = n := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have hd_pos : 0 < d := by omega
  have hdiv : n / d = 2 := by
    have h1 : n = 1 + d * 2 := by omega
    rw [h1, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega : 1 < d), Nat.zero_add]
  have hrem : rem n d = 1 := by
    rw [rem_apply]
    have h1 : n = 1 + d * 2 := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < d)]
  have hcnt : ∀ r < d, resCount d (initBoard n) r = if r = 1 then 3 else 2 := by
    intro r hr
    rw [resCount_initBoard n d r hd_pos hr, hdiv, hrem]
    by_cases h1 : r = 1
    · subst h1; simp
    · simp [h1, show ¬ (1 ≤ r ∧ r ≤ 1) by omega]
  have h1_mem : (1 : ℕ) ∈ initBoard n := by rw [mem_initBoard]; omega
  refine ⟨1, h1_mem, isASituation_erase_of_single_excess (by omega : 1 < d) h1_mem
    (Nat.mod_eq_of_lt (by omega)) ?_ ?_⟩
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
    rw [hcnt r hrd, hcnt (d - r) (by omega)]
    by_cases hr1 : r = 1
    · subst hr1
      have hne : d - 1 ≠ 1 := fun h ↦ hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (Or.inr h.symm))
      simp [hne]
    · by_cases hr2 : r = d - 1
      · subst hr2
        simp [hr1, show d - (d - 1) = 1 by omega]
      · simp [hr1, hr2, show d - r ≠ 1 by omega]
  · intro r hrI
    rw [hcnt r (mem_selfInvRes_lt hd_pos hrI)]
    split_ifs <;> exact ⟨1, rfl⟩

private lemma exists_erase_isASituation_of_d_eq_add_one_div_two {n : ℕ}
    (hn_ge : 5 ≤ n) (hn_odd : Odd n) :
    ∃ a ∈ initBoard n, IsASituation ((n + 1) / 2) ((initBoard n).erase a) := by
  set d := (n + 1) / 2
  have h2d : 2 * d = n + 1 := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have hd_pos : 0 < d := by omega
  have hdiv : n / d = 1 := by
    have h1 : n = (d - 1) + d * 1 := by omega
    rw [h1, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega : d - 1 < d), Nat.zero_add]
  have hrem : rem n d = d - 1 := by
    rw [rem_apply]
    have h1 : n = (d - 1) + d * 1 := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
  have hcnt : ∀ r < d, resCount d (initBoard n) r = if r = 0 then 1 else 2 := by
    intro r hr
    rw [resCount_initBoard n d r hd_pos hr, hdiv, hrem]
    by_cases h0 : r = 0
    · simp [h0]
    · simp [h0, show 1 ≤ r ∧ r ≤ d - 1 by omega]
  have hd_mem : d ∈ initBoard n := by rw [mem_initBoard]; omega
  refine ⟨d, hd_mem, isASituation_erase_of_single_excess hd_pos hd_mem (Nat.mod_self d) ?_ ?_⟩
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes d)
    rw [ite_eq_right hr0, ite_eq_right (by omega : r ≠ d - 0),
        hcnt r hrd, hcnt (d - r) (by omega),
        ite_eq_right hr0, ite_eq_right (by omega : d - r ≠ 0)]
  · intro r hrI
    have hrd : r < d := mem_selfInvRes_lt hd_pos hrI
    by_cases hr0 : r = 0
    · subst hr0; rw [ite_eq_left rfl, hcnt 0 hd_pos, ite_eq_left rfl]; exact ⟨0, rfl⟩
    · rw [ite_eq_right hr0, hcnt r hrd, ite_eq_right hr0]; exact ⟨1, rfl⟩

private lemma exists_erase_isASituation_of_d_eq_self {n : ℕ}
    (hn_ge : 5 ≤ n) (hn_odd : Odd n) :
    ∃ a ∈ initBoard n, IsASituation n ((initBoard n).erase a) := by
  have hd_pos : 0 < n := by omega
  have hcnt : ∀ r < n, resCount n (initBoard n) r = 1 := by
    intro r hr
    rw [resCount_initBoard n n r hd_pos hr, Nat.div_self hd_pos, rem_apply, Nat.mod_self n,
        ite_eq_right (by omega)]
  have hn_mem : n ∈ initBoard n := by rw [mem_initBoard]; omega
  refine ⟨n, hn_mem, isASituation_erase_of_single_excess hd_pos hn_mem (Nat.mod_self n) ?_ ?_⟩
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes n)
    rw [ite_eq_right hr0, ite_eq_right (by omega : r ≠ n - 0), hcnt r hrd, hcnt (n - r) (by omega)]
  · intro r hrI
    rw [selfInvRes_of_odd hn_odd, Finset.mem_singleton] at hrI
    subst hrI
    rw [ite_eq_left rfl, hcnt 0 hd_pos]
    exact ⟨0, rfl⟩

private lemma exists_erase_isASituation_of_d_eq_add_one {n : ℕ}
    (hn_ge : 5 ≤ n) (hn_odd : Odd n) :
    ∃ a ∈ initBoard n, IsASituation (n + 1) ((initBoard n).erase a) := by
  have hd_pos : 0 < n + 1 := by omega
  have hdiv : n / (n + 1) = 0 := Nat.div_eq_of_lt (by omega)
  have hrem : rem n (n + 1) = n := by rw [rem_apply]; exact Nat.mod_eq_of_lt (by omega)
  have hcnt : ∀ r < n + 1, resCount (n + 1) (initBoard n) r = if r = 0 then 0 else 1 := by
    intro r hr
    rw [resCount_initBoard n (n + 1) r hd_pos hr, hdiv, hrem]
    by_cases h0 : r = 0
    · subst h0; simp
    · simp [h0, show 1 ≤ r ∧ r ≤ n by omega]
  set half := (n + 1) / 2
  have hhalf_mem : half ∈ initBoard n := by rw [mem_initBoard]; omega
  have hhalf_lt : half < n + 1 := by omega
  have heven : Even (n + 1) := by obtain ⟨k, rfl⟩ := hn_odd; exact ⟨k + 1, by omega⟩
  refine ⟨half, hhalf_mem,
    isASituation_erase_of_single_excess hhalf_lt hhalf_mem (Nat.mod_eq_of_lt hhalf_lt) ?_ ?_⟩
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes _)
    have hsub0 : n + 1 - r ≠ 0 := by omega
    have hne_half : r ≠ half := fun h ↦ hrI (h ▸ half_mem_selfInvRes heven)
    have hne_sub : r ≠ n + 1 - half := by
      intro h; apply hne_half; obtain ⟨k, rfl⟩ := hn_odd; omega
    rw [ite_eq_right hne_half, ite_eq_right hne_sub, hcnt r hrd, hcnt (n + 1 - r) (by omega),
        ite_eq_right hr0, ite_eq_right hsub0]
  · intro r hrI
    rw [selfInvRes_of_even heven] at hrI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrI
    rcases hrI with rfl | rfl
    · rw [ite_eq_right (by omega : (0 : ℕ) ≠ half), hcnt 0 hd_pos, ite_eq_left rfl]
      exact ⟨0, rfl⟩
    · rw [ite_eq_left rfl, hcnt half hhalf_lt, ite_eq_right (by omega : half ≠ 0)]
      exact ⟨0, rfl⟩

private lemma exists_erase_isASituation_of_d_eq_add_two {n : ℕ}
    (hn_ge : 5 ≤ n) (hn_odd : Odd n) :
    ∃ a ∈ initBoard n, IsASituation (n + 2) ((initBoard n).erase a) := by
  have hd_pos : 0 < n + 2 := by omega
  have hdiv : n / (n + 2) = 0 := Nat.div_eq_of_lt (by omega)
  have hrem : rem n (n + 2) = n := by rw [rem_apply]; exact Nat.mod_eq_of_lt (by omega)
  have hcnt : ∀ r < n + 2,
      resCount (n + 2) (initBoard n) r = if r = 0 ∨ r = n + 1 then 0 else 1 := by
    intro r hr
    rw [resCount_initBoard n (n + 2) r hd_pos hr, hdiv, hrem]
    by_cases h0 : r = 0
    · simp [h0]
    · by_cases h1 : r = n + 1
      · simp [h1]
      · simp [h0, h1, show 1 ≤ r ∧ r ≤ n by omega]
  have h1_mem : (1 : ℕ) ∈ initBoard n := by rw [mem_initBoard]; omega
  have h1_lt : 1 < n + 2 := by omega
  have hn2_odd : Odd (n + 2) := by obtain ⟨k, rfl⟩ := hn_odd; exact ⟨k + 1, by omega⟩
  refine ⟨1, h1_mem,
    isASituation_erase_of_single_excess h1_lt h1_mem (Nat.mod_eq_of_lt h1_lt) ?_ ?_⟩
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes _)
    rw [hcnt r hrd, hcnt (n + 2 - r) (by omega)]
    by_cases hr1 : r = 1
    · subst hr1
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ ((1 : ℕ) = 0 ∨ 1 = n + 1)),
          ite_eq_left (Or.inr (by omega : n + 2 - 1 = n + 1))]
    · by_cases hr2 : r = n + 2 - 1
      · subst hr2
        rw [ite_eq_right hr1, ite_eq_left rfl,
            ite_eq_left (Or.inr (by omega : n + 2 - 1 = n + 1)),
            ite_eq_right (by omega : ¬ (n + 2 - (n + 2 - 1) = 0 ∨
              n + 2 - (n + 2 - 1) = n + 1))]
      · rw [ite_eq_right hr1, ite_eq_right hr2,
            ite_eq_right (by omega : ¬ (r = 0 ∨ r = n + 1)),
            ite_eq_right (by omega : ¬ (n + 2 - r = 0 ∨ n + 2 - r = n + 1))]
  · intro r hrI
    rw [selfInvRes_of_odd hn2_odd, Finset.mem_singleton] at hrI
    subst hrI
    rw [ite_eq_right (by omega : (0 : ℕ) ≠ 1), hcnt 0 hd_pos, ite_eq_left (Or.inl rfl)]
    exact ⟨0, rfl⟩

/-- On `initBoard n` for odd $n \geq 5$ and $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$,
Player $A$ has a first move creating an $A$-situation. -/
theorem exists_erase_isASituation_of_d_mem_basic {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2) :
    ∃ a ∈ initBoard n, IsASituation d ((initBoard n).erase a) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact exists_erase_isASituation_of_d_eq_sub_one_div_two hn_ge hn_odd
  · exact exists_erase_isASituation_of_d_eq_add_one_div_two hn_ge hn_odd
  · exact exists_erase_isASituation_of_d_eq_self hn_ge hn_odd
  · exact exists_erase_isASituation_of_d_eq_add_one hn_ge hn_odd
  · exact exists_erase_isASituation_of_d_eq_add_two hn_ge hn_odd

/-- For odd $n \geq 5$, Player $A$ has a winning strategy in $Z(n, d)$ whenever
$d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$. -/
theorem aWins_of_d_mem_basic {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2) :
    AWins n d := by
  have hcard : 3 ≤ (initBoard n).card := by rw [card_initBoard]; omega
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact aWinsFrom_A_of_exists_erase_isASituation (by omega) hcard
      (exists_erase_isASituation_of_d_eq_sub_one_div_two hn_ge hn_odd)
  · have hdvd : (n + 1) / 2 ∣ (n + 1) := by
      obtain ⟨k, rfl⟩ := hn_odd
      exact ⟨2, by omega⟩
    exact AWins.of_dvd hdvd
      (aWinsFrom_A_of_exists_erase_isASituation (by omega) hcard
        (exists_erase_isASituation_of_d_eq_add_one hn_ge hn_odd))
  · exact aWinsFrom_A_of_exists_erase_isASituation (by omega) hcard
      (exists_erase_isASituation_of_d_eq_self hn_ge hn_odd)
  · exact aWinsFrom_A_of_exists_erase_isASituation (by omega) hcard
      (exists_erase_isASituation_of_d_eq_add_one hn_ge hn_odd)
  · exact aWinsFrom_A_of_exists_erase_isASituation (by omega) hcard
      (exists_erase_isASituation_of_d_eq_add_two hn_ge hn_odd)

end Papers.arxiv_2508_00246
