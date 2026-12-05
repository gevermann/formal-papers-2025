module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Doost Ali Mojdeh,
   Mohsen Ghasemi, Hassan Khodaiemehr, "Some results on perfect codes in Cayley sum graphs",
   arXiv:2505.03952, https://arxiv.org/abs/2505.03952v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03952.V8nExamples

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Classification of Connected Subgroup Perfect and Total Perfect Codes of $V_{8n}$

This module completes Section 3 of Koohestani, Mojdeh, Ghasemi, and Khodaiemehr
(`arXiv:2505.03952v1`) under standard Lean axioms, formalizing Theorems 13 and 14, resolving the
discrepancies in Theorem 13
with explicit counterexamples and sharp repairs, and verifying joint non-vacuity on $V_{24}$
($n = 3$).

## Main declarations

* `Papers.arxiv_2505_03952.mem_v8nCandidateSubgroups_of_connected_isTotalPerfectCode`,
  `Papers.arxiv_2505_03952.mem_v8nCandidateSubgroups_iff_exists_connected_isTotalPerfectCode`,
  `Papers.arxiv_2505_03952.natCard_connectedSubgroupTotalPerfectCodes_v8n`:
  Theorem 14, proving that for every odd $n \ge 1$, the nontrivial subgroup
  total perfect codes of connected Cayley sum graphs on $V_{8n}$ are precisely the $2n + 2$
  subgroups in `v8nCandidateSubgroups n`.
* `Papers.arxiv_2505_03952.eq_an_or_anBSq_of_connected_isPerfectCode`,
  `Papers.arxiv_2505_03952.mem_v8nCandidateSubgroups_of_connected_isPerfectCode`:
  sharp upper bound for Theorem 13, showing every nontrivial subgroup
  perfect code of a connected Cayley sum graph on $V_{8n}$ ($n$ odd) is $\langle a^n \rangle$ or
  $\langle a^n b^2 \rangle$.
* `Papers.arxiv_2505_03952.not_exists_connected_isPerfectCode_ajB`,
  `Papers.arxiv_2505_03952.not_exists_connected_isPerfectCode_ajBCube`,
  `Papers.arxiv_2505_03952.not_exists_connected_isPerfectCode_v8n_one`:
  refutations of Theorem 13's inclusion of $\langle a^j b\rangle, \langle a^j b^3\rangle$ and of
  the $n = 1$ ($V_8$) case.
* `Papers.arxiv_2505_03952.v8nConnPerfectSet`,
  `Papers.arxiv_2505_03952.connected_cayleySumGraph_v8nConnPerfectSet`,
  `Papers.arxiv_2505_03952.iff_an_or_anBSq_of_three_le`,
  `Papers.arxiv_2505_03952.natCard_connectedSubgroupPerfectCodes_of_three_le`:
  sharp repair for odd $n \ge 3$ showing exact cardinality `2`.
* `Papers.arxiv_2505_03952.v24_joint_nonvacuity`: joint satisfaction check on $V_{24}$ ($n = 3$).

## Source correspondence

* Section 3, Theorem 13 (`main.tex`, lines 384–456):
  `mem_v8nCandidateSubgroups_of_connected_isPerfectCode`,
  `eq_an_or_anBSq_of_connected_isPerfectCode`, and the counterexamples/sharp repair below.
* Section 3, Theorem 14 (`main.tex`, lines 457–468):
  `mem_v8nCandidateSubgroups_of_connected_isTotalPerfectCode`,
  `mem_v8nCandidateSubgroups_iff_exists_connected_isTotalPerfectCode`,
  `natCard_connectedSubgroupTotalPerfectCodes_v8n`.

## Formalization Notes

* Theorem 13 (line 404): ruling out $H = \langle a^{2n/3} \rangle$ via
  $|X| + 1 = 8n/3 \implies |X| < 2n$ fails for $n \ge 3$; it is ruled out instead by coset
  collision inside $Y_1$ or $Y_2$.
* Theorem 13 (lines 385, 418–456): $\langle a^j b \rangle$ and $\langle a^j b^3 \rangle$ ($j$ odd)
  can never be perfect codes in any connected Cayley sum graph of $V_{8n}$ (since excluding their
  generator forces $X \cap Y_1 = \emptyset$, hence $Y_2 \subseteq X$ and $X \cap Z = \emptyset$,
  trapping $X \subseteq \langle a^2, b \rangle \ne V_{8n}$).
* Theorem 13 (line 385): at $n = 1$ ($V_8$), $Z = \{a, ab^2\} = \{a^n, a^n b^2\}$ is a single
  conjugacy class, so $0$ nontrivial subgroups are perfect codes in connected Cayley sum graphs of
  $V_8$ (not $2(1) + 2 = 4$). For odd $n \ge 3$, the exact count is `2` (`v8nSubgroupAn n` and
  `v8nSubgroupAnBSq n`), witnessed by `v8nConnPerfectSet n`.
* Theorem 14 (line 464): when $|Y| \le 4n$ and $Y$ contains only one of $Y_1, Y_2$, connectivity
  still forces a further element outside $Y_i$ so $|Y \setminus \{1\}| \ge 2n + 1$, giving
  $|H| \in \{2, 3\}$ and the exact classification of all $2n + 2$ subgroups.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2505_03952

private theorem mod4_cases3 (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private theorem mod2_cases3 (q : ZMod 2) : q = 0 ∨ q = 1 := by
  rcases q with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; rfl

private theorem exists_v8nElem3 (n : ℕ) (g : V8nGroup n) :
    ∃ (u : ZMod (2 * n)) (v : ZMod 4), g = v8nElem n u v :=
  v8nGroup_cases (P := fun g => ∃ u v, g = v8nElem n u v) (fun u v => ⟨u, v, rfl⟩) g

/-! ### Shared left-transversal obstruction lemmas for $V_{8n}$ -/

section ObstructionHelpers

private lemma two_le_natCard_of_ne_bot {n : ℕ} [NeZero n] {H : Subgroup (V8nGroup n)}
    (hH : H ≠ ⊥) : 2 ≤ Nat.card H := by
  have hex : ∃ x ∈ H, x ≠ (1 : V8nGroup n) := by
    by_contra hnone
    push Not at hnone
    apply hH
    rw [eq_bot_iff]
    intro x hx
    exact Subgroup.mem_bot.mpr (hnone x hx)
  obtain ⟨x, hxH, hx1⟩ := hex
  have hsub : ({1, x} : Set (V8nGroup n)) ⊆ (H : Set (V8nGroup n)) := by
    rintro y (rfl | rfl)
    · exact one_mem H
    · exact hxH
  have hpair : Nat.card ({1, x} : Set (V8nGroup n)) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair hx1.symm]
  have hle : Nat.card ({1, x} : Set (V8nGroup n)) ≤ Nat.card (H : Set (V8nGroup n)) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hpair] at hle
  exact hle

private lemma mem_leftCoset_collision_false {G : Type*} [Group G] {T : Set G} {H : Subgroup G}
    (hT : Subgroup.IsComplement T (H : Set G)) {x h : G} (hxT : x ∈ T) (hxhT : x * h ∈ T)
    (hhH : h ∈ H) (hh1 : h ≠ 1) : False := by
  have hpair := hT.1 (a₁ := (⟨x, hxT⟩, ⟨h, hhH⟩)) (a₂ := (⟨x * h, hxhT⟩, ⟨1, one_mem H⟩)) (by simp)
  have hh_eq : (⟨h, hhH⟩ : H) = ⟨1, one_mem H⟩ := (Prod.ext_iff.mp hpair).2
  exact hh1 (Subtype.ext_iff.mp hh_eq)

private lemma natCard_v8nSubgroupBSq_not_three_or_not_bSq {n : ℕ} (hn : Odd n)
    {T : Set (V8nGroup n)} {H : Subgroup (V8nGroup n)}
    (hT : Subgroup.IsComplement T (H : Set (V8nGroup n)))
    (hYi : v8nY1 n ⊆ T ∨ v8nY2 n ⊆ T)
    (hcard_two : Nat.card H = 2 ∨ Nat.card H = 3) :
    H ∈ v8nCandidateSubgroups n := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  rcases hcard_two with h2 | h3
  · rcases mem_v8nCandidateSubgroups_or_eq_bSq_of_card_two hn h2 with rfl | hcand
    · exfalso
      have hb2_mem : v8nElem n 0 2 ∈ v8nSubgroupBSq n := by
        rw [← SetLike.mem_coe, coe_v8nSubgroupBSq]; exact Or.inr rfl
      have hb2_ne : v8nElem n 0 2 ≠ 1 := by
        rw [ne_eq, ← v8nElem_zero_zero n, v8nElem_inj]; rintro ⟨_, h⟩; exact absurd h (by decide)
      rcases hYi with hY1 | hY2
      · have hx : v8nElem n 1 1 ∈ T :=
          hY1 ((mem_v8nY1_iff n 1 1).mpr ⟨v8nParity_one n, Or.inl rfl⟩)
        have hxh : v8nElem n 1 1 * v8nElem n 0 2 ∈ T := by
          rw [v8nElem_mul]
          simp only [v8nMod4Parity_one, v8nSign_zero_right, add_zero, v8nParity_zero, mul_zero,
            v8nHalfTurn_zero, show (1 + 2 : ZMod 4) = 3 by decide]
          exact hY1 ((mem_v8nY1_iff n 1 3).mpr ⟨v8nParity_one n, Or.inr rfl⟩)
        exact mem_leftCoset_collision_false hT hx hxh hb2_mem hb2_ne
      · have hx : v8nElem n 0 1 ∈ T :=
          hY2 ((mem_v8nY2_iff n 0 1).mpr ⟨v8nParity_zero n, Or.inl rfl⟩)
        have hxh : v8nElem n 0 1 * v8nElem n 0 2 ∈ T := by
          rw [v8nElem_mul]
          simp only [v8nMod4Parity_one, v8nSign_zero_right, add_zero, v8nParity_zero, mul_zero,
            v8nHalfTurn_zero, show (1 + 2 : ZMod 4) = 3 by decide]
          exact hY2 ((mem_v8nY2_iff n 0 3).mpr ⟨v8nParity_zero n, Or.inr rfl⟩)
        exact mem_leftCoset_collision_false hT hx hxh hb2_mem hb2_ne
    · exact hcand
  · exfalso
    obtain ⟨⟨m, rfl⟩, hHeq⟩ := eq_of_subgroup_card_three_v8n h3
    have hm_pos : 0 < m := by have := hn.pos; omega
    set g : V8nGroup (3 * m) := v8nA (3 * m) ^ (2 * (3 * m) / 3)
    have hgH : g ∈ H := by rw [hHeq]; exact Subgroup.mem_zpowers g
    have hg_ne : g ≠ 1 := by
      intro hg1
      have hHbot : H = ⊥ := by rw [hHeq, hg1, Subgroup.zpowers_one_eq_bot]
      have hcard1 : Nat.card H = 1 := by rw [hHbot]; exact Subgroup.card_bot
      omega
    have hdiv : 2 * (3 * m) / 3 = 2 * m := by omega
    have hg_elem : g = v8nElem (3 * m) ((2 * m : ℕ) : ZMod (2 * (3 * m))) 0 := by
      dsimp only [g]; rw [hdiv, v8nA_pow]
    have hg_par : v8nParity (3 * m) ((2 * m : ℕ) : ZMod (2 * (3 * m))) = 0 := by
      rw [v8nParity_natCast, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    rcases hYi with hY1 | hY2
    · have hx : v8nElem (3 * m) 1 1 ∈ T :=
        hY1 ((mem_v8nY1_iff (3 * m) 1 1).mpr ⟨v8nParity_one _, Or.inl rfl⟩)
      have hxh : v8nElem (3 * m) 1 1 * g ∈ T := by
        rw [hg_elem, v8nElem_mul]
        simp only [v8nMod4Parity_one, v8nSign_one, hg_par, mul_zero, v8nHalfTurn_zero, add_zero]
        exact hY1 ((mem_v8nY1_iff (3 * m) _ 1).mpr
          ⟨by rw [v8nParity_add, v8nParity_one, v8nParity_neg, hg_par, add_zero], Or.inl rfl⟩)
      exact mem_leftCoset_collision_false hT hx hxh hgH hg_ne
    · have hx : v8nElem (3 * m) 0 1 ∈ T :=
        hY2 ((mem_v8nY2_iff (3 * m) 0 1).mpr ⟨v8nParity_zero _, Or.inl rfl⟩)
      have hxh : v8nElem (3 * m) 0 1 * g ∈ T := by
        rw [hg_elem, v8nElem_mul]
        simp only [v8nMod4Parity_one, v8nSign_one, zero_add, hg_par, mul_zero, v8nHalfTurn_zero,
          add_zero]
        exact hY2 ((mem_v8nY2_iff (3 * m) _ 1).mpr
          ⟨by rw [v8nParity_neg, hg_par], Or.inl rfl⟩)
      exact mem_leftCoset_collision_false hT hx hxh hgH hg_ne

private lemma mem_v8nCandidateSubgroups_of_isComplement_aux {n : ℕ} (hn : Odd n)
    {T : Set (V8nGroup n)} {H : Subgroup (V8nGroup n)} (hH : H ≠ ⊥)
    (hT : Subgroup.IsComplement T (H : Set (V8nGroup n)))
    (hYi : v8nY1 n ⊆ T ∨ v8nY2 n ⊆ T) (hTcard : 2 * n + 1 ≤ Nat.card T) :
    H ∈ v8nCandidateSubgroups n := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have hmul : Nat.card T * Nat.card H = 8 * n :=
    hT.card_mul_card.trans (natCard_v8nGroup n)
  have h2le : 2 ≤ Nat.card H := two_le_natCard_of_ne_bot hH
  have hbound : (2 * n + 1) * Nat.card H ≤ 8 * n :=
    (Nat.mul_le_mul_right (Nat.card H) hTcard).trans hmul.le
  have hle3 : Nat.card H ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ Nat.card H := by omega
    have h4b : (2 * n + 1) * 4 ≤ (2 * n + 1) * Nat.card H := Nat.mul_le_mul_left _ h4
    omega
  have h23 : Nat.card H = 2 ∨ Nat.card H = 3 := by omega
  exact natCard_v8nSubgroupBSq_not_three_or_not_bSq hn hT hYi h23

private lemma subset_v8nY1_or_v8nY2_of_closure_eq_top {n : ℕ} (hn : Odd n)
    {X : Set (V8nGroup n)} (hX : IsNormalSubset X) (hgen : Subgroup.closure X = ⊤) :
    v8nY1 n ⊆ X ∨ v8nY2 n ⊆ X := by
  obtain ⟨x, hxX, hxX0⟩ := nonempty_inter_v8nX0_of_closure_eq_top hgen
  rw [v8nX0_def, Set.mem_union] at hxX0
  rcases hxX0 with hxY1 | hxY2
  · exact Or.inl (v8nY1_subset_of_nonempty_inter hn hX ⟨x, hxX, hxY1⟩)
  · exact Or.inr (v8nY2_subset_of_nonempty_inter hn hX ⟨x, hxX, hxY2⟩)

end ObstructionHelpers

/-! ### Theorem 14: Nontrivial Subgroup Total Perfect Codes of Connected $V_{8n}$ Graphs -/

section Theorem14

/-- **Theorem 14 (`\label{Th:V_8n}`, necessity)**: for every odd positive integer $n$, every
nontrivial subgroup total perfect code $H \ne \bot$ of any connected Cayley sum graph
$\mathrm{CS}(V_{8n}, Y)$ lies in `v8nCandidateSubgroups n` (whether `1 ∈ Y` or `1 ∉ Y`). -/
theorem mem_v8nCandidateSubgroups_of_connected_isTotalPerfectCode {n : ℕ} (hn : Odd n)
    {Y : Set (V8nGroup n)} (hY : IsNormalSubset Y) (hconn : (cayleySumGraph Y).Connected)
    {H : Subgroup (V8nGroup n)} (hH : H ≠ ⊥)
    (hTPC : IsTotalPerfectCode (cayleySumGraph Y) (H : Set (V8nGroup n))) :
    H ∈ v8nCandidateSubgroups n := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have hgen : Subgroup.closure Y = ⊤ :=
    ((connected_cayleySumGraph_iff_of_finite hY).mp hconn).1
  have hT : Subgroup.IsComplement (Y \ {1}) (H : Set (V8nGroup n)) :=
    isComplement_sdiff_singleton_one_of_isTotalPerfectCode hY hTPC
  have hsub_or : v8nY1 n ⊆ Y \ {1} ∨ v8nY2 n ⊆ Y \ {1} := by
    rcases subset_v8nY1_or_v8nY2_of_closure_eq_top hn hY hgen with h1 | h2
    · left
      intro x hx
      refine ⟨h1 hx, fun hx1 => ?_⟩
      rw [Set.mem_singleton_iff] at hx1
      exact one_notMem_v8nY1 n (hx1 ▸ hx)
    · right
      intro x hx
      refine ⟨h2 hx, fun hx1 => ?_⟩
      rw [Set.mem_singleton_iff] at hx1
      exact one_notMem_v8nY2 n (hx1 ▸ hx)
  have hTcard : 2 * n + 1 ≤ Nat.card (Y \ {1} : Set (V8nGroup n)) := by
    rcases hsub_or with hY1 | hY2
    · obtain ⟨z, hzY, hz2Z⟩ := nonempty_inter_v8nY2_union_v8nZ_of_closure_eq_top hgen
      have hz1 : z ≠ 1 := by
        intro hEq; subst hEq
        rcases hz2Z with h | h
        · exact one_notMem_v8nY2 n h
        · exact one_notMem_v8nZ n h
      have hz_sdiff : z ∈ Y \ {1} := ⟨hzY, hz1⟩
      have hz_not_Y1 : z ∉ v8nY1 n := by
        rcases hz2Z with h | h
        · exact Set.disjoint_right.mp (disjoint_v8nY1_v8nY2 n) h
        · exact fun hy1 => Set.disjoint_left.mp (disjoint_v8nX0_v8nZ n)
            (v8nX0_def n ▸ Or.inl hy1) h
      have hins : insert z (v8nY1 n) ⊆ Y \ {1} := by
        rintro w (rfl | hw)
        · exact hz_sdiff
        · exact hY1 hw
      have hcard_ins : Nat.card (insert z (v8nY1 n) : Set (V8nGroup n)) = 2 * n + 1 := by
        rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hz_not_Y1 (Set.toFinite _),
          ← Nat.card_coe_set_eq, natCard_v8nY1 n]
      have hle : Nat.card (insert z (v8nY1 n) : Set (V8nGroup n)) ≤
          Nat.card (Y \ {1} : Set (V8nGroup n)) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hins (Set.toFinite _)
      omega
    · obtain ⟨z, hzY, hz1Z⟩ := nonempty_inter_v8nY1_union_v8nZ_of_closure_eq_top hgen
      have hz1 : z ≠ 1 := by
        intro hEq; subst hEq
        rcases hz1Z with h | h
        · exact one_notMem_v8nY1 n h
        · exact one_notMem_v8nZ n h
      have hz_sdiff : z ∈ Y \ {1} := ⟨hzY, hz1⟩
      have hz_not_Y2 : z ∉ v8nY2 n := by
        rcases hz1Z with h | h
        · exact Set.disjoint_left.mp (disjoint_v8nY1_v8nY2 n) h
        · exact fun hy2 => Set.disjoint_left.mp (disjoint_v8nX0_v8nZ n)
            (v8nX0_def n ▸ Or.inr hy2) h
      have hins : insert z (v8nY2 n) ⊆ Y \ {1} := by
        rintro w (rfl | hw)
        · exact hz_sdiff
        · exact hY2 hw
      have hcard_ins : Nat.card (insert z (v8nY2 n) : Set (V8nGroup n)) = 2 * n + 1 := by
        rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hz_not_Y2 (Set.toFinite _),
          ← Nat.card_coe_set_eq, natCard_v8nY2 n]
      have hle : Nat.card (insert z (v8nY2 n) : Set (V8nGroup n)) ≤
          Nat.card (Y \ {1} : Set (V8nGroup n)) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hins (Set.toFinite _)
      omega
  exact mem_v8nCandidateSubgroups_of_isComplement_aux hn hH hT hsub_or hTcard

/-- **Theorem 14 (`\label{Th:V_8n}`, exact characterization)**: for odd positive $n$, a subgroup
$H \le V_{8n}$ is a nontrivial total perfect code of some connected Cayley sum graph on $V_{8n}$ if
and only if $H \in$ `v8nCandidateSubgroups n`. -/
theorem mem_v8nCandidateSubgroups_iff_exists_connected_isTotalPerfectCode {n : ℕ} (hn : Odd n)
    {H : Subgroup (V8nGroup n)} :
    (H ≠ ⊥ ∧ ∃ Y : Set (V8nGroup n), IsNormalSubset Y ∧ (cayleySumGraph Y).Connected ∧
        IsTotalPerfectCode (cayleySumGraph Y) (H : Set (V8nGroup n))) ↔
      H ∈ v8nCandidateSubgroups n := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  constructor
  · rintro ⟨hH, Y, hY, hconn, hTPC⟩
    exact mem_v8nCandidateSubgroups_of_connected_isTotalPerfectCode hn hY hconn hH hTPC
  · intro hcand
    have hcard2 : Nat.card H = 2 := by
      rcases mem_v8nCandidateSubgroups_iff.mp hcand with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact natCard_v8nSubgroupAn hn
      · exact natCard_v8nSubgroupAnBSq hn
      · exact natCard_v8nSubgroupAjB hn hj
      · exact natCard_v8nSubgroupAjBCube hn hj
    have hH : H ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.card_bot] at hcard2
      exact absurd hcard2 (by decide)
    exact ⟨hH, v8nY1 n ∪ v8nZ n, isNormalSubset_v8nY1_union_v8nZ n,
      (v8nGamma1_def n ▸ connected_v8nGamma1 n),
      (v8nGamma1_def n ▸ isTotalPerfectCode_v8nGamma1_of_mem_candidateSubgroups hn hcand)⟩

/-- **Theorem 14 (`\label{Th:V_8n}`, exact cardinality)**: for every odd $n \ge 1$, there exist
exact $2n + 2$ nontrivial subgroups of $V_{8n}$ serving as total perfect codes in connected Cayley
sum graphs of $V_{8n}$. -/
theorem natCard_connectedSubgroupTotalPerfectCodes_v8n {n : ℕ} (hn : Odd n) :
    Nat.card {H : Subgroup (V8nGroup n) | H ≠ ⊥ ∧ ∃ Y : Set (V8nGroup n),
      IsNormalSubset Y ∧ (cayleySumGraph Y).Connected ∧
      IsTotalPerfectCode (cayleySumGraph Y) (H : Set (V8nGroup n))} = 2 * n + 2 := by
  have heq : {H : Subgroup (V8nGroup n) | H ≠ ⊥ ∧ ∃ Y : Set (V8nGroup n),
      IsNormalSubset Y ∧ (cayleySumGraph Y).Connected ∧
      IsTotalPerfectCode (cayleySumGraph Y) (H : Set (V8nGroup n))} =
      v8nCandidateSubgroups n := by
    ext H
    exact mem_v8nCandidateSubgroups_iff_exists_connected_isTotalPerfectCode hn
  rw [heq, natCard_v8nCandidateSubgroups hn]

end Theorem14

/-! ### Theorem 13: Connected Subgroup Perfect Codes, Refutations, and Sharp Repair -/

section Theorem13

private lemma mem_v8nCandidateSubgroups_of_connected_isPerfectCode_aux {n : ℕ} (hn : Odd n)
    {X : Set (V8nGroup n)} (hX : IsNormalSubset X) (hconn : (cayleySumGraph X).Connected)
    {H : Subgroup (V8nGroup n)} (hH : H ≠ ⊥)
    (hPC : (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup n))) :
    H ∈ v8nCandidateSubgroups n ∧ (v8nY1 n ⊆ X ∨ v8nY2 n ⊆ X) := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have hgen : Subgroup.closure X = ⊤ :=
    ((connected_cayleySumGraph_iff_of_finite hX).mp hconn).1
  have hT : Subgroup.IsComplement (X ∪ {1}) (H : Set (V8nGroup n)) :=
    isComplement_union_singleton_one_of_isPerfectCode hX hPC
  have hYi : v8nY1 n ⊆ X ∨ v8nY2 n ⊆ X := subset_v8nY1_or_v8nY2_of_closure_eq_top hn hX hgen
  have hYiT : v8nY1 n ⊆ X ∪ {1} ∨ v8nY2 n ⊆ X ∪ {1} :=
    hYi.elim (fun h => Or.inl (h.trans Set.subset_union_left))
      (fun h => Or.inr (h.trans Set.subset_union_left))
  have hTcard : 2 * n + 1 ≤ Nat.card (X ∪ {1} : Set (V8nGroup n)) := by
    rcases hYi with h1 | h2
    · have hins : insert (1 : V8nGroup n) (v8nY1 n) ⊆ X ∪ {1} := by
        rintro w (rfl | hw)
        · exact Or.inr rfl
        · exact Or.inl (h1 hw)
      have hcard_ins : Nat.card (insert (1 : V8nGroup n) (v8nY1 n) : Set (V8nGroup n)) =
          2 * n + 1 := by
        rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (one_notMem_v8nY1 n) (Set.toFinite _),
          ← Nat.card_coe_set_eq, natCard_v8nY1 n]
      have hle : Nat.card (insert (1 : V8nGroup n) (v8nY1 n) : Set (V8nGroup n)) ≤
          Nat.card (X ∪ {1} : Set (V8nGroup n)) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hins (Set.toFinite _)
      omega
    · have hins : insert (1 : V8nGroup n) (v8nY2 n) ⊆ X ∪ {1} := by
        rintro w (rfl | hw)
        · exact Or.inr rfl
        · exact Or.inl (h2 hw)
      have hcard_ins : Nat.card (insert (1 : V8nGroup n) (v8nY2 n) : Set (V8nGroup n)) =
          2 * n + 1 := by
        rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (one_notMem_v8nY2 n) (Set.toFinite _),
          ← Nat.card_coe_set_eq, natCard_v8nY2 n]
      have hle : Nat.card (insert (1 : V8nGroup n) (v8nY2 n) : Set (V8nGroup n)) ≤
          Nat.card (X ∪ {1} : Set (V8nGroup n)) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hins (Set.toFinite _)
      omega
  exact ⟨mem_v8nCandidateSubgroups_of_isComplement_aux hn hH hT hYiT hTcard, hYi⟩

/-- **Theorem 13 (`\label{Th:V_8nPerfect}`, inclusion)**: for odd $n \ge 1$, every nontrivial
subgroup perfect code $H \ne \bot$ of a connected Cayley sum graph $\mathrm{CS}(V_{8n}, X)$ lies
in `v8nCandidateSubgroups n`. -/
theorem mem_v8nCandidateSubgroups_of_connected_isPerfectCode {n : ℕ} (hn : Odd n)
    {X : Set (V8nGroup n)} (hX : IsNormalSubset X) (hconn : (cayleySumGraph X).Connected)
    {H : Subgroup (V8nGroup n)} (hH : H ≠ ⊥)
    (hPC : (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup n))) :
    H ∈ v8nCandidateSubgroups n :=
  (mem_v8nCandidateSubgroups_of_connected_isPerfectCode_aux hn hX hconn hH hPC).1

private lemma not_connected_isPerfectCode_of_gen_in_v8nY1 {n : ℕ} (hn : Odd n)
    {X : Set (V8nGroup n)} (hX : IsNormalSubset X) (hconn : (cayleySumGraph X).Connected)
    {H : Subgroup (V8nGroup n)} {j : ZMod (2 * n)} {k₀ : ZMod 4}
    (hj : v8nParity n j = 1) (hk₀ : k₀ = 1 ∨ k₀ = 3)
    (hh₀H : v8nElem n j k₀ ∈ H) (hPC : (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup n))) :
    False := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have hgen : Subgroup.closure X = ⊤ :=
    ((connected_cayleySumGraph_iff_of_finite hX).mp hconn).1
  have hT : Subgroup.IsComplement (X ∪ {1}) (H : Set (V8nGroup n)) :=
    isComplement_union_singleton_one_of_isPerfectCode hX hPC
  have hh₀_ne : v8nElem n j k₀ ≠ 1 := by
    rw [ne_eq, ← v8nElem_zero_zero n, v8nElem_inj]
    rintro ⟨_, h⟩
    rcases hk₀ with rfl | rfl <;> exact absurd h (by decide)
  have hh₀_notX : v8nElem n j k₀ ∉ X := by
    intro hx
    have h1 := inter_subset_singleton_one_of_isPerfectCode hPC ⟨hh₀H, hx⟩
    exact hh₀_ne (Set.mem_singleton_iff.mp h1)
  have hX_disj_Y1 : Disjoint X (v8nY1 n) := by
    rw [Set.disjoint_left]
    intro x hxX hxY1
    have hY1 : v8nY1 n ⊆ X := v8nY1_subset_of_nonempty_inter hn hX ⟨x, hxX, hxY1⟩
    exact hh₀_notX (hY1 ((mem_v8nY1_iff n j k₀).mpr ⟨hj, hk₀⟩))
  have hY2_sub_X : v8nY2 n ⊆ X := by
    rcases subset_v8nY1_or_v8nY2_of_closure_eq_top hn hX hgen with hY1 | hY2
    · exfalso
      have hx : v8nElem n j k₀ ∈ v8nY1 n := (mem_v8nY1_iff n j k₀).mpr ⟨hj, hk₀⟩
      exact hh₀_notX (hY1 hx)
    · exact hY2
  obtain ⟨z, hzX, hzY1Z⟩ := nonempty_inter_v8nY1_union_v8nZ_of_closure_eq_top hgen
  have hzZ : z ∈ v8nZ n := hzY1Z.resolve_left fun hzY1 => Set.disjoint_left.mp hX_disj_Y1 hzX hzY1
  rcases exists_v8nElem3 n z with ⟨i, k, rfl⟩
  rw [mem_v8nZ_iff] at hzZ
  rcases hzZ with ⟨hi, hk⟩
  have hk_par : v8nMod4Parity k = 0 := (v8nMod4Parity_eq_zero_iff k).mpr hk
  have hprod_mem : v8nElem n i k * v8nElem n j k₀ ∈ v8nY2 n := by
    rw [v8nElem_mul]
    simp only [hk_par, v8nSign_zero, zero_mul, v8nHalfTurn_zero, add_zero, mem_v8nY2_iff,
      v8nParity_add, hi, hj, CharTwo.add_self_eq_zero, true_and]
    rcases hk with rfl | rfl <;> rcases hk₀ with rfl | rfl <;> decide
  exact mem_leftCoset_collision_false hT (Or.inl hzX) (Or.inl (hY2_sub_X hprod_mem)) hh₀H hh₀_ne

/-- **Sharp Theorem 13**: for every odd $n \ge 1$, every nontrivial
subgroup perfect code $H \ne \bot$ of a connected Cayley sum graph $\mathrm{CS}(V_{8n}, X)$ is
equal to $\langle a^n \rangle$ or $\langle a^n b^2 \rangle$. Neither $\langle a^j b \rangle$ nor
$\langle a^j b^3 \rangle$ ($j$ odd) can ever occur. -/
theorem eq_an_or_anBSq_of_connected_isPerfectCode {n : ℕ} (hn : Odd n)
    {X : Set (V8nGroup n)} (hX : IsNormalSubset X) (hconn : (cayleySumGraph X).Connected)
    {H : Subgroup (V8nGroup n)} (hH : H ≠ ⊥)
    (hPC : (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup n))) :
    H = v8nSubgroupAn n ∨ H = v8nSubgroupAnBSq n := by
  have hcand := mem_v8nCandidateSubgroups_of_connected_isPerfectCode hn hX hconn hH hPC
  rcases mem_v8nCandidateSubgroups_iff.mp hcand with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have hmem : v8nElem n j 1 ∈ v8nSubgroupAjB n j := by
      rw [v8nSubgroupAjB_def]; exact Subgroup.mem_zpowers _
    exact not_connected_isPerfectCode_of_gen_in_v8nY1 hn hX hconn hj (Or.inl rfl) hmem hPC
  · exfalso
    have hmem : v8nElem n j 3 ∈ v8nSubgroupAjBCube n j := by
      rw [v8nSubgroupAjBCube_def]; exact Subgroup.mem_zpowers _
    exact not_connected_isPerfectCode_of_gen_in_v8nY1 hn hX hconn hj (Or.inr rfl) hmem hPC

/-- Refutation of Theorem 13: for every odd $n \ge 1$ and odd $j$,
$\langle a^j b \rangle$ is never a perfect code of any connected Cayley sum graph on $V_{8n}$. -/
theorem not_exists_connected_isPerfectCode_ajB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    ¬ ∃ X : Set (V8nGroup n), IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
        (cayleySumGraph X).IsPerfectCode (v8nSubgroupAjB n j : Set (V8nGroup n)) := by
  rintro ⟨X, hX, hconn, hPC⟩
  have hmem : v8nElem n j 1 ∈ v8nSubgroupAjB n j := by
    rw [v8nSubgroupAjB_def]; exact Subgroup.mem_zpowers _
  exact not_connected_isPerfectCode_of_gen_in_v8nY1 hn hX hconn hj (Or.inl rfl) hmem hPC

/-- Refutation of Theorem 13: for every odd $n \ge 1$ and odd $j$,
$\langle a^j b^3 \rangle$ is never a perfect code of any connected Cayley sum graph on $V_{8n}$. -/
theorem not_exists_connected_isPerfectCode_ajBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    ¬ ∃ X : Set (V8nGroup n), IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
        (cayleySumGraph X).IsPerfectCode (v8nSubgroupAjBCube n j : Set (V8nGroup n)) := by
  rintro ⟨X, hX, hconn, hPC⟩
  have hmem : v8nElem n j 3 ∈ v8nSubgroupAjBCube n j := by
    rw [v8nSubgroupAjBCube_def]; exact Subgroup.mem_zpowers _
  exact not_connected_isPerfectCode_of_gen_in_v8nY1 hn hX hconn hj (Or.inr rfl) hmem hPC

/-- Counterexample for $n = 1$ ($V_8$) disproving Theorem 13: no
nontrivial subgroup of $V_8$ is a perfect code of any connected Cayley sum graph of $V_8$ (so the
exact count is $0$, not $2(1) + 2 = 4$). -/
theorem not_exists_connected_isPerfectCode_v8n_one :
    ¬ ∃ (H : Subgroup (V8nGroup 1)) (X : Set (V8nGroup 1)),
        H ≠ ⊥ ∧ IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
        (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup 1)) := by
  have hn : Odd 1 := by decide
  rintro ⟨H, X, hH, hX, hconn, hPC⟩
  have hgen : Subgroup.closure X = ⊤ :=
    ((connected_cayleySumGraph_iff_of_finite hX).mp hconn).1
  have hor := eq_an_or_anBSq_of_connected_isPerfectCode hn hX hconn hH hPC
  have hdisjZ : Disjoint X (v8nZ 1) := by
    have hZ_sub : v8nZ 1 ⊆ {v8nElem 1 1 0, v8nElem 1 1 2} := by
      intro z hz
      rcases exists_v8nElem3 1 z with ⟨i, k, rfl⟩
      rw [mem_v8nZ_iff] at hz
      rcases hz with ⟨hi, hk⟩
      have hi1 : i = 1 := by
        have hlt : i.val < 2 := ZMod.val_lt i
        by_cases h0 : i.val = 0
        · have hi0 : i = 0 := by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero]
          rw [hi0, v8nParity_zero] at hi
          exact absurd hi (by decide)
        · have h1 : i.val = 1 := by omega
          rw [← ZMod.natCast_zmod_val i, h1, Nat.cast_one]
      subst hi1
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hpair_disj : ∀ {k₀ : ZMod 4}, (k₀ = 0 ∨ k₀ = 2) →
        v8nElem 1 1 k₀ ∈ H → Disjoint X {v8nElem 1 1 0, v8nElem 1 1 2} := by
      intro k₀ hk₀ hkH
      rw [Set.disjoint_left]
      intro x hxX hxpair
      have hnot : v8nElem 1 1 k₀ ∉ X := fun hx => by
        have h1 := inter_subset_singleton_one_of_isPerfectCode hPC ⟨hkH, hx⟩
        rw [Set.mem_singleton_iff, ← v8nElem_zero_zero 1, v8nElem_inj] at h1
        rcases hk₀ with rfl | rfl
        · exact absurd h1.1 (by decide)
        · exact absurd h1.2 (by decide)
      have hconj_eq : conjClassV8n x = {v8nElem 1 1 0, v8nElem 1 1 2} := by
        have hneg1 : (-1 : ZMod (2 * 1)) = 1 := by decide
        rcases hxpair with rfl | rfl
        · rw [conjClassV8n_odd_a_zero 1 (v8nParity_one 1), hneg1]
        · rw [conjClassV8n_odd_a_two 1 (v8nParity_one 1), hneg1, Set.pair_comm]
      have hsub := hconj_eq ▸ isNormalSubset_iff_conjClassV8n_subset.mp hX x hxX
      rcases hk₀ with rfl | rfl
      · exact hnot (hsub (Or.inl rfl))
      · exact hnot (hsub (Or.inr rfl))
    rcases hor with rfl | rfl
    · have hmem : v8nElem 1 1 0 ∈ v8nSubgroupAn 1 := by
        rw [v8nSubgroupAn_def]; exact Subgroup.mem_zpowers _
      exact Set.disjoint_of_subset_right hZ_sub (hpair_disj (Or.inl rfl) hmem)
    · have hmem : v8nElem 1 1 2 ∈ v8nSubgroupAnBSq 1 := by
        rw [v8nSubgroupAnBSq_def]; exact Subgroup.mem_zpowers _
      exact Set.disjoint_of_subset_right hZ_sub (hpair_disj (Or.inr rfl) hmem)
  obtain ⟨z₁, hz₁X, hz₁mem⟩ := nonempty_inter_v8nY1_union_v8nZ_of_closure_eq_top hgen
  obtain ⟨z₂, hz₂X, hz₂mem⟩ := nonempty_inter_v8nY2_union_v8nZ_of_closure_eq_top hgen
  have hz₁Y1 : z₁ ∈ v8nY1 1 := hz₁mem.resolve_right (fun h => Set.disjoint_left.mp hdisjZ hz₁X h)
  have hz₂Y2 : z₂ ∈ v8nY2 1 := hz₂mem.resolve_right (fun h => Set.disjoint_left.mp hdisjZ hz₂X h)
  have hY1_sub : v8nY1 1 ⊆ X := v8nY1_subset_of_nonempty_inter hn hX ⟨z₁, hz₁X, hz₁Y1⟩
  have hY2_sub : v8nY2 1 ⊆ X := v8nY2_subset_of_nonempty_inter hn hX ⟨z₂, hz₂X, hz₂Y2⟩
  have hins : insert (1 : V8nGroup 1) (v8nX0 1) ⊆ X ∪ {1} := by
    rintro w (rfl | hw)
    · exact Or.inr rfl
    · rw [v8nX0_def, Set.mem_union] at hw
      exact hw.elim (fun h => Or.inl (hY1_sub h)) (fun h => Or.inl (hY2_sub h))
  have hcard5 : Nat.card (insert (1 : V8nGroup 1) (v8nX0 1) : Set (V8nGroup 1)) = 5 := by
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (one_notMem_v8nX0 1) (Set.toFinite _),
      ← Nat.card_coe_set_eq, natCard_v8nX0 1]
  have hle : Nat.card (insert (1 : V8nGroup 1) (v8nX0 1) : Set (V8nGroup 1)) ≤
      Nat.card (X ∪ {1} : Set (V8nGroup 1)) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hins (Set.toFinite _)
  have hmul := natCard_union_singleton_one_mul_eq hX hPC
  rw [natCard_v8nGroup 1] at hmul
  have h2le : 2 ≤ Nat.card H := two_le_natCard_of_ne_bot hH
  nlinarith

/-- Exact connected nontrivial subgroup perfect code count at $n = 1$ ($V_8$) is `0`. -/
theorem natCard_connectedSubgroupPerfectCodes_v8n_one :
    Nat.card {H : Subgroup (V8nGroup 1) | H ≠ ⊥ ∧ ∃ X : Set (V8nGroup 1),
      IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
      (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup 1))} = 0 := by
  have heq : {H : Subgroup (V8nGroup 1) | H ≠ ⊥ ∧ ∃ X : Set (V8nGroup 1),
      IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
      (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup 1))} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro ⟨hH, X, hX, hconn, hPC⟩
    exact not_exists_connected_isPerfectCode_v8n_one ⟨H, X, hH, hX, hconn, hPC⟩
  rw [heq, Nat.card_coe_set_eq, Set.ncard_empty]

/-- Canonical normal connection set $Y_1 \cup \{b^2\} \cup (Z \setminus \{a^n, a^n b^2\})$
witnessing that $\langle a^n \rangle$ and $\langle a^n b^2 \rangle$ are subgroup perfect codes
of a connected Cayley sum graph on $V_{8n}$ whenever $n \ge 3$ is odd. -/
def v8nConnPerfectSet (n : ℕ) : Set (V8nGroup n) :=
  v8nY1 n ∪ {v8nElem n 0 2} ∪ (v8nZ n \ {v8nElem n n 0, v8nElem n n 2})

theorem v8nConnPerfectSet_def (n : ℕ) :
    v8nConnPerfectSet n =
      v8nY1 n ∪ {v8nElem n 0 2} ∪ (v8nZ n \ {v8nElem n n 0, v8nElem n n 2}) := by
  rfl

private lemma isNormalSubset_pair_an_anBSq (n : ℕ) :
    IsNormalSubset ({v8nElem n n 0, v8nElem n n 2} : Set (V8nGroup n)) := by
  have hneg_n : -(n : ZMod (2 * n)) = n := by
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  rw [isNormalSubset_iff]
  intro g x hx
  rcases exists_v8nElem3 n g with ⟨u, v, rfl⟩
  have hstep : ∀ k : ZMod 4, k = 0 ∨ k = 2 →
      (v8nElem n u v)⁻¹ * v8nElem n n k * v8nElem n u v ∈
        ({v8nElem n n 0, v8nElem n n 2} : Set (V8nGroup n)) := by
    intro k hk
    have hk_par : v8nMod4Parity k = 0 := (v8nMod4Parity_eq_zero_iff k).mpr hk
    rw [v8nElem_conj, hk_par, v8nSign_zero, show (-1 + 1 : ZMod (2 * n)) = 0 by ring, zero_mul,
      add_zero]
    have hfirst : v8nSign (v8nMod4Parity v) (n : ZMod (2 * n)) = n := by
      rcases mod2_cases3 (v8nMod4Parity v) with hv | hv <;> simp [hv, hneg_n]
    rw [hfirst]
    have hhalf :
        v8nHalfTurn (v8nMod4Parity v * v8nParity n n + 0 * v8nParity n u) = 0 ∨
        v8nHalfTurn (v8nMod4Parity v * v8nParity n n + 0 * v8nParity n u) = 2 := by
      rcases mod2_cases3 (v8nMod4Parity v * v8nParity n n + 0 * v8nParity n u) with h | h
      · left; rw [h, v8nHalfTurn_zero]
      · right; rw [h, v8nHalfTurn_one]
    rcases hk with rfl | rfl <;> rcases hhalf with h | h <;> rw [h]
    · left; simp
    · right; simp
    · right; simp
    · left; simp [show (2 + 2 : ZMod 4) = 0 by decide]
  rcases hx with rfl | rfl
  · exact hstep 0 (Or.inl rfl)
  · exact hstep 2 (Or.inr rfl)

theorem isNormalSubset_v8nConnPerfectSet (n : ℕ) :
    IsNormalSubset (v8nConnPerfectSet n) := by
  have hb2_norm : IsNormalSubset ({v8nElem n 0 2} : Set (V8nGroup n)) := by
    rw [← conjClassV8n_b_sq n]
    exact isNormalSubset_conjClassV8n (v8nElem n 0 2)
  exact ((isNormalSubset_v8nY1 n).union hb2_norm).union
    ((isNormalSubset_v8nZ n).sdiff (isNormalSubset_pair_an_anBSq n))

theorem one_notMem_v8nConnPerfectSet (n : ℕ) : (1 : V8nGroup n) ∉ v8nConnPerfectSet n := by
  rintro ((hY1 | hb2) | ⟨hZ, _⟩)
  · exact one_notMem_v8nY1 n hY1
  · rw [Set.mem_singleton_iff, ← v8nElem_zero_zero n, v8nElem_inj] at hb2
    exact absurd hb2.2 (by decide)
  · exact one_notMem_v8nZ n hZ

private lemma one_ne_natCast_n {n : ℕ} (h3 : 3 ≤ n) :
    (1 : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) := by
  intro heq
  have h2n : NeZero (2 * n) := ⟨by omega⟩
  have hval := congrArg ZMod.val heq
  have hlt1 : 1 < 2 * n := by omega
  have hltn : n < 2 * n := by omega
  rw [ZMod.val_one'' (by omega), ZMod.val_natCast_of_lt hltn] at hval
  omega

/-- For odd $n \ge 3$, `cayleySumGraph (v8nConnPerfectSet n)` is connected. -/
theorem connected_cayleySumGraph_v8nConnPerfectSet {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    (cayleySumGraph (v8nConnPerfectSet n)).Connected := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have hnorm := isNormalSubset_v8nConnPerfectSet n
  rw [connected_cayleySumGraph_iff_of_finite hnorm]
  have h1_ne : (1 : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) := one_ne_natCast_n h3
  have ha10 : v8nElem n 1 0 ∈ v8nConnPerfectSet n := by
    refine Or.inr ⟨(mem_v8nZ_iff n 1 0).mpr ⟨v8nParity_one n, Or.inl rfl⟩, ?_⟩
    rintro (heq | heq)
    · exact h1_ne (v8nElem_inj.mp heq).1
    · exact absurd (v8nElem_inj.mp heq).2 (by decide)
  have ha12 : v8nElem n 1 2 ∈ v8nConnPerfectSet n := by
    refine Or.inr ⟨(mem_v8nZ_iff n 1 2).mpr ⟨v8nParity_one n, Or.inr rfl⟩, ?_⟩
    rintro (heq | heq)
    · exact absurd (v8nElem_inj.mp heq).2 (by decide)
    · exact h1_ne (v8nElem_inj.mp heq).1
  have hab : v8nElem n 1 1 ∈ v8nConnPerfectSet n :=
    Or.inl (Or.inl ((mem_v8nY1_iff n 1 1).mpr ⟨v8nParity_one n, Or.inl rfl⟩))
  have hb2 : v8nElem n 0 2 ∈ v8nConnPerfectSet n := Or.inl (Or.inr rfl)
  have hgen : Subgroup.closure (v8nConnPerfectSet n) = ⊤ := by
    rw [eq_top_iff]
    have ha : v8nA n ∈ Subgroup.closure (v8nConnPerfectSet n) := by
      rw [v8nA_eq_v8nElem]; exact Subgroup.subset_closure ha10
    have hb : v8nB n ∈ Subgroup.closure (v8nConnPerfectSet n) := by
      have hprod : (v8nA n)⁻¹ * v8nElem n 1 1 = v8nB n := by
        rw [v8nA_eq_v8nElem, v8nB_eq_v8nElem, v8nElem_inv, v8nElem_mul, v8nElem_inj]; simp
      rw [← hprod]; exact mul_mem (inv_mem ha) (Subgroup.subset_closure hab)
    refine v8nGroup_cases (fun i j _ => ?_)
    rw [v8nElem_eq_pow_mul_pow]; exact mul_mem (pow_mem ha i.val) (pow_mem hb j.val)
  have hKtop : Subgroup.closure ((v8nConnPerfectSet n)⁻¹ * v8nConnPerfectSet n) = ⊤ := by
    rw [eq_top_iff]
    have haK : v8nA n ∈ Subgroup.closure ((v8nConnPerfectSet n)⁻¹ * v8nConnPerfectSet n) := by
      have hprod : (v8nElem n 0 2)⁻¹ * v8nElem n 1 2 = v8nA n := by
        rw [v8nA_eq_v8nElem, inv_mul_eq_iff_eq_mul, v8nElem_mul, v8nElem_inj]
        simp [show (2 + 0 : ZMod 4) = 2 by decide]
      rw [← hprod]
      exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hb2) ha12)
    have hbK : v8nB n ∈ Subgroup.closure ((v8nConnPerfectSet n)⁻¹ * v8nConnPerfectSet n) := by
      have hprod : (v8nElem n 1 0)⁻¹ * v8nElem n 1 1 = v8nB n := by
        rw [v8nB_eq_v8nElem, v8nElem_inv, v8nElem_mul, v8nElem_inj]; simp
      rw [← hprod]
      exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr ha10) hab)
    refine v8nGroup_cases (fun i j _ => ?_)
    rw [v8nElem_eq_pow_mul_pow]; exact mul_mem (pow_mem haK i.val) (pow_mem hbK j.val)
  rw [hKtop, Subgroup.index_top]
  exact ⟨hgen, by decide⟩

private lemma mem_v8nConnPerfectSet_union_one_of_odd_b {n : ℕ} (i : ZMod (2 * n))
    {k : ZMod 4} (hk : k = 1 ∨ k = 3) :
    v8nElem n i k ∈ v8nConnPerfectSet n ∪ {1} ↔ v8nParity n i = 1 := by
  rw [v8nConnPerfectSet_def]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, ← v8nElem_zero_zero n,
    v8nElem_inj, mem_v8nY1_iff, mem_v8nZ_iff]
  constructor
  · rintro (((⟨hi1, _⟩ | ⟨_, h2⟩) | ⟨⟨_, hZ⟩, _⟩) | ⟨_, h0⟩)
    · exact hi1
    · rcases hk with rfl | rfl <;> exact absurd h2 (by decide)
    · rcases hk with rfl | rfl <;> rcases hZ with h | h <;> exact absurd h (by decide)
    · rcases hk with rfl | rfl <;> exact absurd h0 (by decide)
  · intro hi1
    exact Or.inl (Or.inl (Or.inl ⟨hi1, hk⟩))

private lemma mem_v8nConnPerfectSet_union_one_of_even_b {n : ℕ} (i : ZMod (2 * n))
    {k : ZMod 4} (hk : k = 0 ∨ k = 2) :
    v8nElem n i k ∈ v8nConnPerfectSet n ∪ {1} ↔
      i = 0 ∨ (v8nParity n i = 1 ∧ i ≠ n) := by
  rw [v8nConnPerfectSet_def]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff,
    ← v8nElem_zero_zero n, v8nElem_inj, mem_v8nY1_iff, mem_v8nZ_iff]
  constructor
  · rintro (((⟨_, hk13⟩ | ⟨hi0, _⟩) | ⟨⟨hi1, _⟩, hne⟩) | ⟨hi0, _⟩)
    · rcases hk with rfl | rfl <;> rcases hk13 with h | h <;> exact absurd h (by decide)
    · exact Or.inl hi0
    · right
      refine ⟨hi1, fun hin => hne ?_⟩
      rcases hk with rfl | rfl
      · exact Or.inl ⟨hin, rfl⟩
      · exact Or.inr ⟨hin, rfl⟩
    · exact Or.inl hi0
  · rintro (rfl | ⟨hi1, hin⟩)
    · rcases hk with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))
    · refine Or.inl (Or.inr ⟨⟨hi1, hk⟩, ?_⟩)
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hin h

private lemma even_b_flip_helper {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) :
    (i = 0 ∨ (v8nParity n i = 1 ∧ i ≠ n)) ↔
      ¬ (i + (n : ZMod (2 * n)) = 0 ∨
          (v8nParity n (i + (n : ZMod (2 * n))) = 1 ∧ i + (n : ZMod (2 * n)) ≠ n)) := by
  have h2n_eq : (n : ZMod (2 * n)) + n = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have h1 : i + (n : ZMod (2 * n)) = 0 ↔ i = n := by
    constructor
    · intro h
      calc i = i + (n + n) := by rw [h2n_eq, add_zero]
        _ = (i + n) + n := by ring
        _ = n := by rw [h, zero_add]
    · rintro rfl; exact h2n_eq
  have h2 : i + (n : ZMod (2 * n)) ≠ n ↔ i ≠ 0 := by simp
  rw [h1, h2, v8nParity_add, v8nParity_natCast_of_odd hn]
  rcases mod2_cases3 (v8nParity n i) with hi | hi
  · have hin : i ≠ n := fun heq => by
      have hpar := v8nParity_natCast_of_odd hn
      rw [← heq, hi] at hpar; exact absurd hpar (by decide)
    simp [hi, hin]
  · have hi0 : i ≠ 0 := fun heq => by rw [heq, v8nParity_zero] at hi; exact absurd hi (by decide)
    simp [hi, hi0]

private lemma isPerfectCode_v8nConnPerfectSet_an_or_anBSq {n : ℕ} (hn : Odd n)
    {l₀ : ZMod 4} (hl₀ : l₀ = 0 ∨ l₀ = 2) :
    (cayleySumGraph (v8nConnPerfectSet n)).IsPerfectCode
      ((Subgroup.zpowers (v8nElem n n l₀) : Subgroup (V8nGroup n)) : Set (V8nGroup n)) := by
  have hn_ne : (n : ZMod (2 * n)) ≠ 0 := fun h0 => by
    have hle := Nat.le_of_dvd hn.pos ((ZMod.natCast_eq_zero_iff n (2 * n)).mp h0)
    have := hn.pos; omega
  have hne : v8nElem n n l₀ ≠ 1 := by
    rw [ne_eq, ← v8nElem_zero_zero n, v8nElem_inj]
    rintro ⟨h1, _⟩; exact hn_ne h1
  have hsq : v8nElem n n l₀ ^ 2 = 1 := by
    rcases hl₀ with rfl | rfl
    · exact (v8nSubgroupAn_gen_spec hn).2
    · exact (v8nSubgroupAnBSq_gen_spec hn).2
  refine isPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nConnPerfectSet n)
    (one_notMem_v8nConnPerfectSet n) hne hsq ?_
  refine v8nGroup_cases (fun i k => ?_)
  rcases mod2_cases3 (v8nMod4Parity k) with hk_par | hk_par
  · have hk : k = 0 ∨ k = 2 := (v8nMod4Parity_eq_zero_iff k).mp hk_par
    have hk' : k + l₀ + v8nHalfTurn (0 * v8nParity n n) = 0 ∨
        k + l₀ + v8nHalfTurn (0 * v8nParity n n) = 2 := by
      rw [zero_mul, v8nHalfTurn_zero, add_zero]
      rcases hk with rfl | rfl <;> rcases hl₀ with rfl | rfl <;> decide
    rw [v8nElem_mul, hk_par, v8nSign_zero, mem_v8nConnPerfectSet_union_one_of_even_b i hk,
      mem_v8nConnPerfectSet_union_one_of_even_b _ hk']
    exact even_b_flip_helper hn i
  · have hk : k = 1 ∨ k = 3 := (v8nMod4Parity_eq_one_iff k).mp hk_par
    have hk' : k + l₀ + v8nHalfTurn (1 * v8nParity n n) = 1 ∨
        k + l₀ + v8nHalfTurn (1 * v8nParity n n) = 3 := by
      rw [one_mul, v8nParity_natCast_of_odd hn, v8nHalfTurn_one]
      rcases hk with rfl | rfl <;> rcases hl₀ with rfl | rfl <;> decide
    rw [v8nElem_mul, hk_par, v8nSign_one, mem_v8nConnPerfectSet_union_one_of_odd_b i hk,
      mem_v8nConnPerfectSet_union_one_of_odd_b _ hk', v8nParity_add, v8nParity_neg,
      v8nParity_natCast_of_odd hn]
    rcases mod2_cases3 (v8nParity n i) with hi | hi <;> simp [hi]

theorem isPerfectCode_v8nConnPerfectSet_an {n : ℕ} (hn : Odd n) :
    (cayleySumGraph (v8nConnPerfectSet n)).IsPerfectCode
      (v8nSubgroupAn n : Set (V8nGroup n)) := by
  rw [v8nSubgroupAn_def]
  exact isPerfectCode_v8nConnPerfectSet_an_or_anBSq hn (Or.inl rfl)

theorem isPerfectCode_v8nConnPerfectSet_anBSq {n : ℕ} (hn : Odd n) :
    (cayleySumGraph (v8nConnPerfectSet n)).IsPerfectCode
      (v8nSubgroupAnBSq n : Set (V8nGroup n)) := by
  rw [v8nSubgroupAnBSq_def]
  exact isPerfectCode_v8nConnPerfectSet_an_or_anBSq hn (Or.inr rfl)

/-- **Sharp characterization repairing Theorem 13 for odd $n \ge 3$**:
$H \le V_{8n}$ is a nontrivial subgroup perfect code of a connected Cayley sum graph on $V_{8n}$
if and only if $H = \langle a^n \rangle$ or $H = \langle a^n b^2 \rangle$. -/
theorem iff_an_or_anBSq_of_three_le {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n)
    {H : Subgroup (V8nGroup n)} :
    (H ≠ ⊥ ∧ ∃ X : Set (V8nGroup n), IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
        (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup n))) ↔
      H = v8nSubgroupAn n ∨ H = v8nSubgroupAnBSq n := by
  constructor
  · rintro ⟨hH, X, hX, hconn, hPC⟩
    exact eq_an_or_anBSq_of_connected_isPerfectCode hn hX hconn hH hPC
  · rintro (rfl | rfl)
    · have hne : v8nSubgroupAn n ≠ ⊥ := by
        intro hbot
        have h2 := natCard_v8nSubgroupAn hn
        rw [hbot, Subgroup.card_bot] at h2
        exact absurd h2 (by decide)
      exact ⟨hne, v8nConnPerfectSet n, isNormalSubset_v8nConnPerfectSet n,
        connected_cayleySumGraph_v8nConnPerfectSet hn h3, isPerfectCode_v8nConnPerfectSet_an hn⟩
    · have hne : v8nSubgroupAnBSq n ≠ ⊥ := by
        intro hbot
        have h2 := natCard_v8nSubgroupAnBSq hn
        rw [hbot, Subgroup.card_bot] at h2
        exact absurd h2 (by decide)
      exact ⟨hne, v8nConnPerfectSet n, isNormalSubset_v8nConnPerfectSet n,
        connected_cayleySumGraph_v8nConnPerfectSet hn h3, isPerfectCode_v8nConnPerfectSet_anBSq hn⟩

theorem v8nSubgroupAn_ne_v8nSubgroupAnBSq {n : ℕ} (hn : Odd n) :
    v8nSubgroupAn n ≠ v8nSubgroupAnBSq n := by
  have hn_ne : (n : ZMod (2 * n)) ≠ 0 := fun h0 => by
    have hle := Nat.le_of_dvd hn.pos ((ZMod.natCast_eq_zero_iff n (2 * n)).mp h0)
    have := hn.pos; omega
  intro heq
  have hmem : v8nElem n n 0 ∈ (v8nSubgroupAnBSq n : Set (V8nGroup n)) := by
    rw [← heq, coe_v8nSubgroupAn hn]; exact Or.inr rfl
  rw [coe_v8nSubgroupAnBSq hn, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← v8nElem_zero_zero n, v8nElem_inj, v8nElem_inj] at hmem
  rcases hmem with ⟨hn0_eq, _⟩ | ⟨_, h02⟩
  · exact hn_ne hn0_eq
  · exact absurd h02 (by decide)

/-- **Sharp cardinality repairing Theorem 13 for odd $n \ge 3$**: exact
number of nontrivial subgroups serving as perfect codes in connected Cayley sum graphs of $V_{8n}$
is `2`. -/
theorem natCard_connectedSubgroupPerfectCodes_of_three_le {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    Nat.card {H : Subgroup (V8nGroup n) | H ≠ ⊥ ∧ ∃ X : Set (V8nGroup n),
      IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
      (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup n))} = 2 := by
  have heq : {H : Subgroup (V8nGroup n) | H ≠ ⊥ ∧ ∃ X : Set (V8nGroup n),
      IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
      (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup n))} =
      {v8nSubgroupAn n, v8nSubgroupAnBSq n} := by
    ext H
    exact iff_an_or_anBSq_of_three_le hn h3
  rw [heq, Nat.card_coe_set_eq, Set.ncard_pair (v8nSubgroupAn_ne_v8nSubgroupAnBSq hn)]

end Theorem13

/-! ### Joint non-vacuity verification on $V_{24}$ ($n = 3$) and $V_8$ ($n = 1$) -/

section NonVacuity

/-- Joint non-vacuity verification on $V_{24}$ (`V8nGroup 3`, $n = 3$ odd and $3 \mid n$) and $V_8$
(`V8nGroup 1`), confirming all connected graph constructions, subgroup perfect and total perfect
code relations, refutations, and exact cardinalities (`8` connected STPCs and `2` connected SPCs on
$V_{24}$; `0` connected SPCs on $V_8$). -/
theorem v24_joint_nonvacuity :
    Odd (3 : ℕ) ∧
    (v8nGamma0 3).Connected ∧
    IsTotalPerfectCode (v8nGamma0 3) (v8nSubgroupAjB 3 1 : Set (V8nGroup 3)) ∧
    (v8nGamma1 3).Connected ∧
    IsTotalPerfectCode (v8nGamma1 3) (v8nSubgroupAn 3 : Set (V8nGroup 3)) ∧
    IsTotalPerfectCode (v8nGamma1 3) (v8nSubgroupAjB 3 1 : Set (V8nGroup 3)) ∧
    (v8nGamma2 3).Connected ∧
    IsTotalPerfectCode (v8nGamma2 3) (v8nSubgroupAn 3 : Set (V8nGroup 3)) ∧
    IsNormalSubset (v8nConnPerfectSet 3) ∧
    (cayleySumGraph (v8nConnPerfectSet 3)).Connected ∧
    (cayleySumGraph (v8nConnPerfectSet 3)).IsPerfectCode
      (v8nSubgroupAn 3 : Set (V8nGroup 3)) ∧
    (cayleySumGraph (v8nConnPerfectSet 3)).IsPerfectCode
      (v8nSubgroupAnBSq 3 : Set (V8nGroup 3)) ∧
    (¬ ∃ X : Set (V8nGroup 3), IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
      (cayleySumGraph X).IsPerfectCode (v8nSubgroupAjB 3 1 : Set (V8nGroup 3))) ∧
    Nat.card {H : Subgroup (V8nGroup 3) | H ≠ ⊥ ∧ ∃ Y : Set (V8nGroup 3),
      IsNormalSubset Y ∧ (cayleySumGraph Y).Connected ∧
      IsTotalPerfectCode (cayleySumGraph Y) (H : Set (V8nGroup 3))} = 8 ∧
    Nat.card {H : Subgroup (V8nGroup 3) | H ≠ ⊥ ∧ ∃ X : Set (V8nGroup 3),
      IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
      (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup 3))} = 2 ∧
    Nat.card {H : Subgroup (V8nGroup 1) | H ≠ ⊥ ∧ ∃ X : Set (V8nGroup 1),
      IsNormalSubset X ∧ (cayleySumGraph X).Connected ∧
      (cayleySumGraph X).IsPerfectCode (H : Set (V8nGroup 1))} = 0 := by
  have hn3 : Odd (3 : ℕ) := by decide
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  have h1par : v8nParity 3 (1 : ZMod (2 * 3)) = 1 := v8nParity_one 3
  refine ⟨hn3, connected_v8nGamma0 3, isTotalPerfectCode_v8nGamma0_ajB hn3 h1par,
    connected_v8nGamma1 3, isTotalPerfectCode_v8nGamma1_an hn3,
    isTotalPerfectCode_v8nGamma1_ajB hn3 h1par,
    connected_v8nGamma2 3, isTotalPerfectCode_v8nGamma2_an hn3,
    isNormalSubset_v8nConnPerfectSet 3,
    connected_cayleySumGraph_v8nConnPerfectSet hn3 (by decide),
    isPerfectCode_v8nConnPerfectSet_an hn3,
    isPerfectCode_v8nConnPerfectSet_anBSq hn3,
    not_exists_connected_isPerfectCode_ajB hn3 h1par, ?_, ?_,
    natCard_connectedSubgroupPerfectCodes_v8n_one⟩
  · simpa using natCard_connectedSubgroupTotalPerfectCodes_v8n hn3
  · exact natCard_connectedSubgroupPerfectCodes_of_three_le hn3 (by decide)

end NonVacuity

end Papers.arxiv_2505_03952
