module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00102.CirculantSandwich

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-3306 Base Circulants `S₁, S₂, S₃` and Sandwich Distance Invariance

Base jump-set components and exact shortest-path distance invariance at order `n = 3306`
(`m = 23`, `ℓ = 8`, `a = 137`, `r = 17`) supporting Appendix C of Stijn Cambie, *"Abundancy of
$z$-\v Solt\'es' digraphs"* (`arXiv:2501.00102v1`), under standard Lean axioms:

1. **Order-3306 jump sets (`circulantS₁`, `circulantS₂`, `circulantS₃`) and core sandwich bounds
   (`circulantMin3306`, `circulantMax3306`)**:
   `circulantMin3306 = circulantMinSet 23 8` and `circulantMax3306 = circulantMin3306 ∪ {7, 9,
   11}` bracket `S₁`, `S₂`, `S₃`.
2. **Exact distance preservation off `{1, 3, 5, 7, 9, 11}` (`dist_circulant_3306_sdiff`,
   `dist_deleteVert_circulant_3306_sdiff`) and exact `W(D) - W(D \ v)` evaluation
   (`totalDist_sub_deleteVert_3306_sdiff`)**:
   proving `IsSoltesDigraph (circulantDigraph 3306 Sᵢ)` for `i ∈ {1, 2, 3}` and providing the
   distance-invariance foundation for arbitrary digraphs sandwiched between `circulantMin3306`
   and `circulantMax3306`.

## Main declarations

- `Papers.arxiv_2501_00102.circulantMin3306`,
  `Papers.arxiv_2501_00102.circulantMax3306`,
  `Papers.arxiv_2501_00102.circulantS₁`,
  `Papers.arxiv_2501_00102.circulantS₂`,
  `Papers.arxiv_2501_00102.circulantS₃`,
  `Papers.arxiv_2501_00102.circulantCapPool3306`
- `Papers.arxiv_2501_00102.dist_circulant_3306_sdiff`,
  `Papers.arxiv_2501_00102.dist_circulant_3306_sdiff_of_mem`,
  `Papers.arxiv_2501_00102.dist_deleteVert_circulant_3306_sdiff`,
  `Papers.arxiv_2501_00102.dist_deleteVert_circulant_3306_sdiff_of_mem`,
  `Papers.arxiv_2501_00102.totalDist_sub_deleteVert_3306_sdiff`
- `Papers.arxiv_2501_00102.isSoltesDigraph_circulantS₁`,
  `Papers.arxiv_2501_00102.isSoltesDigraph_circulantS₂`,
  `Papers.arxiv_2501_00102.isSoltesDigraph_circulantS₃`

## Source correspondence

- `SD.tex`: Appendix C (lines 373–382).

## Formalization Notes

None in the scope of this base-circulant module (see
`Papers/arxiv_2501_00102/AsymmetricExample.lean` for the vertex-dependent construction).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-! ### Section 1: Order-3306 Jump Sets and Sandwich Distances -/

section JumpSetsAndDistances3306

/-- The common core jump set `circulantMinSet 23 8 = {2, 4, 6, 8, 10, 12, 13, 14, 15, 22, 23}`. -/
def circulantMin3306 : Finset ℕ := {2, 4, 6, 8, 10, 12, 13, 14, 15, 22, 23}

/-- The union jump set `{2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23}`. -/
def circulantMax3306 : Finset ℕ := {2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23}

/-- The first order-`3306` difference set `S₁ = circulantMin3306 ∪ {9}`. -/
def circulantS₁ : Finset ℕ := {2, 4, 6, 8, 9, 10, 12, 13, 14, 15, 22, 23}

/-- The second order-`3306` difference set `S₂ = circulantMin3306 ∪ {7}`. -/
def circulantS₂ : Finset ℕ := {2, 4, 6, 7, 8, 10, 12, 13, 14, 15, 22, 23}

/-- The third order-`3306` difference set `S₃ = circulantMin3306 ∪ {11}`. -/
def circulantS₃ : Finset ℕ := {2, 4, 6, 8, 10, 11, 12, 13, 14, 15, 22, 23}

/-- The odd jumps `{1, 3, 5, 7, 9, 11}` omitted from `circulantBaseSet 23 8` to form
`circulantMin3306`. -/
def circulantCapPool3306 : Finset ℕ := {1, 3, 5, 7, 9, 11}

/-- Expresses `circulantMin3306` as `circulantMinSet 23 8`. -/
lemma circulantMin3306_eq_minSet : circulantMin3306 = circulantMinSet 23 8 := by decide

/-- Expresses `circulantMin3306` by deleting `circulantCapPool3306` from `circulantBaseSet 23 8`. -/
lemma circulantMin3306_eq_sdiff :
    circulantMin3306 = circulantBaseSet 23 8 \ circulantCapPool3306 := by decide

/-- Expresses `circulantMax3306` by deleting `{1, 3, 5}` from `circulantBaseSet 23 8`. -/
lemma circulantMax3306_eq_sdiff :
    circulantMax3306 = circulantBaseSet 23 8 \ ({1, 3, 5} : Finset ℕ) := by decide

/-- Expresses `circulantS₁` by deleting `{1, 3, 5, 7, 11}` from `circulantBaseSet 23 8`. -/
lemma circulantS₁_eq_sdiff :
    circulantS₁ = circulantBaseSet 23 8 \ ({1, 3, 5, 7, 11} : Finset ℕ) := by decide

/-- Expresses `circulantS₂` by deleting `{1, 3, 5, 9, 11}` from `circulantBaseSet 23 8`. -/
lemma circulantS₂_eq_sdiff :
    circulantS₂ = circulantBaseSet 23 8 \ ({1, 3, 5, 9, 11} : Finset ℕ) := by decide

/-- Expresses `circulantS₃` by deleting `{1, 3, 5, 7, 9}` from `circulantBaseSet 23 8`. -/
lemma circulantS₃_eq_sdiff :
    circulantS₃ = circulantBaseSet 23 8 \ ({1, 3, 5, 7, 9} : Finset ℕ) := by decide

private lemma two_sum_circulantMin3306 :
    ∀ y ∈ Finset.Icc 16 34, ∃ a' ∈ circulantMin3306, ∃ b' ∈ circulantMin3306,
      a' + b' = y ∧ a' < b' := by decide

private lemma twice_non_top_in_Icc_16_34 :
    ∀ c ∈ circulantMin3306, c ≠ 22 → c ≠ 23 → 16 ≤ 2 * c →
      ∃ a' ∈ circulantMin3306, ∃ b' ∈ circulantMin3306, a' + b' = 2 * c ∧ a' < b' := by
  decide

private lemma half_decomposition_23_min3306 :
    ∃ x₁ ∈ circulantMin3306, ∃ x₂ ∈ circulantMin3306, x₁ + x₂ = 23 ∧ 1 ≤ x₁ ∧ x₁ < x₂ :=
  ⟨8, by decide, 15, by decide, rfl, by omega, by omega⟩

private lemma half_decomposition_22_min3306 :
    ∃ y₁ ∈ circulantMin3306, ∃ y₂ ∈ circulantMin3306, y₁ + y₂ = 22 ∧ 1 ≤ y₁ ∧ y₁ < y₂ :=
  ⟨8, by decide, 14, by decide, rfl, by omega, by omega⟩

private lemma forwardSteps_walk_list_3306_aux :
    ∀ k x : ℕ, forwardSteps 23 8 x = k →
      ∃ L : List ℕ, (∀ s ∈ L, s ∈ circulantBaseSet 23 8) ∧ L.sum = x ∧ L.length = k := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by
      by_contra hxpos
      have : 0 < forwardSteps 23 8 x :=
        (forwardSteps_pos_iff (m := 23) (ℓ := 8) (by omega) (by omega)).mpr
          (Nat.pos_of_ne_zero hxpos)
      omega
    subst hx0; exact ⟨[], by simp, rfl, rfl⟩
  | succ k ih =>
    intro x hx
    have hx1 : 1 ≤ x :=
      (forwardSteps_pos_iff (m := 23) (ℓ := 8) (by omega) (by omega)).mp (by omega)
    obtain ⟨s, hs, hsx, hpred⟩ :=
      forwardSteps_pred (m := 23) (ℓ := 8) (by omega) (by omega) (.inr (by omega)) hx1
    obtain ⟨L, hLB, hsum, hlen⟩ := ih (x - s) (by omega)
    exact ⟨s :: L, fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ hs) (hLB t),
      by simp [hsum, hsx], by simp [hlen]⟩

private lemma forwardSteps_walk_list_3306 (x : ℕ) :
    ∃ L : List ℕ, (∀ s ∈ L, s ∈ circulantBaseSet 23 8) ∧
      L.sum = x ∧ L.length = forwardSteps 23 8 x :=
  forwardSteps_walk_list_3306_aux (forwardSteps 23 8 x) x rfl

private lemma forwardSteps_le_sum_list_3306 :
    ∀ L : List ℕ, (∀ s ∈ L, s ∈ circulantBaseSet 23 8) →
      forwardSteps 23 8 L.sum ≤ L.length := by
  intro L hLB
  induction L with
  | nil => rw [List.sum_nil, forwardSteps_zero (by omega)]; exact Nat.zero_le _
  | cons s L ih =>
    have hs : s ∈ circulantBaseSet 23 8 := hLB s (by simp)
    have hL : ∀ t ∈ L, t ∈ circulantBaseSet 23 8 := fun t ht ↦ hLB t (by simp [ht])
    have ih' := ih hL
    have hstep := forwardSteps_step_add (m := 23) (ℓ := 8) (by omega) (by omega) (x := L.sum) hs
    simp only [List.sum_cons, List.length_cons, Nat.add_comm s L.sum] at hstep ⊢
    omega

private lemma exists_list_in_S_3306_aux {T S : Finset ℕ}
    (hT : T ⊆ circulantCapPool3306) (hS : S = circulantBaseSet 23 8 \ T) :
    ∀ k : ℕ, ∀ L : List ℕ,
      L.countP (fun s ↦ decide (s ∈ T)) = k →
      (∀ s ∈ L, s ∈ circulantBaseSet 23 8) →
      L.length = forwardSteps 23 8 L.sum →
      2 ≤ L.length →
      ∃ L' : List ℕ, (∀ s ∈ L', s ∈ S) ∧ L'.sum = L.sum ∧ L'.length = L.length ∧
        ((∃ a ∈ L', ∃ b ∈ L', a < b) ∨ ∀ s ∈ L', s = 23 ∨ s = 22) := by
  have hMin_sub : circulantMin3306 ⊆ S := by
    rw [hS, circulantMin3306_eq_sdiff]
    exact Finset.sdiff_subset_sdiff Subset.rfl hT
  have hMin_disj : ∀ x ∈ circulantMin3306, x ∉ circulantCapPool3306 := by decide
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L hcnt hLB hlen hlen2
    have hno_small_sum : ∀ (M : List ℕ), M.Perm L →
        ∀ a b R, M = a :: b :: R → 16 ≤ a + b := by
      intro M hperm a b R hM
      by_contra hlt
      have habB : a + b ∈ circulantBaseSet 23 8 := by
        have haB : a ∈ circulantBaseSet 23 8 := hLB a (hperm.mem_iff.mp (by simp [hM]))
        have hbB : b ∈ circulantBaseSet 23 8 := hLB b (hperm.mem_iff.mp (by simp [hM]))
        rw [mem_circulantBaseSet_iff] at haB hbB ⊢
        rcases haB with ⟨ha1, _⟩ | rfl | rfl <;> rcases hbB with ⟨hb1, _⟩ | rfl | rfl <;> omega
      have hRB : ∀ t ∈ R, t ∈ circulantBaseSet 23 8 := fun t ht ↦
        hLB t (hperm.mem_iff.mp (by simp [hM, ht]))
      have hfs := forwardSteps_le_sum_list_3306 ((a + b) :: R)
        (fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ habB) (hRB t))
      have hsum_eq : ((a + b) :: R).sum = L.sum := by
        have hs := hperm.sum_eq; rw [hM] at hs; simp only [List.sum_cons] at hs ⊢; omega
      have hlen_eq : ((a + b) :: R).length + 1 = L.length := by
        have hl := hperm.length_eq; rw [hM] at hl; simp only [List.length_cons] at hl ⊢; omega
      rw [hsum_eq, ← hlen] at hfs
      omega
    by_cases hT_hit : ∃ a ∈ L, a ∈ T
    · obtain ⟨a, haL, haT⟩ := hT_hit
      have hperm1 : (a :: L.erase a).Perm L := (List.perm_cons_erase haL).symm
      have hR1_len : 1 ≤ (L.erase a).length := by
        have := hperm1.length_eq; simp only [List.length_cons] at this; omega
      cases hRa : L.erase a with
      | nil => simp [hRa] at hR1_len
      | cons b R =>
        have hperm1' : (a :: b :: R).Perm L := hRa ▸ hperm1
        have ha_pool : a ∈ circulantCapPool3306 := hT haT
        have ha_le : a ≤ 11 := by
          simp only [circulantCapPool3306, Finset.mem_insert, Finset.mem_singleton] at ha_pool
          rcases ha_pool with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hbB : b ∈ circulantBaseSet 23 8 := hLB b (hperm1'.mem_iff.mp (by simp))
        have hb_le : b ≤ 23 := by rw [mem_circulantBaseSet_iff] at hbB; omega
        have h16 : 16 ≤ a + b := hno_small_sum (a :: b :: R) hperm1' a b R rfl
        obtain ⟨a', ha'M, b', hb'M, hab', hlt'⟩ :=
          two_sum_circulantMin3306 (a + b) (Finset.mem_Icc.mpr ⟨h16, by omega⟩)
        let L₁ := a' :: b' :: R
        have hL₁B : ∀ s ∈ L₁, s ∈ circulantBaseSet 23 8 := fun s hs ↦ by
          simp only [L₁, List.mem_cons] at hs
          rcases hs with rfl | rfl | hsR
          · exact circulantMinSet_subset_circulantBaseSet 23 8 (circulantMin3306_eq_minSet ▸ ha'M)
          · exact circulantMinSet_subset_circulantBaseSet 23 8 (circulantMin3306_eq_minSet ▸ hb'M)
          · exact hLB s (hperm1'.mem_iff.mp (by simp [hsR]))
        have ha'_notT : a' ∉ T := fun ha'T ↦ hMin_disj a' ha'M (hT ha'T)
        have hb'_notT : b' ∉ T := fun hb'T ↦ hMin_disj b' hb'M (hT hb'T)
        have hcnt_L : (a :: b :: R).countP (fun s ↦ decide (s ∈ T)) = k := by
          rw [← hcnt]
          exact hperm1'.countP_eq _
        have hcnt_L₁ : L₁.countP (fun s ↦ decide (s ∈ T)) < k := by
          simp only [L₁, List.countP_cons, haT, ha'_notT, hb'_notT, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte] at hcnt_L ⊢
          omega
        have hsum_L₁ : L₁.sum = L.sum := by
          have hs := hperm1'.sum_eq; simp only [L₁, List.sum_cons] at hs ⊢; omega
        have hlen_L₁ : L₁.length = L.length := by
          have hl := hperm1'.length_eq; simp only [L₁, List.length_cons] at hl ⊢; omega
        obtain ⟨L', hL'S, hL'sum, hL'len, hL'or⟩ :=
          ih (L₁.countP (fun s ↦ decide (s ∈ T))) hcnt_L₁ L₁ rfl hL₁B
            (by rw [hsum_L₁, hlen_L₁, hlen]) (by omega)
        exact ⟨L', hL'S, hL'sum.trans hsum_L₁, hL'len.trans hlen_L₁, hL'or⟩
    · push Not at hT_hit
      have hLS : ∀ s ∈ L, s ∈ S := fun s hs ↦ by
        rw [hS]; exact Finset.mem_sdiff.mpr ⟨hLB s hs, hT_hit s hs⟩
      by_cases hdist : ∃ a ∈ L, ∃ b ∈ L, a < b
      · exact ⟨L, hLS, rfl, rfl, .inl hdist⟩
      · push Not at hdist
        have hall_eq : ∀ a ∈ L, ∀ b ∈ L, a = b := fun a ha b hb ↦
          le_antisymm (hdist b hb a ha) (hdist a ha b hb)
        cases hL_eq : L with
        | nil => simp [hL_eq] at hlen2
        | cons c R =>
          have hcB : c ∈ circulantBaseSet 23 8 := hLB c (by simp [hL_eq])
          have hR_ne : R ≠ [] := by
            intro hnil; subst hnil; simp [hL_eq] at hlen2
          obtain ⟨d, hdR⟩ := List.exists_mem_of_ne_nil R hR_ne
          have hcd : c = d := hall_eq c (by simp [hL_eq]) d (by simp [hL_eq, hdR])
          rw [mem_circulantBaseSet_iff] at hcB
          rcases hcB with ⟨hc1, hcle⟩ | hc22 | hc23
          · have hpermR' : (d :: R.erase d).Perm R := (List.perm_cons_erase hdR).symm
            let R' := R.erase d
            have hsum_c : (c :: d :: R').sum = L.sum := by
              have := (List.Perm.cons c hpermR').sum_eq
              rw [← hL_eq] at this; exact this
            have hlen_c : (c :: d :: R').length = L.length := by
              have := (List.Perm.cons c hpermR').length_eq
              rw [← hL_eq] at this; exact this
            have hperm_c : (c :: d :: R').Perm L := by
              rw [hL_eq]; exact .cons c hpermR'
            have h16 : 16 ≤ 2 * c := by
              have h16' := hno_small_sum (c :: d :: R') hperm_c c d R' rfl
              omega
            by_cases hc21 : c ≤ 17
            · obtain ⟨a', ha'M, b', hb'M, hab', hlt'⟩ :=
                two_sum_circulantMin3306 (2 * c) (Finset.mem_Icc.mpr ⟨h16, by omega⟩)
              have hR'_S : ∀ t ∈ R', t ∈ S := fun t ht ↦
                hLS t (by
                  rw [hL_eq]
                  exact List.mem_cons_of_mem c (hpermR'.mem_iff.mp (List.mem_cons_of_mem d ht)))
              refine ⟨a' :: b' :: R', fun t ht ↦ ?_, ?_, ?_,
                .inl ⟨a', by simp, b', by simp, hlt'⟩⟩
              · simp only [List.mem_cons] at ht
                rcases ht with rfl | rfl | htR
                · exact hMin_sub ha'M
                · exact hMin_sub hb'M
                · exact hR'_S t htR
              · rw [← hL_eq, ← hsum_c]; simp only [List.sum_cons]; omega
              · rw [← hL_eq, ← hlen_c]; simp only [List.length_cons]
            · have hc22_or : c = 22 ∨ c = 23 := by
                have hcS : c ∈ S := hLS c (by simp [hL_eq])
                have hcP : c ∉ circulantCapPool3306 := by omega
                have hcB' : c ≤ 15 := hcle
                omega
              exact absurd hc22_or (by omega)
          · exact ⟨c :: R, fun s hs ↦ hLS s (hL_eq ▸ hs), by rw [← hL_eq],
              by rw [← hL_eq], .inr fun s hs ↦ by
                have := hall_eq s (hL_eq ▸ hs) c (by simp [hL_eq]); omega⟩
          · exact ⟨c :: R, fun s hs ↦ hLS s (hL_eq ▸ hs), by rw [← hL_eq],
              by rw [← hL_eq], .inr fun s hs ↦ by
                have := hall_eq s (hL_eq ▸ hs) c (by simp [hL_eq]); omega⟩

private lemma exists_list_in_S_3306 {T S : Finset ℕ}
    (hT : T ⊆ circulantCapPool3306) (hS : S = circulantBaseSet 23 8 \ T)
    (x : ℕ) (hx : 2 ≤ forwardSteps 23 8 x) :
    ∃ L : List ℕ, (∀ s ∈ L, s ∈ S) ∧ L.sum = x ∧ L.length = forwardSteps 23 8 x ∧
      ((∃ a ∈ L, ∃ b ∈ L, a < b) ∨ ∀ s ∈ L, s = 23 ∨ s = 22) := by
  obtain ⟨L, hLB, hsum, hlen⟩ := forwardSteps_walk_list_3306 x
  have hlen' : L.length = forwardSteps 23 8 L.sum := by rw [hsum]; exact hlen
  obtain ⟨L', hL'S, hL'sum, hL'len, hL'or⟩ :=
    exists_list_in_S_3306_aux hT hS (L.countP (fun s ↦ decide (s ∈ T))) L rfl hLB hlen'
      (by omega)
  exact ⟨L', hL'S, hL'sum.trans hsum, hL'len.trans hlen, hL'or⟩

private lemma walk_of_list_full_3306 {n : ℕ} {S : Finset ℕ} (u : ZMod n) :
    ∀ L : List ℕ, (∀ s ∈ L, s ∈ S) →
      (circulantDigraph n S).edist u (u + (L.sum : ZMod n)) ≤ L.length := by
  intro L hLS
  induction L generalizing u with
  | nil => simp
  | cons a R ih =>
    have ha : a ∈ S := hLS a (by simp)
    have hR : ∀ s ∈ R, s ∈ S := fun s hs ↦ hLS s (by simp [hs])
    have hadj : (circulantDigraph n S).Adj u (u + (a : ZMod n)) := .inr ⟨a, ha, rfl⟩
    have ih' := ih (u + (a : ZMod n)) hR
    calc (circulantDigraph n S).edist u (u + (((a :: R).sum : ℕ) : ZMod n))
        = (circulantDigraph n S).edist u ((u + (a : ZMod n)) + (R.sum : ZMod n)) := by
          simp [List.sum_cons, Nat.cast_add, add_assoc]
      _ ≤ (circulantDigraph n S).edist u (u + (a : ZMod n)) +
          (circulantDigraph n S).edist (u + (a : ZMod n))
            ((u + (a : ZMod n)) + (R.sum : ZMod n)) :=
          (circulantDigraph n S).edist_triangle _ _ _
      _ ≤ 1 + (R.length : ℕ∞) := add_le_add (Digraph.edist_le_of_adj hadj) ih'
      _ = (((a :: R).length : ℕ) : ℕ∞) := by simp [List.length_cons, Nat.cast_add]; ring

private lemma walk_of_list_deleteVert_3306 {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s) (u : {x : ZMod n // x ≠ 0}) :
    ∀ L : List ℕ, (∀ s ∈ L, s ∈ S) → ∀ hlt : u.1.val + L.sum < n,
      (deleteVert (circulantDigraph n S) 0).edist u
        ⟨u.1 + (L.sum : ZMod n), by
          intro h0
          have hsum_eq : u.1 + (L.sum : ZMod n) = ((u.1.val + L.sum : ℕ) : ZMod n) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [hsum_eq] at h0
          have hv := ZMod.val_natCast_of_lt hlt
          rw [h0, ZMod.val_zero] at hv
          have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
            u.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
          omega⟩ ≤ L.length := by
  intro L hLS hlt
  induction L generalizing u with
  | nil => simp
  | cons a R ih =>
    have ha : a ∈ S := hLS a (by simp)
    have hR : ∀ s ∈ R, s ∈ S := fun s hs ↦ hLS s (by simp [hs])
    have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
      u.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
    have ha1 : 1 ≤ a := hS a ha
    have hlt_a : u.1.val + a < n := by simp only [List.sum_cons] at hlt; omega
    let u' : {x : ZMod n // x ≠ 0} := ⟨u.1 + (a : ZMod n), fun h0 ↦ by
      have hcast : u.1 + (a : ZMod n) = ((u.1.val + a : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast] at h0
      have hv := ZMod.val_natCast_of_lt hlt_a
      rw [h0, ZMod.val_zero] at hv
      omega⟩
    have hu'_val : u'.1.val = u.1.val + a := by
      change (u.1 + (a : ZMod n)).val = u.1.val + a
      rw [show u.1 + (a : ZMod n) = ((u.1.val + a : ℕ) : ZMod n) by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]]
      exact ZMod.val_natCast_of_lt hlt_a
    have hadj : (deleteVert (circulantDigraph n S) 0).Adj u u' := by
      rw [deleteVert_adj, circulantDigraph_adj]
      exact .inr ⟨a, ha, rfl⟩
    have ih' := ih u' hR (by simp only [List.sum_cons] at hlt; omega)
    let tgt' : {x : ZMod n // x ≠ 0} := ⟨u'.1 + (R.sum : ZMod n), by
      intro h0
      have hcast : u'.1 + (R.sum : ZMod n) = ((u'.1.val + R.sum : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast] at h0
      have hv := ZMod.val_natCast_of_lt (show u'.1.val + R.sum < n by
        simp only [List.sum_cons] at hlt; omega)
      rw [h0, ZMod.val_zero] at hv
      omega⟩
    let tgt : {x : ZMod n // x ≠ 0} := ⟨u.1 + (((a :: R).sum : ℕ) : ZMod n), by
      intro h0
      have hcast : u.1 + (((a :: R).sum : ℕ) : ZMod n) =
          ((u.1.val + (a :: R).sum : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast] at h0
      have hv := ZMod.val_natCast_of_lt hlt
      rw [h0, ZMod.val_zero] at hv
      omega⟩
    have hdst_eq : tgt' = tgt := by
      ext1; simp [tgt', tgt, u', List.sum_cons, Nat.cast_add, add_assoc]
    calc (deleteVert (circulantDigraph n S) 0).edist u tgt
        = (deleteVert (circulantDigraph n S) 0).edist u tgt' := by rw [hdst_eq]
      _ ≤ (deleteVert (circulantDigraph n S) 0).edist u u' +
          (deleteVert (circulantDigraph n S) 0).edist u' tgt' :=
          (deleteVert (circulantDigraph n S) 0).edist_triangle u u' tgt'
      _ ≤ 1 + (R.length : ℕ∞) := add_le_add (Digraph.edist_le_of_adj hadj) ih'
      _ = (((a :: R).length : ℕ) : ℕ∞) := by simp [List.length_cons, Nat.cast_add]; ring

private lemma walk_of_list_deleteVert_wrap_3306 {n : ℕ} [NeZero n] {S : Finset ℕ}
    (u w : {x : ZMod n // x ≠ 0}) :
    ∀ L : List ℕ, (∀ s ∈ L, s ∈ S) → L.sum = n + w.1.val - u.1.val →
      (∀ i ≤ L.length, (L.take i).sum ≠ n - u.1.val) →
      (deleteVert (circulantDigraph n S) 0).edist u w ≤ L.length := by
  intro L hLS hsum havoid
  have htake_not_eq : ∀ i ≤ L.length, (u.1.val + (L.take i).sum) % n ≠ 0 := by
    intro i hi hmod
    have hlt_n : (L.take i).sum ≤ L.sum := by
      have htd := List.take_append_drop i L
      have hs := congrArg List.sum htd
      rw [List.sum_append] at hs
      omega
    have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
      u.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
    have hlt2n : u.1.val + (L.take i).sum < 2 * n := by
      have := w.1.val_lt; have := u.1.val_lt; omega
    have hdvd : n ∣ u.1.val + (L.take i).sum := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q, hq⟩ := hdvd
    rcases q with _ | _ | q
    · omega
    · exact havoid i hi (by omega)
    · have : n * 2 ≤ u.1.val + (L.take i).sum := by rw [hq]; nlinarith
      omega
  have hwalk_take : ∀ i : ℕ, ∀ hi : i ≤ L.length,
      (deleteVert (circulantDigraph n S) 0).edist u
        ⟨u.1 + ((L.take i).sum : ZMod n), by
          intro h0
          have hcast : u.1 + ((L.take i).sum : ZMod n) =
              ((u.1.val + (L.take i).sum : ℕ) : ZMod n) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [hcast, ZMod.natCast_eq_zero_iff] at h0
          exact htake_not_eq i hi (Nat.mod_eq_zero_of_dvd h0)⟩ ≤ i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi_lt : i < L.length := by omega
      have htake_succ : L.take (i + 1) = L.take i ++ [L[i]] :=
        List.take_succ_eq_append_getElem hi_lt
      have hLi : L[i] ∈ S := hLS L[i] (List.getElem_mem hi_lt)
      have hne_i : u.1 + ((L.take i).sum : ZMod n) ≠ 0 := by
        intro h0
        have hcast : u.1 + ((L.take i).sum : ZMod n) =
            ((u.1.val + (L.take i).sum : ℕ) : ZMod n) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.natCast_eq_zero_iff] at h0
        exact htake_not_eq i (by omega) (Nat.mod_eq_zero_of_dvd h0)
      let xᵢ : {x : ZMod n // x ≠ 0} := ⟨u.1 + ((L.take i).sum : ZMod n), hne_i⟩
      have hne_succ : u.1 + ((L.take (i + 1)).sum : ZMod n) ≠ 0 := by
        intro h0
        have hcast : u.1 + ((L.take (i + 1)).sum : ZMod n) =
            ((u.1.val + (L.take (i + 1)).sum : ℕ) : ZMod n) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.natCast_eq_zero_iff] at h0
        exact htake_not_eq (i + 1) hi (Nat.mod_eq_zero_of_dvd h0)
      let xᵢ1 : {x : ZMod n // x ≠ 0} := ⟨u.1 + ((L.take (i + 1)).sum : ZMod n), hne_succ⟩
      have hadj : (deleteVert (circulantDigraph n S) 0).Adj xᵢ xᵢ1 := by
        rw [deleteVert_adj, circulantDigraph_adj]
        refine .inr ⟨L[i], hLi, ?_⟩
        simp only [xᵢ, xᵢ1, htake_succ, List.sum_append, List.sum_singleton, Nat.cast_add]
        ring
      calc (deleteVert (circulantDigraph n S) 0).edist u xᵢ1
          ≤ (deleteVert (circulantDigraph n S) 0).edist u xᵢ +
              (deleteVert (circulantDigraph n S) 0).edist xᵢ xᵢ1 :=
              (deleteVert (circulantDigraph n S) 0).edist_triangle u xᵢ xᵢ1
        _ ≤ (i : ℕ∞) + 1 := add_le_add (ih (by omega)) (Digraph.edist_le_of_adj hadj)
        _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hfinal := hwalk_take L.length le_rfl
  have htake_full : (⟨u.1 + ((L.take L.length).sum : ZMod n), by
      intro h0
      have hcast : u.1 + ((L.take L.length).sum : ZMod n) =
          ((u.1.val + (L.take L.length).sum : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.natCast_eq_zero_iff] at h0
      exact htake_not_eq L.length le_rfl (Nat.mod_eq_zero_of_dvd h0)⟩ :
        {x : ZMod n // x ≠ 0}) = w := by
    apply Subtype.ext
    dsimp only
    rw [List.take_length, hsum]
    have hu_lt := u.1.val_lt
    have hsum_eq : u.1 + ((n + w.1.val - u.1.val : ℕ) : ZMod n) = ((n + w.1.val : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [hsum_eq, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  rwa [htake_full] at hfinal

private lemma walk_deleteVert_down_3306 {n : ℕ} [NeZero n] (S : Finset ℕ)
    (u w : {x : ZMod n // x ≠ 0}) (hwu : w.1.val ≤ u.1.val) :
    (deleteVert (circulantDigraph n S) 0).dist u w ≤ u.1.val - w.1.val := by
  have hw1 : 1 ≤ w.1.val := Nat.pos_of_ne_zero fun hz ↦
    w.2 (ZMod.val_injective n (hz.trans ZMod.val_zero.symm))
  have hu_lt := u.1.val_lt
  suffices h : ∀ k : ℕ, ∀ hk : w.1.val + k ≤ u.1.val,
      (deleteVert (circulantDigraph n S) 0).edist
        ⟨((w.1.val + k : ℕ) : ZMod n), fun h0 ↦ by
          have hv := ZMod.val_natCast_of_lt (show w.1.val + k < n by omega)
          rw [h0, ZMod.val_zero] at hv; omega⟩ w ≤ k by
    have h0 := h (u.1.val - w.1.val) (by omega)
    have heq : (⟨((w.1.val + (u.1.val - w.1.val) : ℕ) : ZMod n), fun h0 ↦ by
        have hv := ZMod.val_natCast_of_lt (show w.1.val + (u.1.val - w.1.val) < n by omega)
        rw [h0, ZMod.val_zero] at hv; omega⟩ : {x : ZMod n // x ≠ 0}) = u := by
      apply Subtype.ext
      dsimp only
      rw [Nat.add_sub_cancel' hwu, ZMod.natCast_zmod_val]
    rw [heq] at h0
    rw [Digraph.dist_def]
    exact ENat.toNat_le_of_le_natCast h0
  intro k hk
  induction k with
  | zero =>
    have heq : (⟨((w.1.val + 0 : ℕ) : ZMod n), fun h0 ↦ by
        have hv := ZMod.val_natCast_of_lt (show w.1.val + 0 < n by omega)
        rw [h0, ZMod.val_zero] at hv; omega⟩ : {x : ZMod n // x ≠ 0}) = w := by
      apply Subtype.ext; dsimp only; simp
    rw [heq]; simp
  | succ k ih =>
    let xk1 : {x : ZMod n // x ≠ 0} := ⟨((w.1.val + (k + 1) : ℕ) : ZMod n), fun h0 ↦ by
      have hv := ZMod.val_natCast_of_lt (show w.1.val + (k + 1) < n by omega)
      rw [h0, ZMod.val_zero] at hv; omega⟩
    let xk : {x : ZMod n // x ≠ 0} := ⟨((w.1.val + k : ℕ) : ZMod n), fun h0 ↦ by
      have hv := ZMod.val_natCast_of_lt (show w.1.val + k < n by omega)
      rw [h0, ZMod.val_zero] at hv; omega⟩
    have hadj : (deleteVert (circulantDigraph n S) 0).Adj xk1 xk := by
      rw [deleteVert_adj, circulantDigraph_adj]
      exact .inl (by simp only [xk1, xk, Nat.cast_add, Nat.cast_one]; ring)
    calc (deleteVert (circulantDigraph n S) 0).edist xk1 w
        ≤ (deleteVert (circulantDigraph n S) 0).edist xk1 xk +
            (deleteVert (circulantDigraph n S) 0).edist xk w :=
            (deleteVert (circulantDigraph n S) 0).edist_triangle xk1 xk w
      _ ≤ 1 + (k : ℕ∞) := add_le_add (Digraph.edist_le_of_adj hadj) (ih (by omega))
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma pool_mem_succ_in_min3306 :
    ∀ k ∈ circulantCapPool3306, k + 1 ∈ circulantMin3306 := by decide

private lemma pool_mem_bounds_all :
    ∀ k ∈ circulantCapPool3306, 1 ≤ k ∧ k ≤ 11 := by decide

private lemma s_mem_circulantMin3306_succ {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306)
    {k : ℕ} (hkT : k ∈ T) : k + 1 ∈ circulantBaseSet 23 8 \ T := by
  have hk1 : k + 1 ∈ circulantMin3306 := pool_mem_succ_in_min3306 k (hT hkT)
  rw [circulantMin3306_eq_sdiff] at hk1
  exact Finset.sdiff_subset_sdiff Subset.rfl hT hk1

private lemma pool_mem_bounds {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306) {k : ℕ}
    (hkT : k ∈ T) : 1 ≤ k ∧ k ≤ 11 :=
  pool_mem_bounds_all k (hT hkT)

private lemma circulantMin3306_subset_sdiff {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306) :
    circulantMin3306 ⊆ circulantBaseSet 23 8 \ T := by
  rw [circulantMin3306_eq_sdiff]
  exact Finset.sdiff_subset_sdiff Subset.rfl hT

private lemma dist_circulant_3306_sdiff_zero {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306)
    (x : ZMod 3306) (hx_not_T : x.val ∉ T) :
    (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)).dist 0 x =
      (circulantDigraph 3306 (circulantBaseSet 23 8)).dist 0 x := by
  let S := circulantBaseSet 23 8 \ T
  have hS_sub : S ⊆ circulantBaseSet 23 8 := Finset.sdiff_subset
  have hscS : (circulantDigraph 3306 S).IsStronglyConnected :=
    isStronglyConnected_circulantDigraph 3306 S
  have hle_full : (circulantDigraph 3306 (circulantBaseSet 23 8)).dist 0 x ≤
      (circulantDigraph 3306 S).dist 0 x := by
    let φ : (circulantDigraph 3306 S).Hom (circulantDigraph 3306 (circulantBaseSet 23 8)) :=
      { toFun := id, map_rel' := fun {_ _} h ↦ circulantDigraph_mono 3306 hS_sub h }
    have he := Digraph.Hom.edist_le φ 0 x
    have htop := hscS.edist_ne_top 0 x
    rw [Digraph.dist_def, Digraph.dist_def]
    exact ENat.toNat_le_toNat he htop
  refine le_antisymm ?_ hle_full
  have hbase := dist_circulantBaseSet_zero_aux (m := 23) (ℓ := 8) (a := 137) (r := 17)
    (by omega) (by omega) (.inr (by omega)) (by omega) (by omega) (by omega) x
  change (circulantDigraph 3306 (circulantBaseSet 23 8)).dist 0 x =
      min (forwardSteps 23 8 x.val) (3306 - x.val) at hbase
  rw [hbase]
  rcases le_total (forwardSteps 23 8 x.val) (3306 - x.val) with hfs_le | hsub_le
  · rw [min_eq_left hfs_le]
    rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
    · have : x = 0 := ZMod.val_injective 3306 (hx0.trans ZMod.val_zero.symm)
      subst this; simp
    · have hfs_pos : 1 ≤ forwardSteps 23 8 x.val :=
        (forwardSteps_pos_iff (m := 23) (ℓ := 8) (by omega) (by omega)).mpr hxpos
      rcases eq_or_lt_of_le hfs_pos with hfs1 | hfs2
      · have hxB : x.val ∈ circulantBaseSet 23 8 := by
          have hle1 := (forwardSteps_le_iff (m := 23) (ℓ := 8) (by omega) (by omega) x.val 1).mp
            (by omega)
          rw [mem_circulantBaseSet_iff]
          rcases hle1 with ⟨_, _⟩ | ⟨_, h1 | ⟨_, _⟩⟩ <;> omega
        have hxS : x.val ∈ S := Finset.mem_sdiff.mpr ⟨hxB, hx_not_T⟩
        have hadj : (circulantDigraph 3306 S).Adj 0 x :=
          .inr ⟨x.val, hxS, by rw [zero_add, ZMod.natCast_zmod_val]⟩
        exact (hscS.dist_le_of_adj hadj).trans (by omega)
      · obtain ⟨L, hLS, hsum, hlen, _⟩ :=
          exists_list_in_S_3306 hT (rfl : S = circulantBaseSet 23 8 \ T) x.val hfs2
        have hed := walk_of_list_full_3306 (n := 3306) (S := S) 0 L hLS
        rw [zero_add, hsum, ZMod.natCast_zmod_val] at hed
        have hlen' : (circulantDigraph 3306 S).edist 0 x ≤ (forwardSteps 23 8 x.val : ℕ∞) := by
          simpa [hlen] using hed
        rw [Digraph.dist_def]
        exact ENat.toNat_le_of_le_natCast hlen'
  · rw [min_eq_right hsub_le]
    have hstep : ∀ k : ℕ, (circulantDigraph 3306 S).dist 0 (0 - (k : ZMod 3306)) ≤ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hadj : (circulantDigraph 3306 S).Adj (0 - (k : ZMod 3306))
            (0 - ((k + 1 : ℕ) : ZMod 3306)) := .inl (by push_cast; ring)
        have htri := hscS.dist_triangle 0 (0 - (k : ZMod 3306)) (0 - ((k + 1 : ℕ) : ZMod 3306))
        have h1 := hscS.dist_le_of_adj hadj
        omega
    have hx_eq : 0 - ((3306 - x.val : ℕ) : ZMod 3306) = x := by
      have hxlt := x.val_lt
      rw [zero_sub, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg,
        ZMod.natCast_zmod_val]
    simpa [hx_eq] using hstep (3306 - x.val)

/-- Shortest-path distance invariance in `circulantDigraph 3306 (circulantBaseSet 23 8 \ T)`
when `(w - u).val ∉ T` for any `T ⊆ {1, 3, 5, 7, 9, 11}`. -/
theorem dist_circulant_3306_sdiff {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306)
    (u w : ZMod 3306) (hwu : (w - u).val ∉ T) :
    (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)).dist u w =
      (circulantDigraph 3306 (circulantBaseSet 23 8)).dist u w := by
  have hiso1 := (circulantShiftIso 3306 (circulantBaseSet 23 8 \ T) (-u)).dist_eq u w
  have hiso2 := (circulantShiftIso 3306 (circulantBaseSet 23 8) (-u)).dist_eq u w
  simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hiso1 hiso2
  rw [← hiso1, ← hiso2]
  exact dist_circulant_3306_sdiff_zero hT (w - u) hwu

/-- Exact distance `2` vs `1` in `circulantDigraph 3306 (circulantBaseSet 23 8 \ T)` at any
removed odd jump `k ∈ T ⊆ {1, 3, 5, 7, 9, 11}`. -/
theorem dist_circulant_3306_sdiff_of_mem {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306)
    {k : ℕ} (hkT : k ∈ T) :
    (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)).dist 0 (k : ZMod 3306) = 2 ∧
      (circulantDigraph 3306 (circulantBaseSet 23 8)).dist 0 (k : ZMod 3306) = 1 := by
  let S := circulantBaseSet 23 8 \ T
  obtain ⟨hk1, hk11⟩ := pool_mem_bounds hT hkT
  have hval_k : ((k : ZMod 3306)).val = k := ZMod.val_natCast_of_lt (by omega)
  have hk1_mem : k + 1 ∈ S := s_mem_circulantMin3306_succ hT hkT
  have hscS : (circulantDigraph 3306 S).IsStronglyConnected :=
    isStronglyConnected_circulantDigraph 3306 S
  have hdist_full : (circulantDigraph 3306 (circulantBaseSet 23 8)).dist 0 (k : ZMod 3306) = 1 := by
    have hscB := isStronglyConnected_circulantDigraph 3306 (circulantBaseSet 23 8)
    have hkB : k ∈ circulantBaseSet 23 8 := by
      rw [mem_circulantBaseSet_iff]; exact .inl ⟨hk1, by omega⟩
    have hadj : (circulantDigraph 3306 (circulantBaseSet 23 8)).Adj 0 (k : ZMod 3306) :=
      .inr ⟨k, hkB, by ring⟩
    have hne : (0 : ZMod 3306) ≠ (k : ZMod 3306) := fun h ↦ by
      have hv := congrArg ZMod.val h; rw [ZMod.val_zero, hval_k] at hv; omega
    exact le_antisymm (hscB.dist_le_of_adj hadj) (hscB.dist_pos_of_ne hne)
  have hle2 : (circulantDigraph 3306 S).dist 0 (k : ZMod 3306) ≤ 2 := by
    have h1 : (circulantDigraph 3306 S).Adj 0 ((k + 1 : ℕ) : ZMod 3306) :=
      .inr ⟨k + 1, hk1_mem, by ring⟩
    have h2 : (circulantDigraph 3306 S).Adj ((k + 1 : ℕ) : ZMod 3306) (k : ZMod 3306) :=
      .inl (by push_cast; ring)
    have htri := hscS.dist_triangle 0 ((k + 1 : ℕ) : ZMod 3306) (k : ZMod 3306)
    have d1 := hscS.dist_le_of_adj h1
    have d2 := hscS.dist_le_of_adj h2
    omega
  have hge2 : 2 ≤ (circulantDigraph 3306 S).dist 0 (k : ZMod 3306) := by
    by_contra hlt
    have hne : (0 : ZMod 3306) ≠ (k : ZMod 3306) := fun h ↦ by
      have hv := congrArg ZMod.val h; rw [ZMod.val_zero, hval_k] at hv; omega
    have hpos := hscS.dist_pos_of_ne hne
    have h1 : (circulantDigraph 3306 S).dist 0 (k : ZMod 3306) = 1 := by omega
    have hadj := (hscS.dist_eq_one_iff.mp h1).1
    rw [circulantDigraph_adj] at hadj
    rcases hadj with heq | ⟨j, hjS, heq⟩
    · have hv : ((k : ZMod 3306)).val = (-1 : ZMod 3306).val := by
        simpa using congrArg ZMod.val heq
      have hneg : (-1 : ZMod 3306).val = 3305 := by decide
      rw [hval_k, hneg] at hv; omega
    · have hjB := Finset.sdiff_subset hjS
      have hjn : j < 3306 := by rw [mem_circulantBaseSet_iff] at hjB; omega
      have hv : ((k : ZMod 3306)).val = ((j : ZMod 3306)).val := by
        simpa using congrArg ZMod.val heq
      rw [hval_k, ZMod.val_natCast_of_lt hjn] at hv
      exact (Finset.mem_sdiff.mp hjS).2 (hv ▸ hkT)
  exact ⟨le_antisymm hle2 hge2, hdist_full⟩

private lemma outTransmission_circulant_3306_sdiff {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306)
    (v : ZMod 3306) :
    outTransmission (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)) v =
      outTransmission (circulantDigraph 3306 (circulantBaseSet 23 8)) v + T.card := by
  let S := circulantBaseSet 23 8 \ T
  rw [outTransmission_eq_of_isVertexTransitive (isVertexTransitive_circulantDigraph 3306 S) v 0,
    outTransmission_eq_of_isVertexTransitive
      (isVertexTransitive_circulantDigraph 3306 (circulantBaseSet 23 8)) v 0,
    outTransmission_def, outTransmission_def]
  have hT_map : (T.image (fun k : ℕ ↦ (k : ZMod 3306))).card = T.card := by
    refine Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ h ↦ ?_
    obtain ⟨_, _⟩ := pool_mem_bounds hT hk₁
    obtain ⟨_, _⟩ := pool_mem_bounds hT hk₂
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  rw [← hT_map]
  let TZ : Finset (ZMod 3306) := T.image (fun k : ℕ ↦ (k : ZMod 3306))
  rw [← Finset.sum_sdiff (Finset.subset_univ TZ), ← Finset.sum_sdiff (Finset.subset_univ TZ)]
  have hsdiff_eq : (∑ x ∈ Finset.univ \ TZ, (circulantDigraph 3306 S).dist 0 x) =
      ∑ x ∈ Finset.univ \ TZ, (circulantDigraph 3306 (circulantBaseSet 23 8)).dist 0 x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_not_T : x.val ∉ T := fun hxT ↦ (Finset.mem_sdiff.mp hx).2
      (Finset.mem_image.mpr ⟨x.val, hxT, ZMod.natCast_zmod_val x⟩)
    exact dist_circulant_3306_sdiff_zero hT x hx_not_T
  have hTZ_diff : (∑ x ∈ TZ, (circulantDigraph 3306 S).dist 0 x) =
      (∑ x ∈ TZ, (circulantDigraph 3306 (circulantBaseSet 23 8)).dist 0 x) + TZ.card := by
    have hS2 : ∀ x ∈ TZ, (circulantDigraph 3306 S).dist 0 x = 2 := fun x hx ↦ by
      obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.mp hx
      exact (dist_circulant_3306_sdiff_of_mem hT hkT).1
    have hB1 : ∀ x ∈ TZ, (circulantDigraph 3306 (circulantBaseSet 23 8)).dist 0 x = 1 :=
      fun x hx ↦ by
        obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.mp hx
        exact (dist_circulant_3306_sdiff_of_mem hT hkT).2
    rw [Finset.sum_congr rfl hS2, Finset.sum_congr rfl hB1, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul]
    omega
  rw [hsdiff_eq, hTZ_diff]
  ring

/-- Vertex-deletion distance invariance in `deleteVert (circulantDigraph 3306 (circulantBaseSet
23 8 \ T)) 0` when `(w.1 - u.1).val ∉ T` for `T ⊆ {1, 3, 5, 7, 9, 11}`. -/
theorem dist_deleteVert_circulant_3306_sdiff {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306)
    (u w : {x : ZMod 3306 // x ≠ 0}) (hwu : (w.1 - u.1).val ∉ T) :
    (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)) 0).dist u w =
      (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).dist u w := by
  let S := circulantBaseSet 23 8 \ T
  have hS_sub : S ⊆ circulantBaseSet 23 8 := Finset.sdiff_subset
  have hS_bounds : ∀ k ∈ S, 1 ≤ k ∧ k ≤ 3304 := fun k hk ↦ by
    have hkB := hS_sub hk
    rw [mem_circulantBaseSet_iff] at hkB
    omega
  have hS_pos : ∀ k ∈ S, 1 ≤ k := fun k hk ↦ (hS_bounds k hk).1
  have hS_ne : S.Nonempty := ⟨23, circulantMin3306_subset_sdiff hT (by decide)⟩
  have hscS : (deleteVert (circulantDigraph 3306 S) 0).IsStronglyConnected :=
    isStronglyConnected_deleteVert_circulantDigraph (by omega) hS_ne hS_bounds 0
  have hle_full : (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).dist u w ≤
      (deleteVert (circulantDigraph 3306 S) 0).dist u w := by
    let φ : (deleteVert (circulantDigraph 3306 S) 0).Hom
        (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0) :=
      { toFun := id
        map_rel' := fun {_ _} h ↦ by
          rw [deleteVert_adj] at h ⊢
          exact circulantDigraph_mono 3306 hS_sub h }
    have he := Digraph.Hom.edist_le φ u w
    have htop := hscS.edist_ne_top u w
    rw [Digraph.dist_def, Digraph.dist_def]
    exact ENat.toNat_le_toNat he htop
  refine le_antisymm ?_ hle_full
  have hu1 : 1 ≤ u.1.val := Nat.pos_of_ne_zero fun hz ↦
    u.2 (ZMod.val_injective 3306 (hz.trans ZMod.val_zero.symm))
  have hw1 : 1 ≤ w.1.val := Nat.pos_of_ne_zero fun hz ↦
    w.2 (ZMod.val_injective 3306 (hz.trans ZMod.val_zero.symm))
  have hult := u.1.val_lt; have hwlt := w.1.val_lt
  have hdbase := dist_deleteVert_circulantBaseSet (m := 23) (ℓ := 8) (a := 137) (r := 17)
    (by omega) (by omega) (.inr (by omega)) (by omega) u w
  change (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).dist u w =
      dDelBase 23 8 3306 u.1.val w.1.val at hdbase
  rw [hdbase]
  rcases le_or_gt u.1.val w.1.val with huw | hwu_lt
  · rw [dDelBase_def, ite_eq_left_iff.mpr (fun h ↦ absurd huw h)]
    have hwu_val : (w.1 - u.1).val = w.1.val - u.1.val := by
      rw [show w.1 - u.1 = ((w.1.val - u.1.val : ℕ) : ZMod 3306) by
        rw [Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
        ZMod.val_natCast_of_lt (by omega)]
    rw [hwu_val] at hwu
    rcases Nat.eq_zero_or_pos (w.1.val - u.1.val) with h0 | hpos
    · have huw_eq : u = w := Subtype.ext (ZMod.val_injective 3306 (by omega))
      subst huw_eq; simp
    · have hfs_pos : 1 ≤ forwardSteps 23 8 (w.1.val - u.1.val) :=
        (forwardSteps_pos_iff (m := 23) (ℓ := 8) (by omega) (by omega)).mpr hpos
      rcases eq_or_lt_of_le hfs_pos with hfs1 | hfs2
      · have hxB : w.1.val - u.1.val ∈ circulantBaseSet 23 8 := by
          have hle1 := (forwardSteps_le_iff (m := 23) (ℓ := 8) (by omega) (by omega)
            (w.1.val - u.1.val) 1).mp (by omega)
          rw [mem_circulantBaseSet_iff]
          rcases hle1 with ⟨_, _⟩ | ⟨_, h1 | ⟨_, _⟩⟩ <;> omega
        have hxS : w.1.val - u.1.val ∈ S := Finset.mem_sdiff.mpr ⟨hxB, hwu⟩
        have hadj : (deleteVert (circulantDigraph 3306 S) 0).Adj u w := by
          rw [deleteVert_adj, circulantDigraph_adj]
          refine .inr ⟨w.1.val - u.1.val, hxS, ?_⟩
          rw [Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        exact (hscS.dist_le_of_adj hadj).trans (by omega)
      · obtain ⟨L, hLS, hsum, hlen, _⟩ :=
          exists_list_in_S_3306 hT (rfl : S = circulantBaseSet 23 8 \ T) (w.1.val - u.1.val) hfs2
        have hed := walk_of_list_deleteVert_3306 hS_pos u L hLS (by omega)
        have hdst_val : u.1 + (L.sum : ZMod 3306) = w.1 := by
          rw [hsum, Nat.cast_sub huw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        have hdst : (⟨u.1 + (L.sum : ZMod 3306), by
            intro h0; rw [hdst_val] at h0; exact w.2 h0⟩ : {x : ZMod 3306 // x ≠ 0}) = w :=
          Subtype.ext hdst_val
        rw [hdst, hlen] at hed
        rw [Digraph.dist_def]
        exact ENat.toNat_le_of_le_natCast hed
  · rw [dDelBase_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rcases le_total (u.1.val - w.1.val) (wrapCostBase 23 8 3306 u.1.val w.1.val) with hlin | hwrap
    · rw [min_eq_left hlin]
      exact walk_deleteVert_down_3306 S u w (by omega)
    · rw [min_eq_right hwrap]
      have hwu_val : (w.1 - u.1).val = 3306 + w.1.val - u.1.val := by
        rw [show w.1 - u.1 = ((3306 + w.1.val - u.1.val : ℕ) : ZMod 3306) by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
          ZMod.val_natCast_of_lt (by omega)]
      have hwc_pos : 1 ≤ wrapCostBase 23 8 3306 u.1.val w.1.val :=
        wrapCostBase_pos (by omega) (by omega) (by omega)
      have hfs_pos : 1 ≤ forwardSteps 23 8 (3306 + w.1.val - u.1.val) :=
        (forwardSteps_pos_iff (m := 23) (ℓ := 8) (by omega) (by omega)).mpr (by omega)
      have hfs_le_wc : forwardSteps 23 8 (3306 + w.1.val - u.1.val) ≤
          wrapCostBase 23 8 3306 u.1.val w.1.val := by
        rw [wrapCostBase_def]; omega
      rcases eq_or_lt_of_le hfs_pos with hfs1 | hfs2
      · have hle1 := (forwardSteps_le_iff (m := 23) (ℓ := 8) (by omega) (by omega)
          (3306 + w.1.val - u.1.val) 1).mp (by omega)
        have hxB : 3306 + w.1.val - u.1.val ∈ circulantBaseSet 23 8 := by
          rw [mem_circulantBaseSet_iff]
          rcases hle1 with ⟨_, _⟩ | ⟨_, h1 | ⟨_, _⟩⟩ <;> omega
        have hxS : 3306 + w.1.val - u.1.val ∈ S := Finset.mem_sdiff.mpr ⟨hxB, hwu_val ▸ hwu⟩
        have hadj : (deleteVert (circulantDigraph 3306 S) 0).Adj u w := by
          rw [deleteVert_adj, circulantDigraph_adj]
          refine .inr ⟨3306 + w.1.val - u.1.val, hxS, ?_⟩
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        exact (hscS.dist_le_of_adj hadj).trans (by omega)
      · obtain ⟨L, hLS, hsum, hlen, hcase⟩ :=
          exists_list_in_S_3306 hT (rfl : S = circulantBaseSet 23 8 \ T)
            (3306 + w.1.val - u.1.val) hfs2
        have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ hS_pos x (hLS x hx)
        let N := 3306 - u.1.val
        have hN_pos : 0 < N := by dsimp only [N]; omega
        have hN_lt : N < L.sum := by rw [hsum]; dsimp only [N]; omega
        rcases hcase with hdist | hall_top
        · obtain ⟨L', hperm, havoid⟩ := exists_perm_avoid_target hL_pos hdist hN_pos hN_lt
          have hed := walk_of_list_deleteVert_wrap_3306 u w L'
            (fun s hs ↦ hLS s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hsum) havoid
          rw [hperm.length_eq, hlen] at hed
          rw [Digraph.dist_def]
          exact (ENat.toNat_le_of_le_natCast hed).trans hfs_le_wc
        · by_cases hhit : ∃ i ≤ L.length, (L.take i).sum = N
          · obtain ⟨i, hi_le, hi_eq⟩ := hhit
            have hi_lt : i < L.length := by
              rcases eq_or_lt_of_le hi_le with rfl | hlt
              · rw [List.take_length] at hi_eq; omega
              · exact hlt
            have hi_pos : 1 ≤ i := by
              rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hpi
              · simp at hi_eq; omega
              · exact hpi
            have hconst_sum : ∀ (M : List ℕ) (c : ℕ), (∀ s ∈ M, s = c) → M.sum = M.length * c :=
              fun M c hc ↦ by
                induction M with
                | nil => simp
                | cons s R ih =>
                  simp [hc s (by simp), ih fun t ht ↦ hc t (by simp [ht]), Nat.succ_mul]
                  ring
            have hconst_take : ∀ (M : List ℕ) (c : ℕ), (∀ s ∈ M, s = c) →
                ∀ j ≤ M.length, (M.take j).sum = j * c := fun M c hc j hj ↦ by
              induction M generalizing j with
              | nil => simp only [List.length_nil, Nat.le_zero] at hj; subst hj; simp
              | cons s R ih =>
                cases j with
                | zero => simp
                | succ j =>
                  have hR : ∀ t ∈ R, t = c := fun t ht ↦ hc t (by simp [ht])
                  have ih' := ih hR j (Nat.le_of_succ_le_succ hj)
                  simp only [List.take_succ_cons, List.sum_cons, hc s (by simp)]
                  rw [ih']; ring
            by_cases hall_m : ∀ s ∈ L, s = 23
            · have hsum_m : L.sum = L.length * 23 := hconst_sum L 23 hall_m
              have hN_eq : N = i * 23 := by rw [← hi_eq, hconst_take L 23 hall_m i hi_le]
              have hdvdA : 23 ∣ N := ⟨i, by rw [hN_eq]; ring⟩
              have hdvdB : 23 ∣ w.1.val := by
                have heq : N + w.1.val = L.length * 23 := by
                  rw [← hsum_m, hsum]; dsimp only [N]; omega
                exact (Nat.dvd_add_right hdvdA).mp ⟨L.length, by rw [heq]; ring⟩
              have hwc_eq : wrapCostBase 23 8 3306 u.1.val w.1.val =
                  forwardSteps 23 8 (3306 + w.1.val - u.1.val) + 1 := by
                have hP1 : 23 ∣ (3306 - u.1.val) ∧ 23 ∣ w.1.val := ⟨hdvdA, hdvdB⟩
                have hnotP2 : ¬ (3 ≤ 8 ∧ 22 ∣ (3306 - u.1.val) ∧ 22 ∣ w.1.val ∧
                    (3306 - u.1.val) / 22 + w.1.val / 22 ≤ 7) := by
                  rintro ⟨_, ⟨c, hc⟩, ⟨d, hd⟩, hle_cd⟩
                  have hc1 : 1 ≤ c := by rcases c with _ | c <;> simp at hc <;> omega
                  have hd1 : 1 ≤ d := by rcases d with _ | d <;> omega
                  omega
                simp only [wrapCostBase_def, hP1, and_self, ↓reduceIte, hnotP2]
              rw [hwc_eq, ← hlen]
              obtain ⟨x₁, hx₁M, x₂, hx₂M, _, _, hxlt⟩ := half_decomposition_23_min3306
              have hx₁S : x₁ ∈ S := circulantMin3306_subset_sdiff hT hx₁M
              have hx₂S : x₂ ∈ S := circulantMin3306_subset_sdiff hT hx₂M
              cases L with
              | nil => simp at hi_lt
              | cons c R =>
                have hc : c = 23 := hall_m c (by simp)
                let L' := x₁ :: x₂ :: R
                have hL'S : ∀ s ∈ L', s ∈ S := fun s hs ↦ by
                  simp only [L', List.mem_cons] at hs
                  rcases hs with rfl | rfl | hsR
                  · exact hx₁S
                  · exact hx₂S
                  · exact hLS s (by simp [hsR])
                have hL'pos : ∀ s ∈ L', 1 ≤ s := fun s hs ↦ hS_pos s (hL'S s hs)
                have hL'sum : L'.sum = 3306 + w.1.val - u.1.val := by
                  simp only [L', List.sum_cons] at hsum ⊢; omega
                have hL'len : L'.length = (c :: R).length + 1 := by simp [L']
                have hN_lt' : N < L'.sum := by rw [hL'sum]; dsimp only [N]; omega
                obtain ⟨L'', hperm, havoid⟩ :=
                  exists_perm_avoid_target hL'pos
                    ⟨x₁, by simp [L'], x₂, by simp [L'], hxlt⟩ hN_pos hN_lt'
                have hed := walk_of_list_deleteVert_wrap_3306 u w L''
                  (fun s hs ↦ hL'S s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hL'sum) havoid
                rw [hperm.length_eq, hL'len] at hed
                rw [Digraph.dist_def]
                exact ENat.toNat_le_of_le_natCast hed
            · push Not at hall_m
              obtain ⟨s₀, hs₀L, hs₀_ne⟩ := hall_m
              have hs₀_eq : s₀ = 22 := (hall_top s₀ hs₀L).resolve_left hs₀_ne
              have hs₀_mem : 22 ∈ L := hs₀_eq ▸ hs₀L
              by_cases hall_m1 : ∀ s ∈ L, s = 22
              · have hsum_m1 : L.sum = L.length * 22 := hconst_sum L 22 hall_m1
                have hN_eq : N = i * 22 := by
                  rw [← hi_eq, hconst_take L 22 hall_m1 i hi_le]
                have hdvdA : 22 ∣ N := ⟨i, by rw [hN_eq]; ring⟩
                have hdvdB : 22 ∣ w.1.val := by
                  have heq : N + w.1.val = L.length * 22 := by
                    rw [← hsum_m1, hsum]; dsimp only [N]; omega
                  exact (Nat.dvd_add_right hdvdA).mp ⟨L.length, by rw [heq]; ring⟩
                have hdiv_sum : N / 22 + w.1.val / 22 = L.length := by
                  have heq : N + w.1.val = L.length * 22 := by
                    rw [← hsum_m1, hsum]; dsimp only [N]; omega
                  obtain ⟨b, hb⟩ := hdvdB
                  rw [hN_eq, Nat.mul_div_cancel _ (by omega), hb, mul_comm 22 b,
                    Nat.mul_div_cancel _ (by omega)]
                  omega
                by_cases hgap_case : L.length ≤ 7
                · have hP2 : 3 ≤ 8 ∧ 22 ∣ N ∧ 22 ∣ w.1.val ∧
                      N / 22 + w.1.val / 22 ≤ 7 := ⟨by omega, hdvdA, hdvdB, by omega⟩
                  have hwc_eq : wrapCostBase 23 8 3306 u.1.val w.1.val =
                      forwardSteps 23 8 (3306 + w.1.val - u.1.val) + 1 := by
                    have hnotP1 : ¬ (23 ∣ N ∧ 23 ∣ w.1.val) := by
                      rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
                      omega
                    have hnotP1' : ¬ (23 ∣ (3306 - u.1.val) ∧ 23 ∣ w.1.val) := hnotP1
                    have hP2' : 3 ≤ 8 ∧ 22 ∣ (3306 - u.1.val) ∧ 22 ∣ w.1.val ∧
                        (3306 - u.1.val) / 22 + w.1.val / 22 ≤ 7 := hP2
                    change forwardSteps 23 8 (3306 + w.1.val - u.1.val) +
                        (if 23 ∣ (3306 - u.1.val) ∧ 23 ∣ w.1.val then 1 else 0) +
                        (if 3 ≤ 8 ∧ 22 ∣ (3306 - u.1.val) ∧ 22 ∣ w.1.val ∧
                          (3306 - u.1.val) / 22 + w.1.val / 22 ≤ 8 - 1 then 1 else 0) =
                      forwardSteps 23 8 (3306 + w.1.val - u.1.val) + 1
                    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotP1'),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hP2' h), add_zero]
                  rw [hwc_eq, ← hlen]
                  obtain ⟨y₁, hy₁M, y₂, hy₂M, _, _, hylt⟩ := half_decomposition_22_min3306
                  have hy₁S : y₁ ∈ S := circulantMin3306_subset_sdiff hT hy₁M
                  have hy₂S : y₂ ∈ S := circulantMin3306_subset_sdiff hT hy₂M
                  cases L with
                  | nil => simp at hi_lt
                  | cons c R =>
                    have hc : c = 22 := hall_m1 c (by simp)
                    let L' := y₁ :: y₂ :: R
                    have hL'S : ∀ s ∈ L', s ∈ S := fun s hs ↦ by
                      simp only [L', List.mem_cons] at hs
                      rcases hs with rfl | rfl | hsR
                      · exact hy₁S
                      · exact hy₂S
                      · exact hLS s (by simp [hsR])
                    have hL'pos : ∀ s ∈ L', 1 ≤ s := fun s hs ↦ hS_pos s (hL'S s hs)
                    have hL'sum : L'.sum = 3306 + w.1.val - u.1.val := by
                      simp only [L', List.sum_cons] at hsum ⊢; omega
                    have hL'len : L'.length = (c :: R).length + 1 := by simp [L']
                    have hN_lt' : N < L'.sum := by rw [hL'sum]; dsimp only [N]; omega
                    obtain ⟨L'', hperm, havoid⟩ :=
                      exists_perm_avoid_target hL'pos
                        ⟨y₁, by simp [L'], y₂, by simp [L'], hylt⟩ hN_pos hN_lt'
                    have hed := walk_of_list_deleteVert_wrap_3306 u w L''
                      (fun s hs ↦ hL'S s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hL'sum) havoid
                    rw [hperm.length_eq, hL'len] at hed
                    rw [Digraph.dist_def]
                    exact ENat.toNat_le_of_le_natCast hed
                · have h8_le : 8 ≤ L.length := by omega
                  let R := List.replicate (L.length - 8) 22
                  let L' := 15 :: List.replicate 7 23 ++ R
                  have h15_S : 15 ∈ S := circulantMin3306_subset_sdiff hT (by decide)
                  have h23_S : 23 ∈ S := circulantMin3306_subset_sdiff hT (by decide)
                  have h22_S : 22 ∈ S := circulantMin3306_subset_sdiff hT (by decide)
                  have hL'S : ∀ s ∈ L', s ∈ S := fun s hs ↦ by
                    simp only [L', R, List.mem_cons, List.mem_append, List.mem_replicate] at hs
                    rcases hs with h1 | h2
                    · rcases h1 with rfl | ⟨_, rfl⟩
                      · exact h15_S
                      · exact h23_S
                    · rcases h2 with ⟨_, rfl⟩
                      exact h22_S
                  have hL'sum : L'.sum = 3306 + w.1.val - u.1.val := by
                    have hrepl_sum : ∀ k c : ℕ, (List.replicate k c).sum = k * c := fun k c ↦ by
                      simp [List.sum_replicate, smul_eq_mul]
                    simp only [L', R, List.sum_cons, List.sum_append, hrepl_sum]
                    omega
                  have hL'len : L'.length = L.length := by simp [L', R]; omega
                  have hL'dist : ∃ x ∈ L', ∃ y ∈ L', x < y := by
                    refine ⟨15, by simp [L'], 23, ?_, by omega⟩
                    simp only [L', List.mem_cons, List.mem_append, List.mem_replicate]
                    exact .inl (.inr ⟨by omega, trivial⟩)
                  have hN_lt' : N < L'.sum := by rw [hL'sum]; dsimp only [N]; omega
                  obtain ⟨L'', hperm, havoid⟩ :=
                    exists_perm_avoid_target (fun s hs ↦ hS_pos s (hL'S s hs)) hL'dist hN_pos hN_lt'
                  have hed := walk_of_list_deleteVert_wrap_3306 u w L''
                    (fun s hs ↦ hL'S s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hL'sum) havoid
                  rw [hperm.length_eq, hL'len, hlen] at hed
                  rw [Digraph.dist_def]
                  exact (ENat.toNat_le_of_le_natCast hed).trans hfs_le_wc
              · push Not at hall_m1
                obtain ⟨s₁, hs₁L, hs₁_ne⟩ := hall_m1
                have hs₁_eq : s₁ = 23 := (hall_top s₁ hs₁L).resolve_right hs₁_ne
                have hs₁_mem : 23 ∈ L := hs₁_eq ▸ hs₁L
                obtain ⟨L'', hperm, havoid⟩ :=
                  exists_perm_avoid_target hL_pos
                    ⟨22, hs₀_mem, 23, hs₁_mem, by omega⟩ hN_pos hN_lt
                have hed := walk_of_list_deleteVert_wrap_3306 u w L''
                  (fun s hs ↦ hLS s (hperm.mem_iff.mp hs)) (hperm.sum_eq.trans hsum) havoid
                rw [hperm.length_eq, hlen] at hed
                rw [Digraph.dist_def]
                exact (ENat.toNat_le_of_le_natCast hed).trans hfs_le_wc
          · push Not at hhit
            have hed := walk_of_list_deleteVert_wrap_3306 u w L hLS hsum hhit
            rw [hlen] at hed
            rw [Digraph.dist_def]
            exact (ENat.toNat_le_of_le_natCast hed).trans hfs_le_wc

/-- Exact vertex-deletion distance `2` vs `1` at removed odd jumps `k ∈ T ⊆ {1, 3, 5, 7, 9, 11}`. -/
theorem dist_deleteVert_circulant_3306_sdiff_of_mem {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306)
    (u w : {x : ZMod 3306 // x ≠ 0}) {k : ℕ} (hkT : k ∈ T)
    (hsub : w.1 - u.1 = (k : ZMod 3306)) :
    (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)) 0).dist u w = 2 ∧
      (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).dist u w = 1 := by
  let S := circulantBaseSet 23 8 \ T
  obtain ⟨hk1, hk11⟩ := pool_mem_bounds hT hkT
  have hS_sub : S ⊆ circulantBaseSet 23 8 := Finset.sdiff_subset
  have hS_bounds : ∀ j ∈ S, 1 ≤ j ∧ j ≤ 3304 := fun j hj ↦ by
    have hjB := hS_sub hj
    rw [mem_circulantBaseSet_iff] at hjB
    omega
  have hS_ne : S.Nonempty := ⟨23, circulantMin3306_subset_sdiff hT (by decide)⟩
  have hscS : (deleteVert (circulantDigraph 3306 S) 0).IsStronglyConnected :=
    isStronglyConnected_deleteVert_circulantDigraph (by omega) hS_ne hS_bounds 0
  have hB_bounds : ∀ j ∈ circulantBaseSet 23 8, 1 ≤ j ∧ j ≤ 3304 := fun j hj ↦ by
    rw [mem_circulantBaseSet_iff] at hj; omega
  have hscB :
      (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).IsStronglyConnected :=
    isStronglyConnected_deleteVert_circulantDigraph (by omega)
      ⟨23, mem_circulantBaseSet_iff.mpr (.inr (.inr rfl))⟩ hB_bounds 0
  have hdist_full :
      (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).dist u w = 1 := by
    have hkB : k ∈ circulantBaseSet 23 8 := by
      rw [mem_circulantBaseSet_iff]; exact .inl ⟨hk1, by omega⟩
    have hadj : (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).Adj u w := by
      rw [deleteVert_adj, circulantDigraph_adj]
      exact .inr ⟨k, hkB, by linear_combination hsub⟩
    have hne : u ≠ w := fun heq ↦ by
      subst heq
      rw [sub_self] at hsub
      have hv := congrArg ZMod.val hsub.symm
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    exact le_antisymm (hscB.dist_le_of_adj hadj) (hscB.dist_pos_of_ne hne)
  have hge2 : 2 ≤ (deleteVert (circulantDigraph 3306 S) 0).dist u w := by
    have hd_full : (circulantDigraph 3306 S).dist u.1 w.1 = 2 := by
      have hsh := (circulantShiftIso 3306 S (-u.1)).dist_eq u.1 w.1
      simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hsh
      rw [← hsh, hsub]
      exact (dist_circulant_3306_sdiff_of_mem hT hkT).1
    have hmono := dist_le_dist_deleteVert hscS u w
    omega
  have hk1_mem : k + 1 ∈ S := s_mem_circulantMin3306_succ hT hkT
  have hle2 : (deleteVert (circulantDigraph 3306 S) 0).dist u w ≤ 2 := by
    by_cases hw_top : w.1 + 1 ≠ 0
    · let mid : {x : ZMod 3306 // x ≠ 0} := ⟨w.1 + 1, hw_top⟩
      have h1 : (deleteVert (circulantDigraph 3306 S) 0).Adj u mid := by
        rw [deleteVert_adj, circulantDigraph_adj]
        refine .inr ⟨k + 1, hk1_mem, ?_⟩
        simp only [mid, Nat.cast_add, Nat.cast_one]
        linear_combination hsub
      have h2 : (deleteVert (circulantDigraph 3306 S) 0).Adj mid w := by
        rw [deleteVert_adj, circulantDigraph_adj]; left
        simp only [mid]; ring
      have htri := hscS.dist_triangle u mid w
      have d1 := hscS.dist_le_of_adj h1
      have d2 := hscS.dist_le_of_adj h2
      omega
    · push Not at hw_top
      have hu_bot : u.1 - 1 ≠ 0 := by
        intro hu0
        have hw_eq : w.1 = -1 := by linear_combination hw_top
        have hu_eq : u.1 = 1 := by linear_combination hu0
        have hdiff : ((k + 2 : ℕ) : ZMod 3306) = 0 := by
          push_cast
          linear_combination -hsub + hw_eq - hu_eq
        have hdvd : 3306 ∣ k + 2 := (ZMod.natCast_eq_zero_iff (k + 2) 3306).mp hdiff
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      let mid : {x : ZMod 3306 // x ≠ 0} := ⟨u.1 - 1, hu_bot⟩
      have h1 : (deleteVert (circulantDigraph 3306 S) 0).Adj u mid := by
        rw [deleteVert_adj, circulantDigraph_adj]; exact .inl rfl
      have h2 : (deleteVert (circulantDigraph 3306 S) 0).Adj mid w := by
        rw [deleteVert_adj, circulantDigraph_adj]
        refine .inr ⟨k + 1, hk1_mem, ?_⟩
        simp only [mid, Nat.cast_add, Nat.cast_one]
        linear_combination hsub
      have htri := hscS.dist_triangle u mid w
      have d1 := hscS.dist_le_of_adj h1
      have d2 := hscS.dist_le_of_adj h2
      omega
  exact ⟨le_antisymm hle2 hge2, hdist_full⟩

private lemma sum_Icc_diag_eq (f : ℕ → ℤ) :
    ∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n - i), f (i + j)) =
      ∑ s ∈ Finset.Icc 2 n, ((s - 1 : ℕ) : ℤ) * f s := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hIcc1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        rw [Finset.insert_Icc_right_eq_Icc_add_one (by omega)]
      have hIcc2 : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        rw [Finset.insert_Icc_right_eq_Icc_add_one (by omega)]
      rw [hIcc1, Finset.sum_insert (by simp), Nat.sub_self, Finset.Icc_eq_empty (by omega),
        Finset.sum_empty, zero_add]
      have hstep : ∀ i ∈ Finset.Icc 1 n,
          (∑ j ∈ Finset.Icc 1 (n + 1 - i), f (i + j)) =
            (∑ j ∈ Finset.Icc 1 (n - i), f (i + j)) + f (n + 1) := fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [show n + 1 - i = (n - i) + 1 by omega,
          ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
          Finset.sum_insert (by simp), add_comm (f (i + (n - i + 1))),
          show i + (n - i + 1) = n + 1 by omega]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, Finset.sum_const,
        Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
        hIcc2, Finset.sum_insert (by simp), add_comm (((n + 1 - 1 : ℕ) : ℤ) * f (n + 1)),
        show n + 1 - 1 = n by omega]

private lemma diag_diff_3312_3306 :
    (∑ i ∈ Finset.Icc 1 137, ∑ j ∈ Finset.Icc 1 (137 - i),
      (((3312 - j - i + 22) / 23 - (j + i) : ℕ) : ℤ)) -
    (∑ i ∈ Finset.Icc 1 137, ∑ j ∈ Finset.Icc 1 (137 - i),
      (((3306 - j - i + 22) / 23 - (j + i) : ℕ) : ℤ)) = 2736 := by
  have hle_diff : ∀ s : ℕ, 2 ≤ s → s ≤ 137 →
      (((3312 - s + 22) / 23 : ℕ) : ℤ) - (((3306 - s + 22) / 23 : ℕ) : ℤ) =
        if 17 ≤ s % 23 then 1 else 0 := fun s hs2 hs137 ↦ by
    have hmod_add := Nat.div_add_mod s 23
    have hmod_lt := Nat.mod_lt s (by omega : 0 < 23)
    have hdiv_le : s / 23 ≤ 5 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    have h1 : 3312 - s + 22 = (22 - s % 23) + (144 - s / 23) * 23 := by
      zify [show s ≤ 3312 by omega, show s / 23 ≤ 144 by omega, show s % 23 ≤ 22 by omega]
      omega
    have hd1 : ((22 - s % 23) + (144 - s / 23) * 23) / 23 = 144 - s / 23 := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    by_cases h17 : 17 ≤ s % 23
    · have h2 : 3306 - s + 22 = (39 - s % 23) + (143 - s / 23) * 23 := by
        zify [show s ≤ 3306 by omega, show s / 23 ≤ 143 by omega, show s % 23 ≤ 39 by omega]
        omega
      have hd2 : ((39 - s % 23) + (143 - s / 23) * 23) / 23 = 143 - s / 23 := by
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [h1, hd1, h2, hd2, ite_eq_left_iff.mpr (fun h ↦ absurd h17 h)]
      zify [show s / 23 ≤ 144 by omega, show s / 23 ≤ 143 by omega]
      omega
    · have h2 : 3306 - s + 22 = (16 - s % 23) + (144 - s / 23) * 23 := by
        zify [show s ≤ 3306 by omega, show s / 23 ≤ 144 by omega, show s % 23 ≤ 16 by omega]
        omega
      have hd2 : ((16 - s % 23) + (144 - s / 23) * 23) / 23 = 144 - s / 23 := by
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [h1, hd1, h2, hd2, ite_eq_right_iff.mpr (fun h ↦ absurd h h17), sub_self]
  have hterm_diff : ∀ i ∈ Finset.Icc 1 137, ∀ j ∈ Finset.Icc 1 (137 - i),
      (((3312 - j - i + 22) / 23 - (j + i) : ℕ) : ℤ) -
      (((3306 - j - i + 22) / 23 - (j + i) : ℕ) : ℤ) =
      if 17 ≤ (i + j) % 23 then 1 else 0 := fun i hi j hj ↦ by
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have hmul_le : (j + i) * 23 ≤ 137 * 23 := Nat.mul_le_mul_right 23 (by omega)
    have hleA : j + i ≤ (3312 - j - i + 22) / 23 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hleB : j + i ≤ (3306 - j - i + 22) / 23 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [Nat.cast_sub hleA, Nat.cast_sub hleB,
      show 3312 - j - i + 22 = 3312 - (i + j) + 22 by omega,
      show 3306 - j - i + 22 = 3306 - (i + j) + 22 by omega]
    have hld := hle_diff (i + j) (by omega) (by omega)
    linarith
  rw [← Finset.sum_sub_distrib]
  have hinner : (∑ i ∈ Finset.Icc 1 137,
      ((∑ j ∈ Finset.Icc 1 (137 - i),
        (((3312 - j - i + 22) / 23 - (j + i) : ℕ) : ℤ)) -
       ∑ j ∈ Finset.Icc 1 (137 - i),
        (((3306 - j - i + 22) / 23 - (j + i) : ℕ) : ℤ))) =
      ∑ i ∈ Finset.Icc 1 137, ∑ j ∈ Finset.Icc 1 (137 - i),
        (if 17 ≤ (i + j) % 23 then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ hterm_diff i hi j hj
  rw [hinner, sum_Icc_diag_eq (fun s ↦ if 17 ≤ s % 23 then (1 : ℤ) else 0) 137]
  have hmul :
      (∑ s ∈ Finset.Icc 2 137, ((s - 1 : ℕ) : ℤ) * (if 17 ≤ s % 23 then 1 else 0)) =
      ∑ s ∈ Finset.Icc 2 137, (if 17 ≤ s % 23 then ((s - 1 : ℕ) : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
  rw [hmul, ← Finset.sum_filter]
  have hT_eq : (Finset.Icc 2 137).filter (fun s ↦ 17 ≤ s % 23) =
      (Finset.range 6 ×ˢ Finset.Icc 17 22).image (fun qr ↦ 23 * qr.1 + qr.2) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hs2, hs137⟩, h17⟩
      refine ⟨(s / 23, s % 23), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_Icc.mpr ⟨h17, ?_⟩⟩, Nat.div_add_mod s 23⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      · exact Nat.le_of_lt_succ (Nat.mod_lt s (by omega))
    · rintro ⟨⟨q, r⟩, hqr, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hqr
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [mul_comm 23 q, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact hqr.2.1
  rw [hT_eq, Finset.sum_image]
  · rw [Finset.sum_product]
    have hblk : ∀ q ∈ Finset.range 6,
        (∑ r ∈ Finset.Icc 17 22, ((23 * q + r - 1 : ℕ) : ℤ)) =
          6 * 23 * (q : ℤ) + 111 := fun q _ ↦ by
      have hI : Finset.Icc 17 22 = {17, 18, 19, 20, 21, 22} := by decide
      rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      push_cast [show ∀ r : ℕ, 17 ≤ r → 1 ≤ 23 * q + r by intro r hr; omega]
      ring
    rw [Finset.sum_congr rfl hblk, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  · rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
    dsimp only at heq
    have : q₁ = q₂ := by omega
    subst this
    have : r₁ = r₂ := by omega
    subst this; rfl

private lemma totalDist_sub_deleteVert_3306_base (v : ZMod 3306) :
    (totalDist (circulantDigraph 3306 (circulantBaseSet 23 8)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) v) : ℤ) = -10 := by
  have h := totalDist_sub_deleteVert_circulantBaseSet (m := 23) (ℓ := 8) (a := 137) (r := 17)
    (by omega) (by omega) (.inr (by omega)) (by omega) (by omega) (by omega) v
  have htop := two_mul_totalDist_sub_deleteVert_appB_top (m := 23) (by omega)
    (0 : ZMod ((6 * 23 - 1) * (23 + 1) + 1 + 23))
  have htop_icc := totalDist_sub_deleteVert_circulant_Icc (m := 23) (a := 137) (r := 23)
    (by omega) (by omega) le_rfl (0 : ZMod (137 * (23 + 1) + 1 + 23))
  have hcur_icc := totalDist_sub_deleteVert_circulant_Icc (m := 23) (a := 137) (r := 17)
    (by omega) (by omega) (by omega) v
  have hrhs : -(7 * ((23 : ℕ) : ℤ) ^ 2 - 65 * ((23 : ℕ) : ℤ) + 14) = -2222 := by norm_num
  rw [hrhs] at htop
  have htop_val : (totalDist (circulantDigraph (137 * (23 + 1) + 1 + 23)
      (Finset.Icc 1 23)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph (137 * (23 + 1) + 1 + 23)
        (Finset.Icc 1 23)) 0) : ℤ) = -1111 := by
    change (totalDist (circulantDigraph ((6 * 23 - 1) * (23 + 1) + 1 + 23)
        (Finset.Icc 1 23)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph ((6 * 23 - 1) * (23 + 1) + 1 + 23)
        (Finset.Icc 1 23)) 0) : ℤ) = -1111
    omega
  rw [htop_val] at htop_icc
  have hc1 : Nat.choose (137 + 1) 2 = 9453 := by rw [Nat.choose_two_right]
  have hc2 : Nat.choose 137 2 = 9316 := by rw [Nat.choose_two_right]
  have hc3 : Nat.choose (8 - 1) 2 = 21 := by rw [Nat.choose_two_right]
  have hnormA :
      (∑ i ∈ Finset.Icc 1 137, ∑ j ∈ Finset.Icc 1 (137 - i),
        ((137 * (23 + 1) + 1 + 23 - j - i + 23 - 1) / 23 - (j + i))) =
      ∑ i ∈ Finset.Icc 1 137, ∑ j ∈ Finset.Icc 1 (137 - i),
        ((3312 - j - i + 22) / 23 - (j + i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 137 * (23 + 1) + 1 + 23 - j - i + 23 - 1 = 3312 - j - i + 22 by omega]
  have hnormB :
      (∑ i ∈ Finset.Icc 1 137, ∑ j ∈ Finset.Icc 1 (137 - i),
        ((137 * (23 + 1) + 1 + 17 - j - i + 23 - 1) / 23 - (j + i))) =
      ∑ i ∈ Finset.Icc 1 137, ∑ j ∈ Finset.Icc 1 (137 - i),
        ((3306 - j - i + 22) / 23 - (j + i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 137 * (23 + 1) + 1 + 17 - j - i + 23 - 1 = 3306 - j - i + 22 by omega]
  rw [hnormA, hc1, hc2] at htop_icc
  rw [hnormB, hc1, hc2] at hcur_icc
  rw [hc3] at h
  have hdiff := diag_diff_3312_3306
  change (totalDist (circulantDigraph 3306 (circulantBaseSet 23 8)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) v) : ℤ) =
    (totalDist (circulantDigraph 3306 (Finset.Icc 1 23)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph 3306 (Finset.Icc 1 23)) v) : ℤ) + 21 at h
  change (totalDist (circulantDigraph 3306 (Finset.Icc 1 23)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph 3306 (Finset.Icc 1 23)) v) : ℤ) =
    2 * (((23 + 1) * 9453 + 17 * (137 + 1) : ℕ) : ℤ) -
      (((∑ i ∈ Finset.Icc 1 137, ∑ j ∈ Finset.Icc 1 (137 - i),
        ((3306 - j - i + 22) / 23 - (j + i))) + 9316 : ℕ) : ℤ) at hcur_icc
  push_cast at htop_icc hcur_icc
  linarith

/-- Exact `W(D) - W(D \ v)` formula for `circulantDigraph 3306 (circulantBaseSet 23 8 \ T)`
when `T ⊆ {1, 3, 5, 7, 9, 11}`. -/
theorem totalDist_sub_deleteVert_3306_sdiff {T : Finset ℕ} (hT : T ⊆ circulantCapPool3306)
    (v : ZMod 3306) :
    (totalDist (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)) v) : ℤ) =
      2 * (T.card : ℤ) - 10 := by
  let S := circulantBaseSet 23 8 \ T
  have hvtS := isVertexTransitive_circulantDigraph 3306 S
  have hvtB := isVertexTransitive_circulantDigraph 3306 (circulantBaseSet 23 8)
  change (totalDist (circulantDigraph 3306 S) : ℤ) -
      (totalDist (deleteVert (circulantDigraph 3306 S) v) : ℤ) = _
  rw [totalDist_deleteVert_eq_of_isVertexTransitive hvtS v 0,
    totalDist_sub_totalDist_deleteVert_of_isVertexTransitive hvtS 0,
    outTransmission_circulant_3306_sdiff hT 0]
  have hdet_eq : ∀ u w : {x : ZMod 3306 // x ≠ 0},
      (((deleteVert (circulantDigraph 3306 S) 0).dist u w : ℤ) -
        ((circulantDigraph 3306 S).dist u.1 w.1 : ℤ)) =
      (((deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).dist u w : ℤ) -
        ((circulantDigraph 3306 (circulantBaseSet 23 8)).dist u.1 w.1 : ℤ)) := by
    intro u w
    by_cases hmem : (w.1 - u.1).val ∈ T
    · obtain ⟨hdelS, hdelB⟩ := dist_deleteVert_circulant_3306_sdiff_of_mem hT
        u w hmem (ZMod.natCast_zmod_val (w.1 - u.1)).symm
      have hdS : (circulantDigraph 3306 S).dist u.1 w.1 = 2 := by
        have hsh := (circulantShiftIso 3306 S (-u.1)).dist_eq u.1 w.1
        simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hsh
        rw [← hsh, ← ZMod.natCast_zmod_val (w.1 - u.1)]
        exact (dist_circulant_3306_sdiff_of_mem hT hmem).1
      have hdB : (circulantDigraph 3306 (circulantBaseSet 23 8)).dist u.1 w.1 = 1 := by
        have hsh := (circulantShiftIso 3306 (circulantBaseSet 23 8) (-u.1)).dist_eq u.1 w.1
        simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hsh
        rw [← hsh, ← ZMod.natCast_zmod_val (w.1 - u.1)]
        exact (dist_circulant_3306_sdiff_of_mem hT hmem).2
      rw [hdelS, hdelB, hdS, hdB]
      norm_num
    · rw [dist_deleteVert_circulant_3306_sdiff hT u w hmem,
        dist_circulant_3306_sdiff hT u.1 w.1 hmem]
  have hsum_eq : (∑ u : {x : ZMod 3306 // x ≠ 0}, ∑ w : {x : ZMod 3306 // x ≠ 0},
        (((deleteVert (circulantDigraph 3306 S) 0).dist u w : ℤ) -
          ((circulantDigraph 3306 S).dist u.1 w.1 : ℤ))) =
      ∑ u : {x : ZMod 3306 // x ≠ 0}, ∑ w : {x : ZMod 3306 // x ≠ 0},
        (((deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).dist u w : ℤ) -
          ((circulantDigraph 3306 (circulantBaseSet 23 8)).dist u.1 w.1 : ℤ)) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ hdet_eq u w
  rw [hsum_eq]
  have hbase := totalDist_sub_deleteVert_3306_base v
  rw [totalDist_deleteVert_eq_of_isVertexTransitive hvtB v 0,
    totalDist_sub_totalDist_deleteVert_of_isVertexTransitive hvtB 0] at hbase
  push_cast
  linarith

private lemma isSoltesDigraph_3306_sdiff_card5 {T : Finset ℕ}
    (hT : T ⊆ circulantCapPool3306) (hcard : T.card = 5) :
    IsSoltesDigraph (circulantDigraph 3306 (circulantBaseSet 23 8 \ T)) := by
  let S := circulantBaseSet 23 8 \ T
  have hS_bounds : ∀ k ∈ S, 1 ≤ k ∧ k ≤ 3304 := fun k hk ↦ by
    have hkB := Finset.sdiff_subset hk; rw [mem_circulantBaseSet_iff] at hkB; omega
  have hS_bounds_del : ∀ k ∈ S, 1 ≤ k ∧ k ≤ 3305 := fun k hk ↦
    ⟨(hS_bounds k hk).1, by have := (hS_bounds k hk).2; omega⟩
  have hS_ne : S.Nonempty := ⟨23, circulantMin3306_subset_sdiff hT (by decide)⟩
  refine isSoltesDigraph_of_isVertexTransitive (isVertexTransitive_circulantDigraph 3306 S) 0
    (isLoopless_circulantDigraph (by omega) hS_bounds_del)
    (isStronglyConnected_circulantDigraph 3306 S)
    (isStronglyConnected_deleteVert_circulantDigraph (by omega) hS_ne hS_bounds 0) ?_
  have h := totalDist_sub_deleteVert_3306_sdiff hT 0
  rw [hcard] at h
  omega

/-- The order-`3306` circulant digraph `circulantDigraph 3306 circulantS₁` is a Šoltés' digraph. -/
theorem isSoltesDigraph_circulantS₁ : IsSoltesDigraph (circulantDigraph 3306 circulantS₁) := by
  rw [circulantS₁_eq_sdiff]
  exact isSoltesDigraph_3306_sdiff_card5 (by decide) (by decide)

/-- The order-`3306` circulant digraph `circulantDigraph 3306 circulantS₂` is a Šoltés' digraph. -/
theorem isSoltesDigraph_circulantS₂ : IsSoltesDigraph (circulantDigraph 3306 circulantS₂) := by
  rw [circulantS₂_eq_sdiff]
  exact isSoltesDigraph_3306_sdiff_card5 (by decide) (by decide)

/-- The order-`3306` circulant digraph `circulantDigraph 3306 circulantS₃` is a Šoltés' digraph. -/
theorem isSoltesDigraph_circulantS₃ : IsSoltesDigraph (circulantDigraph 3306 circulantS₃) := by
  rw [circulantS₃_eq_sdiff]
  exact isSoltesDigraph_3306_sdiff_card5 (by decide) (by decide)

end JumpSetsAndDistances3306

end Papers.arxiv_2501_00102
