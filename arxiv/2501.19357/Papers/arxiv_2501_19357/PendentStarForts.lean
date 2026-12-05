module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19357.DoubleStars
public import Papers.arxiv_2501_19357.Irrelevant
public import Papers.arxiv_2501_19357.LeafyAndStars

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Pendent-Star Minimal-Fort Reductions and Base Cases

Helper constructions and reduction lemmas for Theorem 3.12 and Lemma 3.13 of Bonnie C. Jacob,
*Well-failed graphs* (`arXiv:2501.19357v1`), proved under standard Lean axioms:

1. **Path and generalized-star minimal-fort coverings**:
   - `exists_iso_pathGraph_of_no_highDegree`: any finite tree on at least two vertices with no
     high-degree vertex is isomorphic to `pathGraph (Nat.card V)`.
   - `forall_mem_exists_isMinimalFort_pathGraph`: for `n ≥ 2` and `n ≠ 3`, every vertex of
     `pathGraph n` lies in some minimal fort.
   - `forall_mem_exists_isMinimalFort_of_isGeneralizedStar_of_no_doublePendant`: in a finite
     generalized star with no double pendants, every vertex lies in some minimal fort.
2. **Pendent generalized star reductions**:
   - `exists_shortest_leg_of_no_doublePendant`: choosing a shortest leg of a pendent generalized
     star in a double-pendant-free tree leaves every other leg of length at least two.
   - `isMinimalFort_lift_of_isPendentGenStar`: lifting a minimal fort from `T.induce U` (obtained
     by deleting all legs `L i` for `i ≠ i₀`, each of length `≥ 2`) back to `T`.
   - `leafEndingWhiteSet` & `isMinimalFort_swap_len1_leg`: swapping a length-1 leg out of a
     minimal fort of `T.induce U` for a minimal-fort coloring on another leg containing both its
     root neighbor and its leaf endpoint.
   - `induce_isPendentGenStar_props`: tree, size-drop, double-pendant-freeness, and high-degree
     count invariants of `T.induce U`.
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

/-! ### 1. Paths and Generalized Stars Without Double Pendants -/

section BaseTrees

variable {V : Type*}

private lemma isLeaf_of_degree_eq_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    (hdeg : G.degree x = 1) : G.IsLeaf x := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdeg
  refine ⟨y, ?_, fun z hz ↦ Finset.mem_singleton.mp (hy ▸ (mem_neighborFinset G x z).mpr hz)⟩
  dsimp only; rw [← mem_neighborFinset G x y, hy]; exact Finset.mem_singleton_self y

/-- Any finite tree on at least two vertices with no high-degree vertex is isomorphic to
`pathGraph (Nat.card V)`. -/
theorem exists_iso_pathGraph_of_no_highDegree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Nat.card V) (hnohd : ∀ v, ¬ IsHighDegree T v) :
    Nonempty (T ≃g pathGraph (Nat.card V)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, _, _, hu_deg, _⟩ := hT.exists_ne_and_degree_eq_one
  have hlu : T.IsLeaf u := isLeaf_of_degree_eq_one hu_deg
  have hzf : T.IsZeroForcingSet {u} := by
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
    intro z
    obtain ⟨p, hp⟩ := (hT.existsUnique_path u z).exists
    have hwalk : ∀ {a b : V} (q : T.Walk a b), q.IsPath →
        a ∈ T.zeroForcingClosure {u} →
        (a = u ∨ ∃ prev, T.Adj prev a ∧ prev ∈ T.zeroForcingClosure {u}) →
        b ∈ T.zeroForcingClosure {u} := by
      intro a b q
      induction q with
      | nil => intro _ ha _; exact ha
      | @cons x y w hxy q' ih =>
        intro hq hx hprev
        rw [Walk.cons_isPath_iff] at hq
        have hy_cl : y ∈ T.zeroForcingClosure {u} := by
          by_cases hy : y ∈ T.zeroForcingClosure {u}
          · exact hy
          · rw [← T.zeroForcingClosure_idem {u}]
            refine T.zeroForcingStep_subset_zeroForcingClosure _
              ((T.mem_zeroForcingStep _ y).mpr (Or.inr ⟨x, hx, hy, hxy, fun z' hxz' hz' ↦ ?_⟩))
            rcases hprev with rfl | ⟨prev, hpx, hprev_cl⟩
            · exact hlu.eq_of_adj hxz' hxy
            · by_contra hzy
              have hp_ne : prev ≠ y := fun h ↦ hy (h ▸ hprev_cl)
              have hp_ne' : prev ≠ z' := fun h ↦ hz' (h ▸ hprev_cl)
              exact hnohd x ⟨prev, y, z', hp_ne, hp_ne', Ne.symm hzy, hpx.symm, hxy, hxz'⟩
        exact ih hq.1 hy_cl (Or.inr ⟨x, hxy, hx⟩)
    exact hwalk p hp (T.subset_zeroForcingClosure {u} (Set.mem_singleton u)) (Or.inl rfl)
  obtain ⟨n, e, _, _⟩ := (isZeroForcingSet_singleton_iff_exists_iso_pathGraph T u).mp hzf
  have hncard : Nat.card V = n := by
    simpa [Nat.card_fin] using Nat.card_congr e.toEquiv
  exact ⟨hncard ▸ e⟩

private def pathOddPivotWhiteSet (n m : ℕ) : Set (Fin n) :=
  {x : Fin n |
    (x.val < m ∧ x.val % 2 = 0) ∨ x.val = m ∨ (m < x.val ∧ (x.val % 2 = 1 ∨ x.val + 1 = n))}

private lemma mem_pathOddPivotWhiteSet_iff {n m : ℕ} {x : Fin n} :
    x ∈ pathOddPivotWhiteSet n m ↔
      (x.val < m ∧ x.val % 2 = 0) ∨ x.val = m ∨
        (m < x.val ∧ (x.val % 2 = 1 ∨ x.val + 1 = n)) := Iff.rfl

private lemma zero_mem_of_isFort_pathGraph {n : ℕ} (hn : 2 ≤ n) {F : Set (Fin n)}
    (hF : IsFort (pathGraph n) F) : (⟨0, by omega⟩ : Fin n) ∈ F := by
  by_contra h0
  have hall : ∀ k (hk : k < n), (⟨k, hk⟩ : Fin n) ∉ F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | k
      · intro _; exact h0
      · intro hk hkF
        by_cases hk0 : k = 0
        · subst hk0
          exact hF.2 ⟨0, by omega⟩ h0 ⟨⟨1, hk⟩, ⟨pathGraph_adj.mpr (Or.inl rfl), hkF⟩,
            fun ⟨w, hw_lt⟩ ⟨hw, _⟩ ↦ by
              simp only [pathGraph_adj] at hw
              rcases hw with h | h <;> exact Fin.ext (by dsimp at *; omega)⟩
        · exact hF.2 ⟨k, by omega⟩ (ih k (by omega) (by omega))
            ⟨⟨k + 1, hk⟩, ⟨pathGraph_adj.mpr (Or.inl rfl), hkF⟩, fun ⟨w, hw_lt⟩ ⟨hw, hwF⟩ ↦ by
              simp only [pathGraph_adj] at hw
              have := hk
              rcases hw with h | h
              · exact Fin.ext (by dsimp only; omega)
              · have hweq : (⟨w, hw_lt⟩ : Fin n) = ⟨k - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                exact absurd (hweq ▸ hwF) (ih (k - 1) (by omega) (by omega))⟩
  obtain ⟨x, hxF⟩ := hF.nonempty
  exact hall x.val x.isLt hxF

private lemma last_mem_of_isFort_pathGraph {n : ℕ} (hn : 2 ≤ n) {F : Set (Fin n)}
    (hF : IsFort (pathGraph n) F) : (⟨n - 1, by omega⟩ : Fin n) ∈ F := by
  by_contra hlast
  have hall : ∀ k (hk : k < n), (⟨n - 1 - k, by omega⟩ : Fin n) ∉ F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | k
      · intro _; simpa using hlast
      · intro hk hkF
        by_cases hk0 : k = 0
        · subst hk0
          exact hF.2 ⟨n - 1, by omega⟩ hlast
            ⟨⟨n - 2, by omega⟩, ⟨pathGraph_adj.mpr (Or.inr (by dsimp; omega)), hkF⟩,
              fun ⟨w, hw_lt⟩ ⟨hw, _⟩ ↦ by
                simp only [pathGraph_adj] at hw
                rcases hw with h | h <;> exact Fin.ext (by dsimp only; omega)⟩
        · exact hF.2 ⟨n - 1 - k, by omega⟩ (ih k (by omega) (by omega))
            ⟨⟨n - 1 - (k + 1), by omega⟩, ⟨pathGraph_adj.mpr (Or.inr (by dsimp; omega)), hkF⟩,
              fun ⟨w, hw_lt⟩ ⟨hw, hwF⟩ ↦ by
                simp only [pathGraph_adj] at hw
                have := hk
                rcases hw with h | h
                · have hweq : (⟨w, hw_lt⟩ : Fin n) = ⟨n - 1 - (k - 1), by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  exact absurd (hweq ▸ hwF) (ih (k - 1) (by omega) (by omega))
                · exact Fin.ext (by dsimp only; omega)⟩
  obtain ⟨x, hxF⟩ := hF.nonempty
  have hxeq : x = ⟨n - 1 - (n - 1 - x.val), by omega⟩ := Fin.ext (by dsimp; have := x.isLt; omega)
  exact hall (n - 1 - x.val) (by omega) (hxeq ▸ hxF)

private lemma step_two_of_isFort_pathGraph {n : ℕ} {F : Set (Fin n)}
    (hF : IsFort (pathGraph n) F) {k : ℕ} (hk1 : k + 1 < n)
    (hkF : (⟨k, by omega⟩ : Fin n) ∈ F) (hk1F : (⟨k + 1, hk1⟩ : Fin n) ∉ F) :
    ∃ hk2 : k + 2 < n, (⟨k + 2, hk2⟩ : Fin n) ∈ F := by
  by_contra hno; push Not at hno
  exact hF.2 ⟨k + 1, hk1⟩ hk1F
    ⟨⟨k, by omega⟩, ⟨pathGraph_adj.mpr (Or.inr rfl), hkF⟩, fun w ⟨hw, hwF⟩ ↦ by
      rcases pathGraph_adj.mp hw with h | h
      · have hk2 : k + 2 < n := by dsimp at h; omega
        have hweq : w = ⟨k + 2, hk2⟩ := Fin.ext (by dsimp at h ⊢; omega)
        exact absurd (hweq ▸ hwF) (hno hk2)
      · exact Fin.ext (by dsimp at h ⊢; omega)⟩

private lemma isMinimalFort_pathOddPivotWhiteSet {n m : ℕ} (hn5 : 5 ≤ n) (hn_odd : n % 2 = 1)
    (hm_odd : m % 2 = 1) (hm_lt : m + 2 < n) :
    IsMinimalFort (pathGraph n) (pathOddPivotWhiteSet n m) := by
  have hfort : IsFort (pathGraph n) (pathOddPivotWhiteSet n m) := by
    refine ⟨⟨⟨0, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp⟩⟩,
      fun x hxW ⟨z, ⟨hxz, hzW⟩, huniq⟩ ↦ ?_⟩
    rw [mem_pathOddPivotWhiteSet_iff] at hxW
    have hx0 : x.val ≠ 0 := fun h ↦ hxW (Or.inl ⟨by omega, by omega⟩)
    have hxlast : x.val + 1 ≠ n := fun h ↦ hxW (Or.inr (Or.inr ⟨by omega, Or.inr h⟩))
    let p1 : Fin n := ⟨x.val - 1, by omega⟩
    let p2 : Fin n := ⟨x.val + 1, by omega⟩
    have hp1W : p1 ∈ pathOddPivotWhiteSet n m := by
      rw [mem_pathOddPivotWhiteSet_iff]; dsimp [p1]; omega
    have hp2W : p2 ∈ pathOddPivotWhiteSet n m := by
      rw [mem_pathOddPivotWhiteSet_iff]; dsimp [p2]; omega
    have h12 : p1 ≠ p2 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
    exact h12 ((huniq p1 ⟨pathGraph_adj.mpr (Or.inr (by dsimp [p1]; omega)), hp1W⟩).trans
      (huniq p2 ⟨pathGraph_adj.mpr (Or.inl rfl), hp2W⟩).symm)
  refine ⟨hfort, fun U hU hUfort ↦ hU.not_subset ?_⟩
  have h0U : (⟨0, by omega⟩ : Fin n) ∈ U := zero_mem_of_isFort_pathGraph (by omega) hUfort
  have hlastU : (⟨n - 1, by omega⟩ : Fin n) ∈ U := last_mem_of_isFort_pathGraph (by omega) hUfort
  have heven_lt : ∀ j (hj : 2 * j < m), (⟨2 * j, by omega⟩ : Fin n) ∈ U := by
    intro j; induction j with
    | zero => intro _; exact h0U
    | succ j ih =>
      intro hj
      have hodd_not : (⟨2 * j + 1, by omega⟩ : Fin n) ∉ U := fun hm ↦ by
        have := hU.subset hm; rw [mem_pathOddPivotWhiteSet_iff] at this; dsimp at this; omega
      obtain ⟨_, hnext⟩ := step_two_of_isFort_pathGraph hUfort (by omega) (ih (by omega)) hodd_not
      have heq : (⟨2 * j + 2, by omega⟩ : Fin n) = ⟨2 * (j + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact heq ▸ hnext
  have hm_prevU : (⟨m - 1, by omega⟩ : Fin n) ∈ U := by
    have heq : (⟨2 * (m / 2), by omega⟩ : Fin n) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact heq ▸ heven_lt (m / 2) (by omega)
  have hmU : (⟨m, by omega⟩ : Fin n) ∈ U := by
    by_contra hm_not
    have hm_not' : (⟨m - 1 + 1, by omega⟩ : Fin n) ∉ U := by
      have heq : (⟨m, by omega⟩ : Fin n) = ⟨m - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact heq ▸ hm_not
    obtain ⟨_, hnext⟩ := step_two_of_isFort_pathGraph hUfort (by omega) hm_prevU hm_not'
    have hmemW := hU.subset hnext
    rw [mem_pathOddPivotWhiteSet_iff] at hmemW; dsimp at hmemW; omega
  have hodd_gt : ∀ j (hj : m + 2 * j < n), (⟨m + 2 * j, hj⟩ : Fin n) ∈ U := by
    intro j; induction j with
    | zero =>
      intro _
      have heq : (⟨m, by omega⟩ : Fin n) = ⟨m + 2 * 0, by omega⟩ := Fin.ext rfl
      exact heq ▸ hmU
    | succ j ih =>
      intro hj
      have heven_not : (⟨m + 2 * j + 1, by omega⟩ : Fin n) ∉ U := fun hm ↦ by
        have := hU.subset hm; rw [mem_pathOddPivotWhiteSet_iff] at this; dsimp at this; omega
      obtain ⟨_, hnext⟩ := step_two_of_isFort_pathGraph hUfort (by omega) (ih (by omega)) heven_not
      have heq : (⟨m + 2 * j + 2, by omega⟩ : Fin n) = ⟨m + 2 * (j + 1), hj⟩ :=
        Fin.ext (by dsimp; omega)
      exact heq ▸ hnext
  intro x hxW
  rw [mem_pathOddPivotWhiteSet_iff] at hxW
  rcases hxW with ⟨hlt, hev⟩ | heq | ⟨hgt, hodd | hlast⟩
  · have hxeq : (⟨2 * (x.val / 2), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    exact hxeq ▸ heven_lt (x.val / 2) (by omega)
  · have hxeq : (⟨m, by omega⟩ : Fin n) = x := Fin.ext heq.symm
    exact hxeq ▸ hmU
  · have hxeq : (⟨m + 2 * ((x.val - m) / 2), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    exact hxeq ▸ hodd_gt ((x.val - m) / 2) (by omega)
  · have hxeq : (⟨n - 1, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    exact hxeq ▸ hlastU

private def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    have ha := a.isLt; have hb := b.isLt; omega

/-- For `n ≥ 2` and `n ≠ 3`, every vertex of `pathGraph n` belongs to some minimal fort. -/
theorem forall_mem_exists_isMinimalFort_pathGraph {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≠ 3)
    (i : Fin n) : ∃ W : Set (Fin n), IsMinimalFort (pathGraph n) W ∧ i ∈ W := by
  by_cases hstd : i.val % 2 = 0 ∨ i.val + 1 = n
  · refine ⟨pathStandardWhiteSet n, isMinimalFort_pathStandardWhiteSet (by omega), ?_⟩
    rw [mem_pathStandardWhiteSet_iff, mem_pathStandardBlueSet_iff]; omega
  · push Not at hstd
    by_cases hneven : n % 2 = 0
    · refine ⟨Fin.rev '' pathStandardWhiteSet n,
        (isMinimalFort_image_iff_of_iso (pathGraphRevIso n) (pathStandardWhiteSet n)).mpr
          (isMinimalFort_pathStandardWhiteSet (by omega)),
        ⟨Fin.rev i, ?_, Fin.rev_rev i⟩⟩
      rw [mem_pathStandardWhiteSet_iff, mem_pathStandardBlueSet_iff, Fin.val_rev]
      have hi := i.isLt; omega
    · have hn5 : 5 ≤ n := by omega
      by_cases hilt : i.val + 2 < n
      · exact ⟨pathOddPivotWhiteSet n i.val,
          isMinimalFort_pathOddPivotWhiteSet hn5 (by omega) (by omega) hilt,
          Or.inr (Or.inl rfl)⟩
      · have hrev_lt : (Fin.rev i).val + 2 < n := by
          rw [Fin.val_rev]; have hi := i.isLt; omega
        refine ⟨Fin.rev '' pathOddPivotWhiteSet n (Fin.rev i).val,
          (isMinimalFort_image_iff_of_iso (pathGraphRevIso n) _).mpr
            (isMinimalFort_pathOddPivotWhiteSet hn5 (by omega)
              (by rw [Fin.val_rev]; have hi := i.isLt; omega) hrev_lt),
          ⟨Fin.rev i, Or.inr (Or.inl rfl), Fin.rev_rev i⟩⟩

/-- In a finite generalized star with no double pendants, every vertex lies in some minimal
fort. -/
theorem forall_mem_exists_isMinimalFort_of_isGeneralizedStar_of_no_doublePendant [Finite V]
    {T : SimpleGraph V} (hT : IsGeneralizedStar T) (hndp : ∀ v, ¬ HasDoublePendant T v) (x : V) :
    ∃ W : Set V, IsMinimalFort T W ∧ x ∈ W := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hTree, c, hc_hd, hc_uniq⟩ := hT
  let N : Set V := T.neighborSet c
  have hN3 : 3 ≤ N.ncard := (isHighDegree_iff_three_le_ncard_neighborSet T c).mp hc_hd
  have hcardN3 : 3 ≤ Fintype.card N := by
    simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hN3
  have hleg_ex : ∀ u : N, ∃ L, IsPendentPath T c L ∧ ∃ (hL : 0 < L.length), L[0] = u.1 := fun u ↦
    exists_isPendentPath_of_no_highDegree hTree u.2 fun z ⟨p, hp, hu⟩ hhz ↦ by
      have hzc : z = c := hc_uniq z hhz; subst hzc; cases p with
      | nil => simp at hu; exact T.ne_of_adj u.2 hu.symm
      | @cons _ _ _ hzb q => exact (Walk.cons_isPath_iff hzb q |>.mp hp).2 q.end_mem_support
  choose L hL hlen h0 using hleg_ex
  have hL_ne : ∀ {u w : N}, u ≠ w → L u ≠ L w := fun {u w} huw heq ↦ huw (Subtype.ext
    ((h0 u).symm.trans (by simp [heq, h0 w])))
  have hmem_leg : ∀ y, y ≠ c → ∃ u : N, y ∈ L u := by
    intro y hyc; obtain ⟨w, hcw, q, hq, hc_not⟩ := exists_first_step_of_ne hTree hyc
    let u : N := ⟨w, hcw⟩; obtain ⟨q', hq', hc_not'⟩ :
        ∃ q' : T.Walk ((L u)[0]'(hlen u)) y, q'.IsPath ∧ c ∉ q'.support := by
      rw [h0 u]; exact ⟨q, hq, hc_not⟩
    exact ⟨u, mem_isPendentPath_of_walk (hL u) (hlen u) q' hq' hc_not' (by omega)⟩
  have hge2_of_ne : ∀ {u w : N}, u ≠ w → 2 ≤ (L u).length ∨ 2 ≤ (L w).length := by
    intro u w huw; by_contra hboth; push Not at hboth
    have hlu : (L u).length = 1 := by have := hlen u; omega
    have hlw : (L w).length = 1 := by have := hlen w; omega
    have hiu : (L u).length - 1 = 0 := by omega
    have hiw : (L w).length - 1 = 0 := by omega
    have hlfu := (hL u).isLeaf_last; simp only [hiu, h0 u] at hlfu
    have hlfw := (hL w).isLeaf_last; simp only [hiw, h0 w] at hlfw
    exact hndp c ⟨u.1, w.1, Subtype.coe_ne_coe.mpr huw, ⟨u.2, hlfu⟩, ⟨w.2, hlfw⟩⟩
  have hother_ge2 : ∀ u : N, ∃ w : N, w ≠ u ∧ 2 ≤ (L w).length := by
    intro u
    obtain ⟨w₁, hw₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simp at hcardN3 ⊢; omega : ({u} : Finset N).card < Fintype.card N)
    simp only [Finset.mem_univ, Finset.mem_singleton, true_and] at hw₁
    by_cases hl1 : 2 ≤ (L w₁).length
    · exact ⟨w₁, hw₁, hl1⟩
    · obtain ⟨w₂, hw₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by have := Finset.card_insert_le u {w₁}
            simp at hcardN3 this ⊢; omega :
          ({u, w₁} : Finset N).card < Fintype.card N)
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hw₂
      rcases hge2_of_ne hw₂.2 with h | h
      · exact ⟨w₂, hw₂.1, h⟩
      · exact absurd h hl1
  have hadj_mf : IsMinimalFort T (adjustedGenStarWhiteSet T c) := by
    by_cases hnoleaf : ∀ w, T.Adj c w → ¬ T.IsLeaf w
    · exact IsGeneralizedStar.isMinimalFort_adjustedGenStarWhiteSet
        ⟨hTree, c, hc_hd, hc_uniq⟩ hc_hd hnoleaf
    · push Not at hnoleaf; obtain ⟨ℓ₀, hcℓ₀, hlℓ₀⟩ := hnoleaf
      let uℓ : N := ⟨ℓ₀, hcℓ₀⟩
      have hL_uℓ : L uℓ = [ℓ₀] := (hL uℓ).eq_of_getElem_zero_eq
        ⟨Nat.zero_lt_one, List.nodup_singleton ℓ₀, by simp [T.ne_of_adj hcℓ₀], hcℓ₀,
          fun _ hi ↦ by simp at hi,
          fun z hz ↦ Or.inl (hlℓ₀.eq_of_adj hz hcℓ₀.symm),
          fun _ _ hi2 ↦ by simp at hi2; omega⟩
        (by simp [h0 uℓ, uℓ])
      have hall_other_ge2 : ∀ u : N, u ≠ uℓ → 2 ≤ (L u).length := fun u hu ↦
        (hge2_of_ne hu).resolve_right (by simp [hL_uℓ])
      have hfort : IsFort T (adjustedGenStarWhiteSet T c) := by
        refine ⟨⟨c, Or.inl (by simp)⟩, fun y hyW ⟨w, ⟨hyw, hwW⟩, huniq⟩ ↦ ?_⟩
        have hyc : y ≠ c := fun h ↦ hyW (h ▸ Or.inl (by simp))
        obtain ⟨u, hyu⟩ := hmem_leg y hyc
        have hu_ne : u ≠ uℓ := fun heq ↦ by
          rw [heq, hL_uℓ, List.mem_singleton] at hyu; exact hyW (hyu ▸ Or.inr hlℓ₀)
        obtain ⟨w₁, w₂, hw12, hw1, hw2, hyw1, hyw2⟩ :=
          (hL u).exists_two_nbrs_in_adjusted hTree (hall_other_ge2 u hu_ne) hyu hyW
        have hsub_W : insert c ({z | z ∈ L u} ∩ adjustedGenStarWhiteSet T c) ⊆
            adjustedGenStarWhiteSet T c := by
          rintro z (rfl | ⟨_, hz⟩); exacts [Or.inl (by simp), hz]
        exact hw12 ((huniq w₁ ⟨hyw1, hsub_W hw1⟩).trans (huniq w₂ ⟨hyw2, hsub_W hw2⟩).symm)
      refine ⟨hfort, fun U hU hUfort ↦ hU.not_subset ?_⟩
      have hsub : ∀ u : N, U ∩ {z | z ∈ L u} ⊆ {z | z ∈ L u} ∩ adjustedGenStarWhiteSet T c :=
        fun u z hz ↦ ⟨hz.2, hU.subset hz.1⟩
      have hcU : c ∈ U := by
        obtain ⟨z₀, hz₀U⟩ := hUfort.nonempty
        by_cases hzc : z₀ = c
        · exact hzc ▸ hz₀U
        · obtain ⟨u, hzu⟩ := hmem_leg z₀ hzc
          by_cases hu_ne : u = uℓ
          · rw [hu_ne, hL_uℓ, List.mem_singleton] at hzu; subst z₀
            by_contra hc_not
            exact hUfort.2 c hc_not ⟨ℓ₀, ⟨hcℓ₀, hz₀U⟩, fun z ⟨hcz, hzU⟩ ↦ by
              by_cases hzℓ : z = ℓ₀
              · exact hzℓ
              · obtain ⟨u', hzu'⟩ := hmem_leg z (T.ne_of_adj hcz).symm
                have hu'_ne : u' ≠ uℓ := fun heq ↦ hzℓ (by simpa [heq, hL_uℓ] using hzu')
                exact absurd ((adjusted_leg_pull_and_push hTree (hL u')
                  (hall_other_ge2 u' hu'_ne) hUfort (hsub u')).1 ⟨z, hzu', hzU⟩) hc_not⟩
          · exact (adjusted_leg_pull_and_push hTree (hL u)
              (hall_other_ge2 u hu_ne) hUfort (hsub u)).1 ⟨z₀, hzu, hz₀U⟩
      intro y hyW
      by_cases hyc : y = c
      · exact hyc ▸ hcU
      · obtain ⟨u, hyu⟩ := hmem_leg y hyc
        by_cases hu_ne : u = uℓ
        · rw [hu_ne, hL_uℓ, List.mem_singleton] at hyu; subst y
          exact mem_of_isLeaf_of_adj_mem_of_isFort hUfort hlℓ₀ hcℓ₀.symm hcU
        · exact (adjusted_leg_pull_and_push hTree (hL u)
            (hall_other_ge2 u hu_ne) hUfort (hsub u)).2 hcU ⟨hyu, hyW⟩
  by_cases hxc : x = c
  · exact ⟨adjustedGenStarWhiteSet T c, hadj_mf, hxc ▸ Or.inl (by simp)⟩
  · obtain ⟨u, hxu⟩ := hmem_leg x hxc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxu
    by_cases hadj_mem : (k + 1) % 2 = 0 ∨ k + 1 = (L u).length
    · exact ⟨adjustedGenStarWhiteSet T c, hadj_mf,
        (mem_adjustedGenStarWhiteSet_leg_iff hTree (hL u) hk).mpr hadj_mem⟩
    · obtain ⟨w, hwu, _⟩ := hother_ge2 u
      exact ⟨standardTwoLegWhiteSet (L u) (L w),
        isMinimalFort_standardTwoLegWhiteSet hTree (hL u) (hL w) (hL_ne hwu.symm),
        Or.inl ⟨k, hk, rfl, Or.inl (by omega)⟩⟩

end BaseTrees

/-! ### 2. Pendent Generalized Star Reduction and Theorem 3.12 / Lemma 3.13 -/

section NoDoublePendantTrees

variable {V : Type*}

private lemma exists_unique_outside_nbr_of_isPendentGenStar {T : SimpleGraph V}
    (hT : T.IsTree) {v : V} {k : ℕ} {L : Fin k → List V} {R : Set V}
    (hL : ∀ i, IsPendentPath T v (L i))
    (hR : R = insert v (⋃ i, {x | x ∈ L i})) (hne_out : (Set.univ \ R).Nonempty)
    (hconn_out : ∀ a ∈ Set.univ \ R, ∀ b ∈ Set.univ \ R, ∃ p : T.Walk a b, v ∉ p.support) :
    ∃ w₀ ∈ Set.univ \ R, T.Adj v w₀ ∧ ∀ y ∈ Set.univ \ R, T.Adj v y → y = w₀ := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne_out
  have ha₀_ne_v : a₀ ≠ v := fun h ↦ ha₀.2 (hR ▸ Or.inl h)
  obtain ⟨w₀, hvw₀, q, hq, hv_not⟩ := exists_first_step_of_ne hT ha₀_ne_v
  have hw₀_out : w₀ ∈ Set.univ \ R := by
    refine ⟨Set.mem_univ w₀, fun hw₀R ↦ ?_⟩
    rw [hR] at hw₀R
    rcases hw₀R with rfl | hmem
    · exact T.ne_of_adj hvw₀ rfl
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
      obtain ⟨i, hi⟩ := hmem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      have hj0 : j = 0 := by
        have d1 := (hL i).dist_eq hT hj
        have d2 := dist_eq_length_of_isPath hT (isPath_cons_nil hvw₀)
        rw [d1] at d2; simp at d2; omega
      subst hj0
      exact ha₀.2 (hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i,
        mem_isPendentPath_of_walk (hL i) hj q hq hv_not (by omega)⟩))
  refine ⟨w₀, hw₀_out, hvw₀, fun y hy_out hvy ↦ ?_⟩
  obtain ⟨p, hv_not_p⟩ := hconn_out w₀ hw₀_out y hy_out
  set p_path := p.toPath
  have hv_not_path : v ∉ p_path.1.support := fun hm ↦
    hv_not_p (Walk.support_toPath_subset_support p hm)
  have hpeq : Walk.cons hvw₀ p_path.1 = Walk.cons hvy Walk.nil :=
    (hT.existsUnique_path v y).unique (p_path.2.cons hv_not_path) (isPath_cons_nil hvy)
  have hsupp := congrArg (fun w ↦ w.support[1]?) hpeq
  simpa using hsupp.symm

/-- In a pendent generalized star of a double-pendant-free tree, a shortest leg `i₀` leaves every
other leg `i ≠ i₀` of length at least two. -/
lemma exists_shortest_leg_of_no_doublePendant {T : SimpleGraph V}
    {v : V} {k : ℕ} (hk2 : 2 ≤ k) {L : Fin k → List V}
    (hLinj : Function.Injective L) (hL : ∀ i, IsPendentPath T v (L i))
    (hndp : ∀ z, ¬ HasDoublePendant T z) :
    ∃ i₀ : Fin k, ∀ i : Fin k, i ≠ i₀ → 2 ≤ (L i).length := by
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin k ↦ (L i).length)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, fun i hi ↦ ?_⟩
  by_contra hlt1
  have hli1 : (L i).length = 1 := by have := (hL i).1; omega
  have hle : (L i₀).length ≤ (L i).length := hmin i (Finset.mem_univ i)
  have hli01 : (L i₀).length = 1 := by have := (hL i₀).1; omega
  have hidx_i : (L i).length - 1 = 0 := by omega
  have hidx_i0 : (L i₀).length - 1 = 0 := by omega
  have hlfi := (hL i).isLeaf_last; simp only [hidx_i] at hlfi
  have hlfi0 := (hL i₀).isLeaf_last; simp only [hidx_i0] at hlfi0
  have hne0 : (L i)[0]'(hL i).1 ≠ (L i₀)[0]'(hL i₀).1 := fun h ↦
    hi (hLinj ((hL i).eq_of_getElem_zero_eq (hL i₀) h))
  exact hndp v ⟨(L i)[0]'(hL i).1, (L i₀)[0]'(hL i₀).1, hne0,
    ⟨(hL i).2.2.2.1, hlfi⟩, ⟨(hL i₀).2.2.2.1, hlfi0⟩⟩

private lemma mem_starComplement_iff {T : SimpleGraph V} (hT : T.IsTree)
    {v : V} {k : ℕ} {L : Fin k → List V} {R : Set V}
    (hLinj : Function.Injective L) (hL : ∀ i, IsPendentPath T v (L i))
    (hR : R = insert v (⋃ i, {x | x ∈ L i})) (i₀ : Fin k) (x : V) :
    x ∈ (⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i})ᶜ ↔ x = v ∨ x ∈ L i₀ ∨ x ∈ Set.univ \ R := by
  have hdisj_legs : ∀ {i j : Fin k}, i ≠ j → Disjoint {y | y ∈ L i} {y | y ∈ L j} := fun hij ↦
    (hL _).disjoint_of_ne hT (hL _) (fun h ↦ hij (hLinj h))
  refine ⟨fun hxU ↦ ?_, fun hor ↦ ?_⟩
  · by_cases hxv : x = v
    · exact Or.inl hxv
    · by_cases hxR : x ∈ R
      · rw [hR] at hxR
        rcases hxR with rfl | hmem
        · exact Or.inl rfl
        · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
          obtain ⟨i, hxi⟩ := hmem
          by_cases hi : i = i₀
          · exact Or.inr (Or.inl (hi ▸ hxi))
          · exact absurd (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi⟩⟩) hxU
      · exact Or.inr (Or.inr ⟨Set.mem_univ x, hxR⟩)
  · rcases hor with rfl | h1 | h2
    · intro hv
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
      obtain ⟨i, _, hvi⟩ := hv; exact (hL i).2.2.1 hvi
    · intro hx_not
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx_not
      obtain ⟨i, hne, hxi⟩ := hx_not
      exact Set.disjoint_left.mp (hdisj_legs hne) hxi h1
    · intro hx_not
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx_not
      obtain ⟨i, _, hxi⟩ := hx_not
      exact h2.2 (hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, hxi⟩))

private lemma starComplement_no_cross_adj {T : SimpleGraph V} (hT : T.IsTree)
    {v : V} {k : ℕ} {L : Fin k → List V} {R : Set V}
    (hLinj : Function.Injective L) (hL : ∀ i, IsPendentPath T v (L i))
    (hR : R = insert v (⋃ i, {x | x ∈ L i}))
    (hno_edge : ∀ i, ∀ x ∈ L i, ∀ y ∈ Set.univ \ R, ¬ T.Adj x y)
    (i₀ : Fin k) {i : Fin k} (hi : i ≠ i₀) {x : V} (hxL : x ∈ L i)
    {y : V} (hyU : y ∈ (⋃ (j : Fin k) (_ : j ≠ i₀), {z | z ∈ L j})ᶜ) (hxy : T.Adj x y) :
    y = v := by
  have hdisj_legs : ∀ {a b : Fin k}, a ≠ b → Disjoint {z | z ∈ L a} {z | z ∈ L b} := fun hab ↦
    (hL _).disjoint_of_ne hT (hL _) (fun h ↦ hab (hLinj h))
  rcases (mem_starComplement_iff hT hLinj hL hR i₀ y).mp hyU with rfl | hy0 | hy_out
  · rfl
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxL
    cases m with
    | zero =>
      rcases (hL i).adj_zero_or hxy with rfl | ⟨h1, rfl⟩
      · rfl
      · exact absurd (List.getElem_mem h1) (Set.disjoint_left.mp (hdisj_legs hi).symm hy0)
    | succ m =>
      rcases (hL i).adj_succ_or (by omega) hm hxy with rfl | ⟨hn, rfl⟩
      · exact absurd (List.getElem_mem (by omega)) (Set.disjoint_left.mp (hdisj_legs hi).symm hy0)
      · exact absurd (List.getElem_mem hn) (Set.disjoint_left.mp (hdisj_legs hi).symm hy0)
  · exact absurd hxy (hno_edge i x hxL y hy_out)

/-- Lifting a minimal fort `W'` from the reduced tree `T.induce U` (obtained by deleting all legs
`L i` for `i ≠ i₀`, each of length `≥ 2`) back to a minimal fort of `T`. -/
lemma isMinimalFort_lift_of_isPendentGenStar {T : SimpleGraph V}
    (hT : T.IsTree) {v : V} {k : ℕ} {L : Fin k → List V} {R : Set V}
    (hLinj : Function.Injective L) (hL : ∀ i, IsPendentPath T v (L i))
    (hR : R = insert v (⋃ i, {x | x ∈ L i}))
    (hno_edge : ∀ i, ∀ x ∈ L i, ∀ y ∈ Set.univ \ R, ¬ T.Adj x y)
    (i₀ : Fin k) (hlen_ge2 : ∀ i : Fin k, i ≠ i₀ → 2 ≤ (L i).length) :
    let U : Set V := (⋃ (i : Fin k) (_ : i ≠ i₀), {x | x ∈ L i})ᶜ
    ∀ (W' : Set U), IsMinimalFort (T.induce U) W' →
      let W : Set V := (Subtype.val '' W') ∪
        {x | (⟨v, fun hv ↦ by
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
          obtain ⟨i, _, hvi⟩ := hv; exact (hL i).2.2.1 hvi⟩ : U) ∈ W' ∧
          x ∈ ⋃ (i : Fin k) (_ : i ≠ i₀), {y | y ∈ L i} ∩ adjustedGenStarWhiteSet T v}
      IsMinimalFort T W := by
  classical
  intro U W' hW' W
  have hvU : v ∈ U := (mem_starComplement_iff hT hLinj hL hR i₀ v).mpr (Or.inl rfl)
  have hno_cross : ∀ (i : Fin k) (hi : i ≠ i₀), ∀ x ∈ L i, ∀ y ∈ U, T.Adj x y → y = v :=
    fun _ hi _ hxL _ hyU hxy ↦ starComplement_no_cross_adj hT hLinj hL hR hno_edge i₀ hi hxL hyU hxy
  have hW_inter_U : W ∩ U = Subtype.val '' W' := by
    ext x; simp only [Set.mem_inter_iff, W]
    refine ⟨fun ⟨hxW, hxU⟩ ↦ ?_, fun hx ↦ ⟨Or.inl hx, by rcases hx with ⟨y, _, rfl⟩; exact y.2⟩⟩
    rcases hxW with hx1 | hx2
    · exact hx1
    · simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff] at hx2
      obtain ⟨_, i, hi, hxi, _⟩ := hx2
      exact absurd (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi⟩⟩) hxU
  have hW_mem_U : ∀ x : U, x.1 ∈ W ↔ x ∈ W' := fun x ↦ by
    have h1 : x.1 ∈ W ∩ U ↔ x.1 ∈ Subtype.val '' W' := Set.ext_iff.mp hW_inter_U x.1
    simpa [x.2, Subtype.val_injective.mem_set_image] using h1
  by_cases hvW' : (⟨v, hvU⟩ : U) ∈ W'
  · have hW_eq : W = (Subtype.val '' W') ∪
        ⋃ (i : Fin k) (_ : i ≠ i₀), {x | x ∈ L i} ∩ adjustedGenStarWhiteSet T v := by
      ext x; simp [W, hvW']
    have hvW : v ∈ W := Or.inl ⟨⟨v, hvU⟩, hvW', rfl⟩
    have hfort : IsFort T W := by
      refine ⟨⟨v, hvW⟩, fun x hxW ⟨z, ⟨hxz, hzW⟩, huniq⟩ ↦ ?_⟩
      by_cases hxU : x ∈ U
      · have hx_not_W' : (⟨x, hxU⟩ : U) ∉ W' := fun hm ↦ hxW ((hW_mem_U ⟨x, hxU⟩).mpr hm)
        refine hW'.1.2 ⟨x, hxU⟩ hx_not_W' ⟨⟨z, ?_⟩, ⟨hxz, ?_⟩, fun w' ⟨hxw', hw'W'⟩ ↦ ?_⟩
        · by_contra hz_not_U
          simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hz_not_U
          obtain ⟨i, hi, hzi⟩ := hz_not_U
          have hxv : x = v := hno_cross i hi z hzi x hxU hxz.symm
          exact hx_not_W' (by convert hvW')
        · exact (hW_mem_U _).mp hzW
        · exact Subtype.ext (huniq w'.1 ⟨hxw', (hW_mem_U w').mpr hw'W'⟩)
      · simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hxU
        obtain ⟨i, hi, hxi⟩ := hxU
        have hl2 : 2 ≤ (L i).length := hlen_ge2 i hi
        have hx_not_adj : x ∉ adjustedGenStarWhiteSet T v := fun hm ↦
          hxW (hW_eq ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi, hm⟩⟩))
        obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ :=
          (hL i).exists_two_nbrs_in_adjusted hT hl2 hxi hx_not_adj
        have hsub : insert v ({y | y ∈ L i} ∩ adjustedGenStarWhiteSet T v) ⊆ W := by
          rintro y (rfl | hy)
          · exact hvW
          · exact hW_eq ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hy⟩⟩)
        exact hw12 ((huniq w₁ ⟨hxw1, hsub hw1⟩).trans (huniq w₂ ⟨hxw2, hsub hw2⟩).symm)
    refine ⟨hfort, fun M hM hMfort ↦ hM.not_subset ?_⟩
    let M' : Set U := {x : U | x.1 ∈ M}
    have hvM : v ∈ M := by
      by_contra hv_not
      have hM_sub_U : M ⊆ U := by
        intro x hxM; by_contra hx_not_U
        simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hx_not_U
        obtain ⟨i, hi, hxi⟩ := hx_not_U
        have hl2 : 2 ≤ (L i).length := hlen_ge2 i hi
        have hsub_i : M ∩ {y | y ∈ L i} ⊆ {y | y ∈ L i} ∩ adjustedGenStarWhiteSet T v := by
          intro y ⟨hyM, hyL⟩
          refine ⟨hyL, ?_⟩
          rcases hW_eq ▸ hM.subset hyM with hy1 | hy2
          · rcases hy1 with ⟨z, _, rfl⟩
            exact absurd (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hyL⟩⟩) z.2
          · simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hy2
            obtain ⟨_, _, _, hy_adj⟩ := hy2
            exact hy_adj
        exact hv_not ((adjusted_leg_pull_and_push hT (hL i) hl2 hMfort hsub_i).1 ⟨x, hxi, hxM⟩)
      have hM'_fort0 : IsFort (T.induce U) M' := by
        obtain ⟨z₀, hz₀M⟩ := hMfort.nonempty
        refine ⟨⟨⟨z₀, hM_sub_U hz₀M⟩, hz₀M⟩, fun x hxM' ⟨w', ⟨hxw', hw'M'⟩, huniq'⟩ ↦ ?_⟩
        refine hMfort.2 x.1 hxM' ⟨w'.1, ⟨hxw', hw'M'⟩, fun z ⟨hxz, hzM⟩ ↦ ?_⟩
        exact congrArg Subtype.val (huniq' ⟨z, hM_sub_U hzM⟩ ⟨hxz, hzM⟩)
      have hM'_eq0 : M' = W' :=
        hW'.eq_of_isFort_subset hM'_fort0 (fun x hxM' ↦ (hW_mem_U x).mp (hM.subset hxM'))
      exact hv_not (show ⟨v, hvU⟩ ∈ M' from hM'_eq0 ▸ hvW')
    have hM'_fort : IsFort (T.induce U) M' := by
      refine ⟨⟨⟨v, hvU⟩, hvM⟩, fun x hxM' ⟨w', ⟨hxw', hw'M'⟩, huniq'⟩ ↦ ?_⟩
      refine hMfort.2 x.1 hxM' ⟨w'.1, ⟨hxw', hw'M'⟩, fun z ⟨hxz, hzM⟩ ↦ ?_⟩
      have hzU : z ∈ U := by
        by_contra hz_not_U
        simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hz_not_U
        obtain ⟨i, hi, hzi⟩ := hz_not_U
        have hxv : x.1 = v := hno_cross i hi z hzi x.1 x.2 hxz.symm
        have hxM : x.1 ∈ M := hxv.symm ▸ hvM
        exact hxM' hxM
      exact congrArg Subtype.val (huniq' ⟨z, hzU⟩ ⟨hxz, hzM⟩)
    have hM'_eq : M' = W' :=
      hW'.eq_of_isFort_subset hM'_fort (fun x hxM' ↦ (hW_mem_U x).mp (hM.subset hxM'))
    intro x hxW
    rcases hW_eq ▸ hxW with ⟨y, hyW', rfl⟩ | hx_rem
    · change y ∈ M'; rw [hM'_eq]; exact hyW'
    · simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx_rem
      obtain ⟨i, hi, hxi, hx_adj⟩ := hx_rem
      have hl2 : 2 ≤ (L i).length := hlen_ge2 i hi
      have hsub_i : M ∩ {y | y ∈ L i} ⊆ {y | y ∈ L i} ∩ adjustedGenStarWhiteSet T v := by
        intro y ⟨hyM, hyL⟩
        refine ⟨hyL, ?_⟩
        rcases hW_eq ▸ hM.subset hyM with ⟨z, _, rfl⟩ | hy2
        · exact absurd (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hyL⟩⟩) z.2
        · simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hy2
          obtain ⟨_, _, _, hy_adj⟩ := hy2
          exact hy_adj
      exact (adjusted_leg_pull_and_push hT (hL i) hl2 hMfort hsub_i).2 hvM ⟨hxi, hx_adj⟩
  · have hW_eq : W = Subtype.val '' W' := by ext x; simp [W, hvW']
    have hv_not_W : v ∉ W := fun hvW ↦ hvW' ((hW_mem_U ⟨v, hvU⟩).mp hvW)
    have hfort : IsFort T W := by
      obtain ⟨z₀', hz₀W'⟩ := hW'.1.nonempty
      refine ⟨⟨z₀'.1, hW_eq ▸ ⟨z₀', hz₀W', rfl⟩⟩, fun x hxW ⟨z, ⟨hxz, hzW⟩, huniq⟩ ↦ ?_⟩
      obtain ⟨z', hz'W', rfl⟩ := hW_eq ▸ hzW
      have hxU : x ∈ U := by
        by_contra hx_not_U
        simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hx_not_U
        obtain ⟨i, hi, hxi⟩ := hx_not_U
        exact hv_not_W ((hno_cross i hi x hxi z'.1 z'.2 hxz) ▸ hW_eq ▸ ⟨z', hz'W', rfl⟩)
      refine hW'.1.2 ⟨x, hxU⟩ (fun hm ↦ hxW (hW_eq ▸ ⟨⟨x, hxU⟩, hm, rfl⟩))
        ⟨z', ⟨hxz, hz'W'⟩, fun w' ⟨hxw', hw'W'⟩ ↦ ?_⟩
      exact Subtype.ext (huniq w'.1 ⟨hxw', hW_eq ▸ ⟨w', hw'W', rfl⟩⟩)
    refine ⟨hfort, fun M hM hMfort ↦ hM.not_subset ?_⟩
    have hM_sub_U : M ⊆ U := fun x hxM ↦ by
      rcases hW_eq ▸ hM.subset hxM with ⟨z, _, rfl⟩; exact z.2
    let M' : Set U := {x : U | x.1 ∈ M}
    have hM'_fort : IsFort (T.induce U) M' := by
      obtain ⟨z₀, hz₀M⟩ := hMfort.nonempty
      refine ⟨⟨⟨z₀, hM_sub_U hz₀M⟩, hz₀M⟩, fun x hxM' ⟨w', ⟨hxw', hw'M'⟩, huniq'⟩ ↦ ?_⟩
      refine hMfort.2 x.1 hxM' ⟨w'.1, ⟨hxw', hw'M'⟩, fun z ⟨hxz, hzM⟩ ↦ ?_⟩
      exact congrArg Subtype.val (huniq' ⟨z, hM_sub_U hzM⟩ ⟨hxz, hzM⟩)
    have hM'_eq : M' = W' :=
      hW'.eq_of_isFort_subset hM'_fort (fun x hxM' ↦ (hW_mem_U x).mp (hM.subset hxM'))
    intro x hxW
    obtain ⟨y, hyW', rfl⟩ := hW_eq ▸ hxW
    change y ∈ M'; rw [hM'_eq]; exact hyW'

/-- The white-vertex pattern along a pendent leg `L` containing `L[0]` (adjacent to the center),
all even-indexed vertices `L[2k]`, and the leaf endpoint `L[L.length - 1]`. -/
def leafEndingWhiteSet (L : List V) : Set V :=
  {x | ∃ (m : ℕ) (hm : m < L.length), L[m] = x ∧ (m % 2 = 0 ∨ m + 1 = L.length)}

lemma leafEndingWhiteSet_subset_mem {L : List V} : leafEndingWhiteSet L ⊆ {x | x ∈ L} := by
  rintro _ ⟨m, hm, rfl, _⟩; exact List.getElem_mem hm

lemma mem_leafEndingWhiteSet_zero {L : List V} (hlen : 0 < L.length) :
    L[0] ∈ leafEndingWhiteSet L :=
  ⟨0, hlen, rfl, Or.inl rfl⟩

lemma mem_leafEndingWhiteSet_last {L : List V} (hlen : 0 < L.length) :
    L[L.length - 1] ∈ leafEndingWhiteSet L :=
  ⟨L.length - 1, by omega, rfl, Or.inr (by omega)⟩

lemma isFort_leafEndingWhiteSet_step {T : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath T v L) {W : Set V} (hsub : leafEndingWhiteSet L ⊆ W)
    {x : V} (hxW : x ∉ W) (hxL : x ∈ L) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ T.Adj x w₁ ∧ T.Adj x w₂ := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxL
  have hnot_even : m % 2 ≠ 0 := fun h ↦ hxW (hsub ⟨m, hm, rfl, Or.inl h⟩)
  have hnot_last : m + 1 ≠ L.length := fun h ↦ hxW (hsub ⟨m, hm, rfl, Or.inr h⟩)
  have hm1 : 1 ≤ m := by omega
  have hm2 : m + 1 < L.length := by omega
  refine ⟨L[m - 1], L[m + 1], ?_,
    hsub ⟨m - 1, by omega, rfl, Or.inl (by omega)⟩,
    hsub ⟨m + 1, hm2, rfl, Or.inl (by omega)⟩, ?_, ?_⟩
  · intro heq
    have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1)
      (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨m + 1, hm2⟩) heq
    simp at hidx
  · have hadj := hL.2.2.2.2.1 (m - 1) (by omega)
    have hidx : m - 1 + 1 = m := by omega
    simpa [hidx] using hadj.symm
  · exact hL.2.2.2.2.1 m hm2

lemma leafEndingWhiteSet_pull_and_push {T : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath T v L) {M : Set V} (hM : IsFort T M) (hvM : v ∉ M)
    (hM_sub : M ∩ {z | z ∈ L} ⊆ leafEndingWhiteSet L)
    (hne : (M ∩ leafEndingWhiteSet L).Nonempty) :
    leafEndingWhiteSet L ⊆ M := by
  classical
  have hS_ne : ({m : Fin L.length | L[m.1] ∈ M}).toFinset.Nonempty := by
    obtain ⟨y, hyM, hyY⟩ := hne
    obtain ⟨m, hm, rfl⟩ := leafEndingWhiteSet_subset_mem hyY |> List.getElem_of_mem
    exact ⟨⟨m, hm⟩, by simpa using hyM⟩
  obtain ⟨mmax, hmmax_in, hmmax_le⟩ :
      ∃ m ∈ ({m : Fin L.length | L[m.1] ∈ M}).toFinset,
        ∀ j ∈ ({m : Fin L.length | L[m.1] ∈ M}).toFinset, j ≤ m :=
    ⟨_, Finset.max'_mem _ hS_ne, fun j hj ↦ Finset.le_max' _ j hj⟩
  have hmmax_mem : L[mmax.1] ∈ M := by
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hmmax_in
    exact hmmax_in
  have hmmax_gt : ∀ (j : ℕ) (hj : j < L.length), mmax.1 < j → L[j] ∉ M := by
    intro j hj hgt hjM
    have hle := hmmax_le ⟨j, hj⟩ (by simpa using hjM)
    exact Nat.not_lt.mpr hle hgt
  have hlast_M : L[L.length - 1]'(by have := hL.1; omega) ∈ M := by
    by_cases hlast : mmax.1 + 1 = L.length
    · have heq : L[L.length - 1]'(by have := hL.1; omega) = L[mmax.1] := by
        congr 1; omega
      exact heq ▸ hmmax_mem
    · exfalso
      have hm1 : mmax.1 + 1 < L.length := by have := mmax.2; omega
      have hz_not_M : L[mmax.1 + 1] ∉ M := hmmax_gt (mmax.1 + 1) hm1 (by omega)
      refine hM.2 L[mmax.1 + 1] hz_not_M ⟨L[mmax.1],
        ⟨(hL.2.2.2.2.1 mmax.1 hm1).symm, hmmax_mem⟩, fun q ⟨hzq, hqM⟩ ↦ ?_⟩
      rcases mmax with ⟨m, hm_lt⟩
      dsimp only at hm1 hzq hmmax_gt ⊢
      cases m with
      | zero =>
        cases hL.adj_succ_or (by omega) hm1 hzq with
        | inl hq1 => exact hq1
        | inr hq2 =>
          obtain ⟨hn, hq2⟩ := hq2
          exact absurd (hq2 ▸ hqM) (hmmax_gt 2 hn (by omega))
      | succ k =>
        cases hL.adj_succ_or (by omega) hm1 hzq with
        | inl hq1 => exact hq1
        | inr hq2 =>
          obtain ⟨hn, hq2⟩ := hq2
          exact absurd (hq2 ▸ hqM) (hmmax_gt (k + 3) hn (by omega))
  have hback : ∀ d : ℕ, ∀ (hd : d < L.length),
      ((L.length - 1 - d) % 2 = 0 ∨ d = 0) → L[L.length - 1 - d] ∈ M := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd hcond
      rcases eq_or_ne d 0 with rfl | hd0
      · simpa using hlast_M
      · rcases eq_or_ne d 1 with rfl | hd1
        · by_contra hnotM
          have hd_pos : 2 ≤ L.length := by omega
          have hnotM2 : L[L.length - 2] ∉ M := by
            have heq : L[L.length - 2] = L[L.length - 1 - 1] := by congr 1
            exact heq ▸ hnotM
          have hadj21 : T.Adj L[L.length - 2] L[L.length - 1] := by
            convert hL.2.2.2.2.1 (L.length - 2) (by omega) using 2
            omega
          refine hM.2 L[L.length - 2] hnotM2
            ⟨L[L.length - 1], ⟨hadj21, hlast_M⟩, fun q ⟨hzq, hqM⟩ ↦ ?_⟩
          cases hlen2 : L.length - 2 with
          | zero =>
            have hrew : L[L.length - 2] = L[0] := by congr 1
            rw [hrew] at hzq
            rcases hL.adj_zero_or hzq with rfl | ⟨h1, rfl⟩
            · exact absurd hqM hvM
            · congr 1; omega
          | succ r =>
            have hrew : L[L.length - 2] = L[r + 1] := by congr 1
            rw [hrew] at hzq
            rcases hL.adj_succ_or (by omega) (by omega) hzq with rfl | ⟨hn, rfl⟩
            · exfalso
              have hnot_leaf : L[r] ∉ leafEndingWhiteSet L := by
                rintro ⟨m, hm, heq, hpar | hlast⟩
                · have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1)
                    (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, by omega⟩) heq
                  simp at hidx; omega
                · have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1)
                    (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, by omega⟩) heq
                  simp at hidx; omega
              exact hnot_leaf (hM_sub ⟨hqM, List.getElem_mem (by omega)⟩)
            · congr 1; omega
        · have hd2 : 2 ≤ d := by omega
          have hprev : L[L.length - 1 - (d - 2)] ∈ M :=
            ih (d - 2) (by omega) (by omega) (Or.inl (by omega))
          by_contra hnotM
          let idx := L.length - 1 - (d - 1)
          have hidx_lt : idx < L.length := by dsimp [idx]; omega
          have hidx_not_Y : L[idx] ∉ leafEndingWhiteSet L := by
            rintro ⟨m, hm, heq, hpar | hlast⟩
            · have hsame := (List.nodup_iff_injective_getElem.mp hL.2.1)
                (a₁ := ⟨m, hm⟩) (a₂ := ⟨idx, hidx_lt⟩) heq
              simp at hsame; dsimp [idx] at hsame; omega
            · have hsame := (List.nodup_iff_injective_getElem.mp hL.2.1)
                (a₁ := ⟨m, hm⟩) (a₂ := ⟨idx, hidx_lt⟩) heq
              simp at hsame; dsimp [idx] at hsame; omega
          have hidx_not_M : L[idx] ∉ M := fun hm ↦
            hidx_not_Y (hM_sub ⟨hm, List.getElem_mem hidx_lt⟩)
          have hadj_prev : T.Adj L[idx] L[L.length - 1 - (d - 2)] := by
            have hadj := hL.2.2.2.2.1 idx (by dsimp [idx]; omega)
            have heq_idx : idx + 1 = L.length - 1 - (d - 2) := by dsimp [idx]; omega
            simpa [heq_idx] using hadj
          refine hM.2 L[idx] hidx_not_M ⟨L[L.length - 1 - (d - 2)], ⟨hadj_prev, hprev⟩,
            fun q ⟨hzq, hqM⟩ ↦ ?_⟩
          have hrew : L[idx] = L[(L.length - 1 - d) + 1] := by congr 1; dsimp [idx]; omega
          rw [hrew] at hzq
          rcases hL.adj_succ_or (by omega) (by omega) hzq with rfl | ⟨hn, rfl⟩
          · exact absurd hqM hnotM
          · congr 1; omega
  rintro _ ⟨m, hm, rfl, hpar | hlast⟩
  · have h := hback (L.length - 1 - m) (by omega) (Or.inl (by omega))
    have heq : L[L.length - 1 - (L.length - 1 - m)]'(by omega) = L[m] := by congr 1; omega
    exact heq ▸ h
  · have heq : L[L.length - 1]'(by have := hL.1; omega) = L[m] := by congr 1; omega
    exact heq ▸ hlast_M

/-- Swapping a single-vertex leg `L i₀` out of a minimal fort `W'` of `T.induce U` (when
`v ∉ W'`) for the leaf-ending white set `leafEndingWhiteSet (L i₁)` on another leg `L i₁`. -/
lemma isMinimalFort_swap_len1_leg {T : SimpleGraph V}
    (hT : T.IsTree) {v : V} {k : ℕ} {L : Fin k → List V} {R : Set V}
    (hLinj : Function.Injective L) (hL : ∀ i, IsPendentPath T v (L i))
    (hR : R = insert v (⋃ i, {x | x ∈ L i}))
    (hno_edge : ∀ i, ∀ x ∈ L i, ∀ y ∈ Set.univ \ R, ¬ T.Adj x y)
    {i₀ i₁ : Fin k} (hi01 : i₁ ≠ i₀) (hl0 : (L i₀).length = 1) :
    let U : Set V := (⋃ (i : Fin k) (_ : i ≠ i₀), {x | x ∈ L i})ᶜ
    ∀ (W' : Set U), IsMinimalFort (T.induce U) W' →
      let vU : U := ⟨v, fun hv ↦ by
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
        obtain ⟨i, _, hvi⟩ := hv; exact (hL i).2.2.1 hvi⟩
      let x₀U : U := ⟨(L i₀)[0]'(hL i₀).1, fun hx ↦ by
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx
        obtain ⟨i, hne, hxi⟩ := hx
        exact Set.disjoint_left.mp ((hL i).disjoint_of_ne hT (hL i₀)
          (fun h ↦ hne (hLinj h))) hxi (List.getElem_mem _)⟩
      vU ∉ W' → x₀U ∈ W' →
      IsMinimalFort T ((Subtype.val '' (W' \ {x₀U})) ∪ leafEndingWhiteSet (L i₁)) := by
  classical
  intro U W' hW' vU x₀U hvU_not hx₀W'
  set W : Set V := (Subtype.val '' (W' \ {x₀U})) ∪ leafEndingWhiteSet (L i₁)
  have hdisj_legs : ∀ {i j : Fin k}, i ≠ j → Disjoint {x | x ∈ L i} {x | x ∈ L j} := fun hij ↦
    (hL _).disjoint_of_ne hT (hL _) (fun h ↦ hij (hLinj h))
  have hno_cross : ∀ (i : Fin k) (hi : i ≠ i₀), ∀ x ∈ L i, ∀ y ∈ U, T.Adj x y → y = v :=
    fun _ hi _ hxL _ hyU hxy ↦ starComplement_no_cross_adj hT hLinj hL hR hno_edge i₀ hi hxL hyU hxy
  have hx0_leaf : T.IsLeaf x₀U.1 := by
    have hidx : (L i₀).length - 1 = 0 := by omega
    have hlf := (hL i₀).isLeaf_last; simp only [hidx] at hlf; exact hlf
  have hY_sub : leafEndingWhiteSet (L i₁) ⊆ {x | x ∈ L i₁} := leafEndingWhiteSet_subset_mem
  have hY_disj_U : Disjoint (leafEndingWhiteSet (L i₁)) U :=
    Set.disjoint_left.mpr fun _ hyY hyU ↦
      hyU (Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨hi01, hY_sub hyY⟩⟩)
  have hfort : IsFort T W := by
    refine ⟨⟨(L i₁)[0]'(hL i₁).1, Or.inr (mem_leafEndingWhiteSet_zero (hL i₁).1)⟩,
      fun x hxW ⟨z, ⟨hxz, hzW⟩, huniq⟩ ↦ ?_⟩
    by_cases hx_x0 : x = x₀U.1
    · subst hx_x0
      have hzv : z = v := hx0_leaf.eq_of_adj hxz (hL i₀).2.2.2.1.symm
      subst hzv
      rcases hzW with ⟨u, huW', hu_eq⟩ | hyY
      · have huv : u = vU := Subtype.ext hu_eq
        exact hvU_not (huv ▸ huW'.1)
      · exact (hL i₁).2.2.1 (hY_sub hyY)
    · by_cases hxU : x ∈ U
      · have hx_not_W' : (⟨x, hxU⟩ : U) ∉ W' := fun hm ↦
          hxW (Or.inl ⟨⟨x, hxU⟩, ⟨hm, fun h ↦ hx_x0 (congrArg Subtype.val h)⟩, rfl⟩)
        by_cases hxv : x = v
        · have hz_eq_y : z = (L i₁)[0]'(hL i₁).1 :=
            (huniq _ ⟨hxv ▸ (hL i₁).2.2.2.1, Or.inr (mem_leafEndingWhiteSet_zero (hL i₁).1)⟩).symm
          exact hW'.1.2 vU hvU_not ⟨x₀U, ⟨(hL i₀).2.2.2.1, hx₀W'⟩, fun w' ⟨hvw', hw'W'⟩ ↦ by
            by_contra hw'_ne
            have hw'_eq := huniq w'.1 ⟨hxv ▸ hvw', Or.inl ⟨w', ⟨hw'W', hw'_ne⟩, rfl⟩⟩
            have hy_mem : w'.1 ∈ leafEndingWhiteSet (L i₁) :=
              hw'_eq ▸ hz_eq_y ▸ mem_leafEndingWhiteSet_zero (hL i₁).1
            exact Set.disjoint_left.mp hY_disj_U hy_mem w'.2⟩
        · have hzU : z ∈ U := by
            rcases hzW with ⟨u, _, rfl⟩ | hyY
            · exact u.2
            · exact absurd (hno_cross i₁ hi01 z (hY_sub hyY) x hxU hxz.symm) hxv
          have hzW' : (⟨z, hzU⟩ : U) ∈ W' := by
            rcases hzW with ⟨u, huW', hu_eq⟩ | hyY
            · have huz : u = ⟨z, hzU⟩ := Subtype.ext hu_eq
              exact huz ▸ huW'.1
            · exact absurd hyY (Set.disjoint_right.mp hY_disj_U hzU)
          refine hW'.1.2 ⟨x, hxU⟩ hx_not_W' ⟨⟨z, hzU⟩, ⟨hxz, hzW'⟩, fun w' ⟨hxw', hw'W'⟩ ↦ ?_⟩
          have hw'_ne_x0 : w' ≠ x₀U := fun h ↦
            hxv (hx0_leaf.eq_of_adj (h ▸ hxw').symm (hL i₀).2.2.2.1.symm)
          exact Subtype.ext (huniq w'.1 ⟨hxw', Or.inl ⟨w', ⟨hw'W', hw'_ne_x0⟩, rfl⟩⟩)
      · simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hxU
        obtain ⟨i, hi, hxi⟩ := hxU
        by_cases hii1 : i = i₁
        · subst hii1
          obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ :=
            isFort_leafEndingWhiteSet_step (hL i) Set.subset_union_right hxW hxi
          exact hw12 ((huniq w₁ ⟨hxw1, hw1⟩).trans (huniq w₂ ⟨hxw2, hw2⟩).symm)
        · have hz_in_Li : z ∈ L i := by
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxi
            cases m with
            | zero =>
              rcases (hL i).adj_zero_or hxz with rfl | ⟨h1, rfl⟩
              · rcases hzW with ⟨u, huW', hu_eq⟩ | hyY
                · have huv : u = vU := Subtype.ext hu_eq
                  exact absurd (huv ▸ huW'.1) hvU_not
                · exact absurd (hY_sub hyY) (hL i₁).2.2.1
              · exact List.getElem_mem h1
            | succ m =>
              rcases (hL i).adj_succ_or (by omega) hm hxz with rfl | ⟨hn, rfl⟩
              · exact List.getElem_mem (by omega)
              · exact List.getElem_mem hn
          rcases hzW with ⟨u, _, rfl⟩ | hyY
          · exact u.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hz_in_Li⟩⟩)
          · exact Set.disjoint_left.mp (hdisj_legs hii1) hz_in_Li (hY_sub hyY)
  refine ⟨hfort, fun M hM hMfort ↦ hM.not_subset ?_⟩
  by_cases hMY : (M ∩ leafEndingWhiteSet (L i₁)).Nonempty
  · obtain ⟨y₀, hy₀M, hy₀Y⟩ := hMY
    have hv_not_M : v ∉ M := fun hvM ↦ by
      rcases hM.subset hvM with ⟨u, huW', hu_eq⟩ | hvY
      · have huv : u = vU := Subtype.ext hu_eq
        exact hvU_not (huv ▸ huW'.1)
      · exact (hL i₁).2.2.1 (hY_sub hvY)
    have hM_sub_Y : M ∩ {z | z ∈ L i₁} ⊆ leafEndingWhiteSet (L i₁) := by
      intro z ⟨hzM, hzL⟩
      rcases hM.subset hzM with ⟨u, _, rfl⟩ | hzY
      · exact absurd (Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨hi01, hzL⟩⟩) u.2
      · exact hzY
    have hY_in_M : leafEndingWhiteSet (L i₁) ⊆ M :=
      leafEndingWhiteSet_pull_and_push (hL i₁) hMfort hv_not_M hM_sub_Y ⟨y₀, hy₀M, hy₀Y⟩
    let M' : Set U := insert x₀U {u : U | u.1 ∈ M}
    have hM'_sub : M' ⊆ W' := by
      rintro u (rfl | huM)
      · exact hx₀W'
      · rcases hM.subset huM with ⟨w', hw'W', hw'_eq⟩ | huY
        · have hwu : w' = u := Subtype.ext hw'_eq
          exact hwu ▸ hw'W'.1
        · exact absurd u.2 (Set.disjoint_left.mp hY_disj_U huY)
    have hM'_fort : IsFort (T.induce U) M' := by
      refine ⟨⟨x₀U, Or.inl rfl⟩, fun a haM' ⟨w', ⟨haw', hw'M'⟩, huniq'⟩ ↦ ?_⟩
      have ha_not_M : a.1 ∉ M := fun h ↦ haM' (Or.inr h)
      by_cases hav : a.1 = v
      · have hy0_M : (L i₁)[0]'(hL i₁).1 ∈ M :=
          hY_in_M ⟨0, (hL i₁).1, rfl, Or.inl rfl⟩
        have havU : a = vU := Subtype.ext hav
        refine hMfort.2 v (hav ▸ ha_not_M) ⟨(L i₁)[0]'(hL i₁).1,
          ⟨(hL i₁).2.2.2.1, hy0_M⟩, fun q ⟨hvq, hqM⟩ ↦ ?_⟩
        by_cases hqU : q ∈ U
        · have hq_eq_w' : (⟨q, hqU⟩ : U) = w' :=
            huniq' ⟨q, hqU⟩ ⟨havU.symm ▸ hvq, Or.inr hqM⟩
          have hx0_adj : (T.induce U).Adj a x₀U := havU.symm ▸ (hL i₀).2.2.2.1
          have hw'_eq_x0 : w' = x₀U := (huniq' x₀U ⟨hx0_adj, Or.inl rfl⟩).symm
          rcases hM.subset hqM with ⟨u, huW', hu_eq⟩ | hqY
          · have hu_eq_x0 : u = x₀U := (Subtype.ext (hu_eq.trans
              (congrArg Subtype.val (hq_eq_w'.trans hw'_eq_x0))))
            exact absurd hu_eq_x0 huW'.2
          · exact absurd hqU (Set.disjoint_left.mp hY_disj_U hqY)
        · rcases hM.subset hqM with ⟨u, _, rfl⟩ | hqY
          · exact absurd u.2 hqU
          · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (hY_sub hqY)
            cases m with
            | zero => rfl
            | succ m =>
              have d1 := (hL i₁).dist_eq hT hm
              have d2 := dist_eq_length_of_isPath hT (isPath_cons_nil hvq)
              rw [d1] at d2; simp at d2
      · have hw'_ne_x0 : w' ≠ x₀U := fun h ↦
          hav (hx0_leaf.eq_of_adj (h ▸ haw').symm (hL i₀).2.2.2.1.symm)
        have hw'_mem_M : w'.1 ∈ M := hw'M'.resolve_left hw'_ne_x0
        refine hMfort.2 a.1 ha_not_M ⟨w'.1, ⟨haw', hw'_mem_M⟩, fun q ⟨haq, hqM⟩ ↦ ?_⟩
        rcases hM.subset hqM with ⟨u, _, rfl⟩ | hqY
        · exact congrArg Subtype.val (huniq' u ⟨haq, Or.inr hqM⟩)
        · exact absurd (hno_cross i₁ hi01 q (hY_sub hqY) a.1 a.2 haq.symm) hav
    have hM'_eq : M' = W' := hW'.eq_of_isFort_subset hM'_fort hM'_sub
    intro x hxW
    rcases hxW with ⟨u, ⟨huW', hu_ne⟩, rfl⟩ | hxY
    · have huM' : u ∈ M' := hM'_eq ▸ huW'
      exact huM'.resolve_left hu_ne
    · exact hY_in_M hxY
  · rw [Set.not_nonempty_iff_eq_empty] at hMY
    have hM_sub_U : M ⊆ U := fun x hxM ↦ by
      rcases hM.subset hxM with ⟨u, _, rfl⟩ | hxY
      · exact u.2
      · exact absurd ⟨hxM, hxY⟩ (Set.eq_empty_iff_forall_notMem.mp hMY x)
    let M' : Set U := {u : U | u.1 ∈ M}
    have hM'_fort : IsFort (T.induce U) M' := by
      obtain ⟨z₀, hz₀M⟩ := hMfort.nonempty
      refine ⟨⟨⟨z₀, hM_sub_U hz₀M⟩, hz₀M⟩, fun a haM' ⟨w', ⟨haw', hw'M'⟩, huniq'⟩ ↦ ?_⟩
      refine hMfort.2 a.1 haM' ⟨w'.1, ⟨haw', hw'M'⟩, fun q ⟨haq, hqM⟩ ↦ ?_⟩
      exact congrArg Subtype.val (huniq' ⟨q, hM_sub_U hqM⟩ ⟨haq, hqM⟩)
    have hM'_eq : M' = W' :=
      hW'.eq_of_isFort_subset hM'_fort (fun u huM' ↦ by
        rcases hM.subset huM' with ⟨w', hw'W', hw'_eq⟩ | huY
        · have hwu : w' = u := Subtype.ext hw'_eq
          exact hwu ▸ hw'W'.1
        · exact absurd ⟨huM', huY⟩ (Set.eq_empty_iff_forall_notMem.mp hMY u.1))
    have hx0_in_M' : x₀U ∈ M' := hM'_eq ▸ hx₀W'
    rcases hM.subset hx0_in_M' with ⟨w', hw'W', hw'_eq⟩ | hx0Y
    · have hwx0 : w' = x₀U := Subtype.ext hw'_eq
      exact absurd hwx0 hw'W'.2
    · exact absurd hx0Y (Set.disjoint_right.mp hY_disj_U x₀U.2)

/-- Structural invariants of the induced subgraph `T.induce U` obtained by deleting all legs
`L i` (`i ≠ i₀`) of a pendent generalized star `R`. -/
lemma induce_isPendentGenStar_props [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v : V} {k : ℕ} {L : Fin k → List V} {R : Set V}
    (hk2 : 2 ≤ k) (hv_hd : IsHighDegree T v) (hLinj : Function.Injective L)
    (hL : ∀ i, IsPendentPath T v (L i)) (hR : R = insert v (⋃ i, {x | x ∈ L i}))
    (hne_out : (Set.univ \ R).Nonempty)
    (hconn_out : ∀ a ∈ Set.univ \ R, ∀ b ∈ Set.univ \ R, ∃ p : T.Walk a b, v ∉ p.support)
    (hno_edge : ∀ i, ∀ x ∈ L i, ∀ y ∈ Set.univ \ R, ¬ T.Adj x y)
    (hndp : ∀ z, ¬ HasDoublePendant T z) (i₀ : Fin k) :
    let U : Set V := (⋃ (i : Fin k) (_ : i ≠ i₀), {x | x ∈ L i})ᶜ
    (T.induce U).IsTree ∧
    Nat.card U < Nat.card V ∧
    (∀ z, ¬ HasDoublePendant (T.induce U) z) ∧
    (∀ x : U, IsHighDegree (T.induce U) x ↔ x.1 ≠ v ∧ IsHighDegree T x.1) ∧
    {x : U | IsHighDegree (T.induce U) x}.ncard + 1 = {x : V | IsHighDegree T x}.ncard := by
  classical
  intro U
  have hU_cases : ∀ x : V, x ∈ U ↔ x = v ∨ x ∈ L i₀ ∨ x ∈ Set.univ \ R :=
    mem_starComplement_iff hT hLinj hL hR i₀
  have hvU : v ∈ U := (hU_cases v).mpr (Or.inl rfl)
  have hleg_in_U : ∀ x ∈ L i₀, x ∈ U := fun x hx ↦ (hU_cases x).mpr (Or.inr (Or.inl hx))
  have hout_in_U : ∀ x ∈ Set.univ \ R, x ∈ U := fun x hx ↦ (hU_cases x).mpr (Or.inr (Or.inr hx))
  have hno_cross : ∀ (i : Fin k) (hi : i ≠ i₀), ∀ x ∈ L i, ∀ y ∈ U, T.Adj x y → y = v :=
    fun _ hi _ hxL _ hyU hxy ↦ starComplement_no_cross_adj hT hLinj hL hR hno_edge i₀ hi hxL hyU hxy
  have hconv : ∀ a b, a ∈ U → b ∈ U → ∀ p : T.Walk a b, p.IsPath → ∀ x ∈ p.support, x ∈ U := by
    intro a b ha hb p hp x hx
    by_contra hx_not_U
    simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hx_not_U
    obtain ⟨i, hi, hxi⟩ := hx_not_U
    have hx_ne_a : x ≠ a := fun h ↦ ha (h ▸ Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi⟩⟩)
    have hx_ne_b : x ≠ b := fun h ↦ hb (h ▸ Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi⟩⟩)
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxi
    have hv_in_walk : ∀ {x : V} (r : T.Walk (L i)[m] x), r.IsPath → x ∉ L i → v ∈ r.support := by
      suffices hgen : ∀ {u x : V} (r : T.Walk u x), r.IsPath → x ∉ L i →
          ∀ (m : ℕ) (hm : m < (L i).length), u = (L i)[m] → v ∈ r.support from
        fun {x} r hr hx_not ↦ hgen r hr hx_not m hm rfl
      intro u x r; induction r with
      | nil => intro _ hx_not m hm hu; exact absurd (hu ▸ List.getElem_mem hm) hx_not
      | @cons u y z hadj r' ih =>
        intro hr hx_not m hm hu; subst hu
        rw [Walk.cons_isPath_iff] at hr
        cases m with
        | zero =>
          rcases (hL i).adj_zero_or hadj with rfl | ⟨h1, rfl⟩
          · exact List.mem_cons_of_mem _ r'.start_mem_support
          · exact List.mem_cons_of_mem _ (ih hr.1 hx_not 1 h1 rfl)
        | succ m =>
          rcases (hL i).adj_succ_or (by omega) hm hadj with rfl | ⟨hn, rfl⟩
          · exact List.mem_cons_of_mem _ (ih hr.1 hx_not m (by omega) rfl)
          · exact List.mem_cons_of_mem _ (ih hr.1 hx_not (m + 2) hn rfl)
    have ha_not_L : a ∉ L i := fun haL ↦ ha (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, haL⟩⟩)
    have hb_not_L : b ∉ L i := fun hbL ↦ hb (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hbL⟩⟩)
    have hv_in_take : v ∈ (p.takeUntil (L i)[m] hx).support := by
      have := hv_in_walk (p.takeUntil (L i)[m] hx).reverse (hp.takeUntil hx).reverse ha_not_L
      simpa using this
    have hv_in_drop : v ∈ (p.dropUntil (L i)[m] hx).support :=
      hv_in_walk (p.dropUntil (L i)[m] hx) (hp.dropUntil hx) hb_not_L
    have hnod := hp.support_nodup
    rw [← Walk.take_spec p hx, Walk.support_append] at hnod
    have hv_tail : v ∈ (p.dropUntil (L i)[m] hx).support.tail := by
      generalize hq : p.dropUntil (L i)[m] hx = qd at hv_in_drop
      cases qd with
      | nil =>
        have hlen0 : (p.dropUntil (L i)[m] hx).length = 0 := by rw [hq]; rfl
        exact absurd (Walk.eq_of_length_eq_zero hlen0) hx_ne_b
      | @cons _ c _ hadj q₂ =>
        rw [Walk.support_cons, List.mem_cons] at hv_in_drop
        rw [Walk.support_cons, List.tail_cons]
        exact hv_in_drop.resolve_left (fun h ↦ (hL i).2.2.1 (h ▸ List.getElem_mem hm))
    exact (List.nodup_append.mp hnod).2.2 v hv_in_take v hv_tail rfl
  have hTreeU : (T.induce U).IsTree := by
    have : Nonempty U := ⟨⟨v, hvU⟩⟩
    refine ⟨⟨fun a b ↦ ?_⟩, fun {a} c hc ↦ hT.isAcyclic
      (c.map (Embedding.induce (G := T) U).toHom) (hc.map (Embedding.induce (G := T) U).injective)⟩
    obtain ⟨q, hq⟩ := (hT.existsUnique_path a.1 b.1).exists
    have lift : ∀ {x y : V} (w : T.Walk x y), (∀ z ∈ w.support, z ∈ U) →
        ∃ (hx : x ∈ U) (hy : y ∈ U), Nonempty ((T.induce U).Walk ⟨x, hx⟩ ⟨y, hy⟩) := by
      intro x y w; induction w with
      | @nil u => intro h; exact ⟨h u (by simp), h u (by simp), ⟨.nil⟩⟩
      | @cons u v w hadj w' ih =>
        intro h
        obtain ⟨hv, hw, ⟨wU⟩⟩ := ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
        exact ⟨h u (by simp), hw,
          ⟨.cons (show (T.induce U).Adj ⟨u, h u (by simp)⟩ ⟨_, hv⟩ from hadj) wU⟩⟩
    obtain ⟨_, _, ⟨qU⟩⟩ := lift q (hconv a.1 b.1 a.2 b.2 q hq)
    exact ⟨qU⟩
  obtain ⟨w₀, hw₀_out, hvw₀, hw₀_uniq⟩ :=
    exists_unique_outside_nbr_of_isPendentGenStar hT hL hR hne_out hconn_out
  have hv_nbrs_U : ∀ y : U, (T.induce U).Adj ⟨v, hvU⟩ y →
      y.1 = w₀ ∨ y.1 = (L i₀)[0]'(hL i₀).1 := by
    intro y hvy
    rcases (hU_cases y.1).mp y.2 with hyv | hy0 | hy_out
    · exact absurd (Subtype.ext hyv.symm) ((T.induce U).ne_of_adj hvy)
    · obtain ⟨m, hm, heq⟩ := List.getElem_of_mem hy0
      cases m with
      | zero => exact Or.inr heq.symm
      | succ m =>
        have d1 := (hL i₀).dist_eq hT hm
        have hvy' : T.Adj v y.1 := hvy
        have d2 := dist_eq_length_of_isPath hT (p := Walk.cons hvy' Walk.nil) (isPath_cons_nil hvy')
        simp only [Walk.length_cons, Walk.length_nil] at d2
        rw [← heq, d1] at d2; omega
    · exact Or.inl (hw₀_uniq y.1 hy_out hvy)
  have hhd_iff : ∀ x : U, IsHighDegree (T.induce U) x ↔ x.1 ≠ v ∧ IsHighDegree T x.1 := by
    intro x
    refine ⟨fun ⟨a, b, c, hab, hac, hbc, hxa, hxb, hxc⟩ ↦ ?_,
      fun ⟨hxv, a, b, c, hab, hac, hbc, hxa, hxb, hxc⟩ ↦ ?_⟩
    · have hxv : x.1 ≠ v := by
        rintro rfl
        rcases hv_nbrs_U a hxa with ha | ha <;>
        rcases hv_nbrs_U b hxb with hb | hb <;>
        rcases hv_nbrs_U c hxc with hc | hc <;>
        first
          | exact hab (Subtype.ext (ha.trans hb.symm))
          | exact hac (Subtype.ext (ha.trans hc.symm))
          | exact hbc (Subtype.ext (hb.trans hc.symm))
      exact ⟨hxv, a.1, b.1, c.1, Subtype.coe_ne_coe.mpr hab, Subtype.coe_ne_coe.mpr hac,
        Subtype.coe_ne_coe.mpr hbc, hxa, hxb, hxc⟩
    · have hinU : ∀ y, T.Adj x.1 y → y ∈ U := fun y hxy ↦ by
        by_contra hy_not_U
        simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hy_not_U
        obtain ⟨i, hi, hyi⟩ := hy_not_U
        exact hxv (hno_cross i hi y hyi x.1 x.2 hxy.symm)
      exact ⟨⟨a, hinU a hxa⟩, ⟨b, hinU b hxb⟩, ⟨c, hinU c hxc⟩,
        fun h ↦ hab (congrArg Subtype.val h), fun h ↦ hac (congrArg Subtype.val h),
        fun h ↦ hbc (congrArg Subtype.val h), hxa, hxb, hxc⟩
  have hleaf_in_T : ∀ x : U, (T.induce U).IsLeaf x → x.1 ≠ v → T.IsLeaf x.1 := by
    intro x ⟨y, hxy, huniq⟩ hxv
    refine ⟨y.1, hxy, fun z hxz ↦ ?_⟩
    have hzU : z ∈ U := by
      by_contra hz_not_U
      simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hz_not_U
      obtain ⟨i, hi, hzi⟩ := hz_not_U
      exact hxv (hno_cross i hi z hzi x.1 x.2 hxz.symm)
    exact congrArg Subtype.val (huniq ⟨z, hzU⟩ hxz)
  have hno_dp_U : ∀ z : U, ¬ HasDoublePendant (T.induce U) z := by
    intro z ⟨a, b, hab, ⟨hza, hla⟩, ⟨hzb, hlb⟩⟩
    by_cases hzv : z.1 = v
    · have ha_ne_v : a.1 ≠ v := fun h ↦
        (T.induce U).ne_of_adj hza (Subtype.ext (h.trans hzv.symm)).symm
      have hb_ne_v : b.1 ≠ v := fun h ↦
        (T.induce U).ne_of_adj hzb (Subtype.ext (h.trans hzv.symm)).symm
      exact hndp v ⟨a.1, b.1, Subtype.coe_ne_coe.mpr hab,
        ⟨hzv ▸ hza, hleaf_in_T a hla ha_ne_v⟩, ⟨hzv ▸ hzb, hleaf_in_T b hlb hb_ne_v⟩⟩
    · have ha_ne_v : a.1 ≠ v := fun h ↦ by
        have hvz_eq : (⟨v, hvU⟩ : U) = a := Subtype.ext h.symm
        rw [← hvz_eq] at hza hla
        have h2 : (T.induce U).Adj ⟨v, hvU⟩ ⟨w₀, hout_in_U w₀ hw₀_out⟩ := hvw₀
        have h3 : (T.induce U).Adj ⟨v, hvU⟩ ⟨(L i₀)[0]'(hL i₀).1,
            hleg_in_U _ (List.getElem_mem (hL i₀).1)⟩ := (hL i₀).2.2.2.1
        have hw₀_eq : (⟨w₀, hout_in_U w₀ hw₀_out⟩ : U) = z := hla.eq_of_adj h2 hza.symm
        have h0_eq : (⟨(L i₀)[0]'(hL i₀).1,
            hleg_in_U _ (List.getElem_mem (hL i₀).1)⟩ : U) = z := hla.eq_of_adj h3 hza.symm
        have heq : w₀ = (L i₀)[0]'(hL i₀).1 :=
          (congrArg Subtype.val hw₀_eq).trans (congrArg Subtype.val h0_eq).symm
        exact hw₀_out.2 (hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i₀,
          heq ▸ List.getElem_mem (hL i₀).1⟩))
      have hb_ne_v : b.1 ≠ v := fun h ↦ by
        have hvz_eq : (⟨v, hvU⟩ : U) = b := Subtype.ext h.symm
        rw [← hvz_eq] at hzb hlb
        have h2 : (T.induce U).Adj ⟨v, hvU⟩ ⟨w₀, hout_in_U w₀ hw₀_out⟩ := hvw₀
        have h3 : (T.induce U).Adj ⟨v, hvU⟩ ⟨(L i₀)[0]'(hL i₀).1,
            hleg_in_U _ (List.getElem_mem (hL i₀).1)⟩ := (hL i₀).2.2.2.1
        have hw₀_eq : (⟨w₀, hout_in_U w₀ hw₀_out⟩ : U) = z := hlb.eq_of_adj h2 hzb.symm
        have h0_eq : (⟨(L i₀)[0]'(hL i₀).1,
            hleg_in_U _ (List.getElem_mem (hL i₀).1)⟩ : U) = z := hlb.eq_of_adj h3 hzb.symm
        have heq : w₀ = (L i₀)[0]'(hL i₀).1 :=
          (congrArg Subtype.val hw₀_eq).trans (congrArg Subtype.val h0_eq).symm
        exact hw₀_out.2 (hR ▸ Or.inr (Set.mem_iUnion.mpr ⟨i₀,
          heq ▸ List.getElem_mem (hL i₀).1⟩))
      exact hndp z.1 ⟨a.1, b.1, Subtype.coe_ne_coe.mpr hab,
        ⟨hza, hleaf_in_T a hla ha_ne_v⟩, ⟨hzb, hleaf_in_T b hlb hb_ne_v⟩⟩
  have hcard_lt : Nat.card U < Nat.card V := by
    have : Fintype V := Fintype.ofFinite V
    have : Fintype U := Fintype.ofFinite U
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card U,
      ← Set.ncard_eq_toFinset_card', ← Set.ncard_univ]
    refine Set.ncard_lt_ncard ⟨fun x _ ↦ Set.mem_univ x, fun hsub ↦ ?_⟩ (Set.toFinite _)
    have hi1 : ∃ i₁ : Fin k, i₁ ≠ i₀ := by
      by_cases h0 : (⟨0, by omega⟩ : Fin k) = i₀
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have := congrArg Fin.val (h.trans h0.symm); dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    obtain ⟨i₁, hi₁⟩ := hi1
    have hmemU : (L i₁)[0]'(hL i₁).1 ∈ U := hsub (Set.mem_univ _)
    exact hmemU (Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨hi₁, List.getElem_mem (hL i₁).1⟩⟩)
  have hhd_ncard :
      {x : U | IsHighDegree (T.induce U) x}.ncard + 1 = {x : V | IsHighDegree T x}.ncard := by
    have himg : Subtype.val '' {x : U | IsHighDegree (T.induce U) x} =
        {x : V | IsHighDegree T x} \ {v} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨?_, fun ⟨hx_hd, hxv⟩ ↦ ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact ((hhd_iff y).mp hy).symm
      · have hxU : x ∈ U := by
          by_contra hx_not_U
          simp only [U, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq] at hx_not_U
          obtain ⟨i, _, hxi⟩ := hx_not_U
          exact (hL i).not_isHighDegree_of_mem hxi hx_hd
        exact ⟨⟨x, hxU⟩, (hhd_iff ⟨x, hxU⟩).mpr ⟨hxv, hx_hd⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv_hd) (Set.toFinite _), Set.ncard_singleton]
    have hpos : 1 ≤ {x : V | IsHighDegree T x}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_hd⟩
    omega
  exact ⟨hTreeU, hcard_lt, hno_dp_U, hhd_iff, hhd_ncard⟩

end NoDoublePendantTrees

end Papers.arxiv_2501_19357
