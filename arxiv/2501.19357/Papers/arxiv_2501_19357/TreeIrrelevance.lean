module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19357.Irrelevant
public import Papers.arxiv_2501_19357.LeafyAndStars

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Leaf-to-Leaf Fort Paths and Star-Removal Irrelevance Preservation

Formalization of Lemma 3.10, Corollary 3.11, and the star-removal irrelevance-preservation bridge
of Bonnie C. Jacob, *Well-failed graphs* (`arXiv:2501.19357v1`), proved under standard Lean axioms:

1. **Leaf-to-leaf fort paths (`lem:leaftoleafcontainingx`)**: `IsFort.exists_leaf_to_leaf_path_mem`,
   showing every vertex `w` in a fort `W` of a finite tree on at least two vertices lies on a
   leaf-to-leaf simple path whose endpoints lie in `W` and every non-`W` vertex on the path is
   flanked on both sides by vertices in `W`.
2. **Minimum fort size outside double pendants (`cor:biggerthantwo`)**:
   `IsMinimalFort.three_le_ncard_of_not_areDoublePendants` for finite trees on at least three
   vertices, together with compiling counterexamples on `pathGraph 1` and `pathGraph 2`.
3. **Star-removal irrelevance preservation (`lem:starremovalirrelevant`)**: `singleStarRemoveSet`,
   `singleStarRemove`, and `isFortIrrelevant_induce_starPieces_of_isFortIrrelevant` (the
   full equivalence on trees and forests is completed in `WellFailedTrees.lean`).

## Source correspondence

`arXiv:2501.19357v1` (`notes_on_well_failed_15.tex`, lines 422–434 and 458–460):
- Lemma 3.10 (`\label{lem:leaftoleafcontainingx}`, lines 422–430):
  `IsFort.exists_leaf_to_leaf_path_mem`.
- Corollary 3.11 (`\label{cor:biggerthantwo}`, lines 432–434):
  `IsMinimalFort.three_le_ncard_of_not_areDoublePendants` (repaired with `3 ≤ Nat.card V`) and
  counterexamples `not_three_le_ncard_pathGraph_{one,two}_erratum`.
- Lemma 3.14 (`\label{lem:starremovalirrelevant}`, lines 458–460):
  `singleStarRemoveSet`, `singleStarRemove`, and
  `isFortIrrelevant_induce_starPieces_of_isFortIrrelevant`.

## Formalization Notes

- **Corollary 3.11 (`\label{cor:biggerthantwo}`, `arXiv:2501.19357v1`,
  `notes_on_well_failed_15.tex`, lines 432–434)**: The statement omits $|V(T)| \ge 3$ (excluding
  $K_1$ and $K_2$): for $T = P_1$ or $T = P_2$, $W = V(T)$ is a minimal fort containing $w = 0$
  which is not part of a double pendant, yet $|W| = 1 < 3$ and $|W| = 2 < 3$, respectively
  (`not_three_le_ncard_pathGraph_one_erratum`, `not_three_le_ncard_pathGraph_two_erratum`).
  Adding `3 ≤ Nat.card V` makes the conclusion `3 ≤ W.ncard` hold for all finite trees
  (`IsMinimalFort.three_le_ncard_of_not_areDoublePendants`).
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

/-! ### 1. Leaf-to-Leaf Fort Paths and Lower Bound Outside Double Pendants -/

section LeafToLeaf

variable {V : Type*}

private noncomputable def buildFortRay (T : SimpleGraph V) (W : Set V) :
    ℕ → V → V → List V
  | 0, _, curr => [curr]
  | n + 1, prev, curr =>
    let _ := Classical.propDecidable
    if h : ∃ u, T.Adj curr u ∧ u ≠ prev then
      let u := Classical.choose h
      if u ∈ W then
        curr :: buildFortRay T W n curr u
      else if hw : ∃ w', w' ∈ W ∧ w' ≠ curr ∧ T.Adj u w' then
        curr :: u :: buildFortRay T W n u (Classical.choose hw)
      else
        [curr]
    else
      [curr]

private lemma buildFortRay_succ_mem {T : SimpleGraph V} (W : Set V) (n : ℕ) (prev curr : V)
    (hex : ∃ u, T.Adj curr u ∧ u ≠ prev) (huW : Classical.choose hex ∈ W) :
    buildFortRay T W (n + 1) prev curr =
      curr :: buildFortRay T W n curr (Classical.choose hex) := by
  classical
  dsimp only [buildFortRay]
  split_ifs
  rfl

private lemma buildFortRay_succ_notMem {T : SimpleGraph V} (W : Set V) (n : ℕ) (prev curr : V)
    (hex : ∃ u, T.Adj curr u ∧ u ≠ prev) (huW : Classical.choose hex ∉ W)
    (hw : ∃ w', w' ∈ W ∧ w' ≠ curr ∧ T.Adj (Classical.choose hex) w') :
    buildFortRay T W (n + 1) prev curr =
      curr :: Classical.choose hex ::
        buildFortRay T W n (Classical.choose hex) (Classical.choose hw) := by
  classical
  dsimp only [buildFortRay]
  split_ifs
  rfl

private lemma buildFortRay_succ_stop {T : SimpleGraph V} (W : Set V) (n : ℕ) (prev curr : V)
    (hex : ¬ ∃ u, T.Adj curr u ∧ u ≠ prev) :
    buildFortRay T W (n + 1) prev curr = [curr] := by
  classical
  dsimp only [buildFortRay]
  split_ifs
  rfl

private lemma getElem_cons_last {α : Type*} (a : α) (xs : List α) (h : 0 < xs.length) :
    (a :: xs)[(a :: xs).length - 1]'(by simp) = xs[xs.length - 1]'(by omega) := by
  have hlen : (a :: xs).length - 1 = (xs.length - 1) + 1 := by simp; omega
  simp only [hlen, List.getElem_cons_succ]

private lemma eq_of_walk_length_zero {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : p.length = 0) : a = b := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

private def IsFortRaySpec (T : SimpleGraph V) (W : Set V) (n : ℕ) (prev curr : V) (R : List V) :
    Prop :=
  ∃ (hR : 0 < R.length), R[0] = curr ∧ R[R.length - 1] ∈ W ∧
    (∀ i (hi : i < R.length), T.dist prev R[i] = i + 1) ∧
    (∀ i (hi : i + 1 < R.length), T.Adj R[i] R[i + 1]) ∧
    (∀ i (hi : i < R.length), R[i] ∉ W →
      ∃ (h1 : 1 ≤ i) (h2 : i + 1 < R.length), R[i - 1] ∈ W ∧ R[i + 1] ∈ W) ∧
    (R.length ≤ n → T.IsLeaf R[R.length - 1])

private lemma buildFortRay_spec {T : SimpleGraph V} (hT : T.IsTree) {W : Set V} (hW : IsFort T W) :
    ∀ (n : ℕ) (prev curr : V), T.Adj prev curr → curr ∈ W →
      IsFortRaySpec T W n prev curr (buildFortRay T W n prev curr) := by
  classical
  intro n; induction n with
  | zero =>
    intro prev curr hadj hcurr
    dsimp only [buildFortRay]
    refine ⟨Nat.zero_lt_one, rfl, hcurr, fun i hi ↦ ?_, fun _ hi ↦ by simp at hi,
      fun i hi hnot ↦ by
        simp only [List.length_singleton] at hi
        have : i = 0 := by omega
        subst this; exact absurd hcurr hnot,
      fun hle ↦ by simp at hle⟩
    cases i with
    | zero => exact dist_eq_length_of_isPath hT (isPath_cons_nil hadj)
    | succ _ => simp at hi
  | succ n ih =>
    intro prev curr hadj hcurr
    by_cases hex : ∃ u, T.Adj curr u ∧ u ≠ prev
    · have hcu : T.Adj curr (Classical.choose hex) := (Classical.choose_spec hex).1
      have huprev : Classical.choose hex ≠ prev := (Classical.choose_spec hex).2
      have hdist_u : T.dist prev (Classical.choose hex) = 2 := by
        have hp : (Walk.cons hadj (Walk.cons hcu Walk.nil)).IsPath :=
          (isPath_cons_nil hcu).cons (by simp [T.ne_of_adj hadj, Ne.symm huprev])
        simpa using dist_eq_length_of_isPath hT hp
      by_cases huW : Classical.choose hex ∈ W
      · rw [buildFortRay_succ_mem W n prev curr hex huW]
        generalize Classical.choose hex = u at *
        obtain ⟨hlen', h0', hlast', hdist', hadj', hflank', hleaf'⟩ := ih curr u hcu huW
        refine ⟨by simp, rfl, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi hnot ↦ ?_, fun hle ↦ ?_⟩
        · rw [getElem_cons_last curr _ hlen']; exact hlast'
        · cases i with
          | zero => exact dist_eq_length_of_isPath hT (isPath_cons_nil hadj)
          | succ j =>
            have hj : j < (buildFortRay T W n curr u).length := by simpa using hi
            have h0_adj : T.Adj curr (buildFortRay T W n curr u)[0] := by rw [h0']; exact hcu
            have hex_q : ∀ m (hm : m < (buildFortRay T W n curr u).length),
                ∃ q : T.Walk curr (buildFortRay T W n curr u)[m],
                  q.IsPath ∧ q.length = m + 1 ∧ prev ∉ q.support := by
              intro m; induction m with
              | zero =>
                intro hm
                refine ⟨Walk.cons h0_adj Walk.nil, isPath_cons_nil h0_adj, rfl, ?_⟩
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false, h0']
                push Not
                exact ⟨T.ne_of_adj hadj, huprev.symm⟩
              | succ m ihm =>
                intro hm
                obtain ⟨q, hq_path, hq_len, hprev_q⟩ := ihm (by omega)
                have hnot_m1 : (buildFortRay T W n curr u)[m + 1] ∉ q.support := fun hmem ↦ by
                  have hd1 := T.dist_le (q.takeUntil _ hmem)
                  have hd2 := (Walk.length_takeUntil_le_length q hmem).trans hq_len.le
                  have hd3 := hdist' (m + 1) hm
                  omega
                have hprev_ne : prev ≠ (buildFortRay T W n curr u)[m + 1] := fun heq ↦ by
                  have hd1 := dist_eq_length_of_isPath hT (isPath_cons_nil hadj.symm)
                  have hd2 := hdist' (m + 1) hm
                  rw [← heq] at hd2
                  simp only [Walk.length_cons, Walk.length_nil] at hd1
                  omega
                refine ⟨q.concat (hadj' m hm), hq_path.concat hnot_m1 (hadj' m hm),
                  by simp [hq_len], ?_⟩
                rw [Walk.support_concat, List.mem_append, List.mem_singleton]
                push Not
                exact ⟨hprev_q, hprev_ne⟩
            obtain ⟨q, hq_path, hq_len, hprev_not⟩ := hex_q j hj
            have h2 := dist_eq_length_of_isPath hT (p := Walk.cons hadj q) (hq_path.cons hprev_not)
            simp only [List.getElem_cons_succ, Walk.length_cons, hq_len] at h2 ⊢; omega
        · cases i with
          | zero => simp [h0', hcu]
          | succ j => simpa using hadj' j (by simpa using hi)
        · cases i with
          | zero => exact absurd hcurr hnot
          | succ j =>
            simp only [List.getElem_cons_succ] at hnot
            obtain ⟨hj1, hj2, hprevW, hnextW⟩ := hflank' j (by simpa using hi) hnot
            refine ⟨by omega, by simp; omega, ?_, ?_⟩
            · have hidx : j + 1 - 1 = (j - 1) + 1 := by omega
              simpa [hidx] using hprevW
            · simpa using hnextW
        · rw [getElem_cons_last curr _ hlen']
          exact hleaf' (by simp at hle; omega)
      · have hw : ∃ w', w' ∈ W ∧ w' ≠ curr ∧ T.Adj (Classical.choose hex) w' :=
          hW.exists_ne_adj_mem_of_adj huW hcurr hcu.symm
        rw [buildFortRay_succ_notMem W n prev curr hex huW hw]
        have hw_spec := Classical.choose_spec hw
        generalize hu_eq : Classical.choose hex = u at *
        generalize hw_eq : Classical.choose hw = w' at *
        have hw'W : w' ∈ W := hw_spec.1
        have hw'curr : w' ≠ curr := hw_spec.2.1
        have huw' : T.Adj u w' := hw_spec.2.2
        obtain ⟨hlen', h0', hlast', hdist', hadj', hflank', hleaf'⟩ := ih u w' huw' hw'W
        refine ⟨by simp, rfl, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi hnot ↦ ?_, fun hle ↦ ?_⟩
        · rw [getElem_cons_last curr _ (by simp), getElem_cons_last u _ hlen']; exact hlast'
        · cases i with
          | zero => exact dist_eq_length_of_isPath hT (isPath_cons_nil hadj)
          | succ j =>
            cases j with
            | zero => simpa using hdist_u
            | succ m =>
              simp only [List.length_cons] at hi
              have hm : m < (buildFortRay T W n u w').length := by omega
              have h0_adj : T.Adj u (buildFortRay T W n u w')[0] := by rw [h0']; exact huw'
              have hprev_ne_w' : prev ≠ w' := fun hpw' ↦ by
                have hd1 := T.dist_le (Walk.cons (hpw' ▸ huw').symm Walk.nil)
                simp only [Walk.length_cons, Walk.length_nil] at hd1
                omega
              have hex_q : ∀ k (hk : k < (buildFortRay T W n u w').length),
                  ∃ q : T.Walk u (buildFortRay T W n u w')[k],
                    q.IsPath ∧ q.length = k + 1 ∧ curr ∉ q.support ∧ prev ∉ q.support := by
                intro k; induction k with
                | zero =>
                  intro hk
                  refine ⟨Walk.cons h0_adj Walk.nil, isPath_cons_nil h0_adj, rfl, ?_, ?_⟩
                  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                      or_false, h0']
                    push Not
                    exact ⟨T.ne_of_adj hcu, hw'curr.symm⟩
                  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                      or_false, h0']
                    push Not
                    exact ⟨huprev.symm, hprev_ne_w'⟩
                | succ k ihk =>
                  intro hk
                  obtain ⟨q, hq_path, hq_len, hcurr_q, hprev_q⟩ := ihk (by omega)
                  have hnot_k1 : (buildFortRay T W n u w')[k + 1] ∉ q.support := fun hmem ↦ by
                    have hd1 := T.dist_le (q.takeUntil _ hmem)
                    have hd2 := (Walk.length_takeUntil_le_length q hmem).trans hq_len.le
                    have hd3 := hdist' (k + 1) hk
                    omega
                  have hcurr_ne : curr ≠ (buildFortRay T W n u w')[k + 1] := fun heq ↦ by
                    have hd1 := dist_eq_length_of_isPath hT (isPath_cons_nil hcu.symm)
                    have hd2 := hdist' (k + 1) hk
                    rw [← heq] at hd2
                    simp only [Walk.length_cons, Walk.length_nil] at hd1
                    omega
                  have hprev_ne : prev ≠ (buildFortRay T W n u w')[k + 1] := fun heq ↦ by
                    cases k with
                    | zero =>
                      have hwp_adj : T.Adj w' prev := by
                        have := hadj' 0 hk; rw [h0', ← heq] at this; exact this
                      have hp3 : (Walk.cons huw'.symm
                          (Walk.cons hcu.symm (Walk.cons hadj.symm Walk.nil))).IsPath :=
                        ((isPath_cons_nil hadj.symm).cons (by
                          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                            List.not_mem_nil, or_false]
                          push Not
                          exact ⟨(T.ne_of_adj hcu).symm, huprev⟩)).cons (by
                          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                            List.not_mem_nil, or_false]
                          push Not
                          exact ⟨(T.ne_of_adj huw').symm, hw'curr, hprev_ne_w'.symm⟩)
                      have hd3 := dist_eq_length_of_isPath hT hp3
                      have hd1 := T.dist_le (Walk.cons hwp_adj Walk.nil)
                      simp only [Walk.length_cons, Walk.length_nil] at hd3 hd1
                      omega
                    | succ k' =>
                      have hd1 := T.dist_le (Walk.cons hcu.symm (Walk.cons hadj.symm Walk.nil))
                      have hd2 := hdist' (k' + 2) hk
                      rw [← heq] at hd2
                      simp only [Walk.length_cons, Walk.length_nil] at hd1
                      omega
                  refine ⟨q.concat (hadj' k hk), hq_path.concat hnot_k1 (hadj' k hk),
                    by simp [hq_len], ?_, ?_⟩
                  · rw [Walk.support_concat, List.mem_append, List.mem_singleton]
                    push Not
                    exact ⟨hcurr_q, hcurr_ne⟩
                  · rw [Walk.support_concat, List.mem_append, List.mem_singleton]
                    push Not
                    exact ⟨hprev_q, hprev_ne⟩
              obtain ⟨q, hq_path, hq_len, hcurr_not, hprev_not⟩ := hex_q m hm
              have hprev_not2 : prev ∉ (Walk.cons hcu q).support := by
                simp [T.ne_of_adj hadj, hprev_not]
              have h2 := dist_eq_length_of_isPath hT (p := Walk.cons hadj (Walk.cons hcu q))
                ((hq_path.cons hcurr_not).cons hprev_not2)
              simp only [List.getElem_cons_succ, Walk.length_cons, hq_len] at h2 ⊢; omega
        · cases i with
          | zero => simp [hcu]
          | succ j =>
            cases j with
            | zero => simp [h0', huw']
            | succ m => simpa using hadj' m (by simpa using hi)
        · cases i with
          | zero => exact absurd hcurr hnot
          | succ j =>
            cases j with
            | zero =>
              refine ⟨by omega, by simp; omega, ?_, ?_⟩
              · simpa using hcurr
              · simpa [h0'] using hw'W
            | succ m =>
              simp only [List.getElem_cons_succ] at hnot
              obtain ⟨hm1, hm2, hprevW, hnextW⟩ := hflank' m (by simpa using hi) hnot
              refine ⟨by omega, by simp; omega, ?_, ?_⟩
              · have hidx : m + 1 + 1 - 1 = (m - 1) + 1 + 1 := by omega
                simpa [hidx] using hprevW
              · simpa using hnextW
        · rw [getElem_cons_last curr _ (by simp), getElem_cons_last u _ hlen']
          exact hleaf' (by simp at hle; omega)
    · rw [buildFortRay_succ_stop W n prev curr hex]
      refine ⟨Nat.zero_lt_one, rfl, hcurr, fun i hi ↦ ?_, fun _ hi ↦ by simp at hi,
        fun i hi hnot ↦ by
          simp only [List.length_singleton] at hi
          have : i = 0 := by omega
          subst this; exact absurd hcurr hnot,
        fun _ ↦ ⟨prev, hadj.symm, fun u hu ↦ by_contra fun hne ↦ hex ⟨u, hu, hne⟩⟩⟩
      cases i with
      | zero => exact dist_eq_length_of_isPath hT (isPath_cons_nil hadj)
      | succ _ => simp at hi

private def walkOfAdjList {G : SimpleGraph V} :
    ∀ (L : List V) (hL : 0 < L.length)
      (_hadj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]),
      G.Walk (L[0]'hL) (L[L.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one))
  | [_], _, _ => Walk.nil
  | _ :: b :: t, _, hadj =>
    Walk.cons (hadj 0 (by simp))
      (walkOfAdjList (b :: t) (by simp) fun i hi ↦ hadj (i + 1) (by simpa using hi))

private lemma support_walkOfAdjList {G : SimpleGraph V} :
    ∀ (L : List V) (hL : 0 < L.length)
      (hadj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]),
      (walkOfAdjList L hL hadj).support = L
  | [_], _, _ => rfl
  | _ :: b :: t, _, hadj => by
    simp only [walkOfAdjList, Walk.support_cons, List.getElem_cons_zero]
    rw [support_walkOfAdjList (b :: t) _ _]

private lemma isPath_walkOfAdjList {G : SimpleGraph V} (L : List V) (hL : 0 < L.length)
    (hnod : L.Nodup) (hadj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) :
    (walkOfAdjList L hL hadj).IsPath :=
  (Walk.isPath_def _).mpr (by rw [support_walkOfAdjList]; exact hnod)

/-- **Lemma 3.10 (`lem:leaftoleafcontainingx`)**: If `W` is a fort in a finite tree `T` with at
least two vertices and `w ∈ W`, then there exist distinct leaves `x₁, x₂ ∈ W` of `T` and a simple
path `p : T.Walk x₁ x₂` passing through `w` such that every vertex `v ∈ p.support` outside `W` is
immediately preceded and succeeded on `p` by vertices in `W`. -/
theorem IsFort.exists_leaf_to_leaf_path_mem [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) {W : Set V} (hW : IsFort T W) {w : V} (hw : w ∈ W) :
    ∃ (x₁ x₂ : V) (p : T.Walk x₁ x₂),
      x₁ ≠ x₂ ∧ T.IsLeaf x₁ ∧ T.IsLeaf x₂ ∧ x₁ ∈ W ∧ x₂ ∈ W ∧
      p.IsPath ∧ w ∈ p.support ∧
      ∀ i (hi : i < p.support.length), p.support[i] ∉ W →
        ∃ (h1 : 1 ≤ i) (h2 : i + 1 < p.support.length),
          p.support[i - 1] ∈ W ∧ p.support[i + 1] ∈ W := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let N := Fintype.card V
  have ray_from_adj : ∀ {prev curr : V} (hadj : T.Adj prev curr) (hcurr : curr ∈ W),
      ∃ (R : List V) (hR : 0 < R.length), R[0] = curr ∧ R.Nodup ∧ prev ∉ R ∧
        T.IsLeaf R[R.length - 1] ∧ R[R.length - 1] ∈ W ∧
        (∀ i (hi : i < R.length), T.dist prev R[i] = i + 1) ∧
        (∀ i (hi : i + 1 < R.length), T.Adj R[i] R[i + 1]) ∧
        (∀ i (hi : i < R.length), R[i] ∉ W →
          ∃ (h1 : 1 ≤ i) (h2 : i + 1 < R.length), R[i - 1] ∈ W ∧ R[i + 1] ∈ W) := by
    intro prev curr hadj hcurr
    obtain ⟨hR, h0, hlast, hdist, hadjR, hflank, hleaf⟩ :=
      buildFortRay_spec hT hW N prev curr hadj hcurr
    have hnod : (buildFortRay T W N prev curr).Nodup := by
      rw [List.nodup_iff_injective_getElem]; intro i j hij
      have h1 := hdist i.1 i.2; have h2 := hdist j.1 j.2; dsimp only at hij
      rw [hij] at h1; ext; omega
    have hlen_le : (buildFortRay T W N prev curr).length ≤ N := hnod.length_le_card
    have hprev_not : prev ∉ buildFortRay T W N prev curr := by
      intro hmem; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      have h1 := hdist i hi; rw [heq, T.dist_self] at h1; omega
    exact ⟨buildFortRay T W N prev curr, hR, h0, hnod, hprev_not, hleaf hlen_le, hlast, hdist,
      hadjR, hflank⟩
  have ray_from_mem : ∀ {w₀ u : V} (hw₀ : w₀ ∈ W) (hwu : T.Adj w₀ u),
      ∃ (R : List V) (hR : 2 ≤ R.length), R[0] = w₀ ∧ R[1] = u ∧ R.Nodup ∧
        T.IsLeaf R[R.length - 1] ∧ R[R.length - 1] ∈ W ∧
        (∀ i (hi : i < R.length), T.dist w₀ R[i] = i) ∧
        (∀ i (hi : i + 1 < R.length), T.Adj R[i] R[i + 1]) ∧
        (∀ i (hi : i < R.length), R[i] ∉ W →
          ∃ (h1 : 1 ≤ i) (h2 : i + 1 < R.length), R[i - 1] ∈ W ∧ R[i + 1] ∈ W) := by
    intro w₀ u hw₀ hwu
    by_cases huW : u ∈ W
    · obtain ⟨R, hR, h0, hnod, hw_not, hleafR, hlastR, hdistR, hadjR, hflankR⟩ :=
        ray_from_adj hwu huW
      refine ⟨w₀ :: R, by simp; omega, rfl, by simp [h0],
        List.nodup_cons.mpr ⟨hw_not, hnod⟩,
        by rw [getElem_cons_last w₀ R hR]; exact hleafR,
        by rw [getElem_cons_last w₀ R hR]; exact hlastR,
        fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi hnot ↦ ?_⟩
      · cases i with
        | zero => simp
        | succ m => simpa using hdistR m (by simpa using hi)
      · cases i with
        | zero => simp [h0, hwu]
        | succ m => simpa using hadjR m (by simpa using hi)
      · cases i with
        | zero => exact absurd hw₀ hnot
        | succ m =>
          simp only [List.getElem_cons_succ] at hnot
          obtain ⟨hm1, hm2, hprevW, hnextW⟩ := hflankR m (by simpa using hi) hnot
          refine ⟨by omega, by simp; omega, ?_, ?_⟩
          · have hidx : m + 1 - 1 = (m - 1) + 1 := by omega
            simpa [hidx] using hprevW
          · simpa using hnextW
    · obtain ⟨w', hw'W, hw'ne, huw'⟩ := hW.exists_ne_adj_mem_of_adj huW hw₀ hwu.symm
      obtain ⟨R, hR, h0, hnod, hu_not, hleafR, hlastR, hdistR, hadjR, hflankR⟩ :=
        ray_from_adj huw' hw'W
      have hw_not_R : w₀ ∉ R := fun hpR ↦ by
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hpR
        have h1 := hdistR k hk
        have h2 := dist_eq_length_of_isPath hT (isPath_cons_nil hwu.symm)
        simp only [Walk.length_cons, Walk.length_nil] at h2
        rw [heq] at h1
        have hk0 : k = 0 := by omega
        subst hk0; exact hw'ne (h0.symm.trans heq)
      have hex_walk_R : ∀ m (hm : m < R.length),
          ∃ r : T.Walk u R[m], r.IsPath ∧ r.length = m + 1 ∧ ∀ z ∈ r.support, z = u ∨ z ∈ R := by
        intro m; induction m with
        | zero =>
          intro hm
          refine ⟨Walk.cons (h0 ▸ huw') Walk.nil, isPath_cons_nil (h0 ▸ huw'), rfl, fun z hz ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (List.getElem_mem hm)
        | succ m ihm =>
          intro hm
          obtain ⟨r, hr, hlen_r, hsupp_r⟩ := ihm (by omega)
          have hnot_m1 : R[m + 1] ∉ r.support := fun hm1 ↦ by
            rcases hsupp_r R[m + 1] hm1 with heq | hmem
            · have := hdistR (m + 1) hm; rw [heq, T.dist_self] at this; omega
            · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
              have hij : j = m + 1 := by
                have d1 := hdistR j hj; have d2 := hdistR (m + 1) hm; rw [heq] at d1; omega
              subst hij
              have hle_m : (r.takeUntil R[m + 1] hm1).length ≤ m + 1 :=
                (Walk.length_takeUntil_le_length r hm1).trans hlen_r.le
              have hd := T.dist_le (r.takeUntil R[m + 1] hm1)
              have d2 := hdistR (m + 1) hm; omega
          refine ⟨r.concat (hadjR m hm), hr.concat hnot_m1 (hadjR m hm), by simp [hlen_r],
            fun z hz ↦ ?_⟩
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hsupp_r z hz
          · exact Or.inr (List.getElem_mem hm)
      refine ⟨w₀ :: u :: R, by simp, rfl, rfl,
        by simp [T.ne_of_adj hwu, hw_not_R, hu_not, hnod],
        by rw [getElem_cons_last w₀ (u :: R) (by simp), getElem_cons_last u R hR]; exact hleafR,
        by rw [getElem_cons_last w₀ (u :: R) (by simp), getElem_cons_last u R hR]; exact hlastR,
        fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi hnot ↦ ?_⟩
      · cases i with
        | zero => simp
        | succ j =>
          cases j with
          | zero => simpa using dist_eq_length_of_isPath hT (isPath_cons_nil hwu)
          | succ m =>
            have hm : m < R.length := by simpa using hi
            obtain ⟨r, hr, hlen_r, hsupp_r⟩ := hex_walk_R m hm
            have hw_not_r : w₀ ∉ r.support := fun hpm ↦
              (hsupp_r w₀ hpm).elim (T.ne_of_adj hwu) hw_not_R
            have h2 := dist_eq_length_of_isPath hT (p := Walk.cons hwu r) (hr.cons hw_not_r)
            simp [hlen_r] at h2 ⊢; omega
      · cases i with
        | zero => simp [hwu]
        | succ j =>
          cases j with
          | zero => simp [h0, huw']
          | succ m => simpa using hadjR m (by simpa using hi)
      · cases i with
        | zero => exact absurd hw₀ hnot
        | succ j =>
          cases j with
          | zero =>
            refine ⟨by omega, by simp; omega, ?_, ?_⟩
            · simpa using hw₀
            · simpa [h0] using hw'W
          | succ m =>
            simp only [List.getElem_cons_succ] at hnot
            obtain ⟨hm1, hm2, hprevW, hnextW⟩ := hflankR m (by simpa using hi) hnot
            refine ⟨by omega, by simp; omega, ?_, ?_⟩
            · have hidx : m + 1 + 1 - 1 = (m - 1) + 1 + 1 := by omega
              simpa [hidx] using hprevW
            · simpa using hnextW
  have finish_list : ∀ (L : List V) (hL : 2 ≤ L.length), L.Nodup →
      T.IsLeaf (L[0]'(by omega)) → T.IsLeaf (L[L.length - 1]'(by omega)) →
      L[0]'(by omega) ∈ W → L[L.length - 1]'(by omega) ∈ W → w ∈ L →
      (∀ i (hi : i + 1 < L.length), T.Adj L[i] L[i + 1]) →
      (∀ i (hi : i < L.length), L[i] ∉ W →
        ∃ (h1 : 1 ≤ i) (h2 : i + 1 < L.length), L[i - 1] ∈ W ∧ L[i + 1] ∈ W) →
      ∃ (x₁ x₂ : V) (p : T.Walk x₁ x₂),
        x₁ ≠ x₂ ∧ T.IsLeaf x₁ ∧ T.IsLeaf x₂ ∧ x₁ ∈ W ∧ x₂ ∈ W ∧
        p.IsPath ∧ w ∈ p.support ∧
        ∀ i (hi : i < p.support.length), p.support[i] ∉ W →
          ∃ (h1 : 1 ≤ i) (h2 : i + 1 < p.support.length),
            p.support[i - 1] ∈ W ∧ p.support[i + 1] ∈ W := by
    intro L hL hnod hl0 hllast hw0 hwlast hmemw hadjL hflankL
    let p := walkOfAdjList L (by omega) hadjL
    have hsupp : p.support = L := support_walkOfAdjList L (by omega) hadjL
    have hne : L[0]'(by omega) ≠ L[L.length - 1]'(by omega) := fun heq ↦ by
      have hidx := (List.nodup_iff_injective_getElem.mp hnod)
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨L.length - 1, by omega⟩) heq
      simp at hidx; omega
    refine ⟨L[0]'(by omega), L[L.length - 1]'(by omega), p, hne, hl0, hllast, hw0, hwlast,
      isPath_walkOfAdjList L (by omega) hnod hadjL, hsupp ▸ hmemw, fun i hi hnot ↦ ?_⟩
    simp only [hsupp] at hi hnot ⊢
    exact hflankL i hi hnot
  by_cases hleaf_w : T.IsLeaf w
  · obtain ⟨u, hwu, huniq_w⟩ := hleaf_w
    obtain ⟨R, hR, h0, _, hnod, hleafR, hlastR, _, hadjR, hflankR⟩ := ray_from_mem hw hwu
    exact finish_list R hR hnod (h0 ▸ ⟨u, hwu, huniq_w⟩) hleafR (h0 ▸ hw) hlastR
      (h0 ▸ List.getElem_mem (by omega)) hadjR hflankR
  · obtain ⟨y, hyw⟩ := exists_ne w
    obtain ⟨u₁, hwu₁, _, _, _⟩ := exists_first_step_of_ne hT hyw
    have hex_u₂ : ∃ u₂, T.Adj w u₂ ∧ u₂ ≠ u₁ := by
      by_contra hno; push Not at hno
      exact hleaf_w ⟨u₁, hwu₁, fun z hz ↦ hno z hz⟩
    obtain ⟨u₂, hwu₂, hu12⟩ := hex_u₂
    obtain ⟨P₁, hP₁, h0₁, h1₁, hnod₁, hleaf₁, hlast₁, hdist₁, hadj₁, hflank₁⟩ :=
      ray_from_mem hw hwu₁
    obtain ⟨P₂, hP₂, h0₂, h1₂, hnod₂, hleaf₂, hlast₂, hdist₂, hadj₂, hflank₂⟩ :=
      ray_from_mem hw hwu₂
    rcases P₁ with _ | ⟨w₁, R₁⟩
    · simp at hP₁
    · rcases P₂ with _ | ⟨w₂, R₂⟩
      · simp at hP₂
      · simp only [List.getElem_cons_zero] at h0₁ h0₂
        subst w₁; subst w₂
        simp only [List.getElem_cons_succ] at h1₁ h1₂
        have hR₁ : 0 < R₁.length := by simp at hP₁; omega
        have hR₂ : 0 < R₂.length := by simp at hP₂; omega
        rw [getElem_cons_last w R₁ hR₁] at hleaf₁ hlast₁
        rw [getElem_cons_last w R₂ hR₂] at hleaf₂ hlast₂
        rw [List.nodup_cons] at hnod₁ hnod₂
        obtain ⟨hw_not₁, hnodR₁⟩ := hnod₁
        obtain ⟨hw_not₂, hnodR₂⟩ := hnod₂
        have hdist₁' : ∀ i (hi : i < R₁.length), T.dist w R₁[i] = i + 1 := fun i hi ↦
          hdist₁ (i + 1) (by simp; omega)
        have hdist₂' : ∀ i (hi : i < R₂.length), T.dist w R₂[i] = i + 1 := fun i hi ↦
          hdist₂ (i + 1) (by simp; omega)
        have hadj₁' : ∀ i (hi : i + 1 < R₁.length), T.Adj R₁[i] R₁[i + 1] := fun i hi ↦
          hadj₁ (i + 1) (by simp; omega)
        have hadj₂' : ∀ i (hi : i + 1 < R₂.length), T.Adj R₂[i] R₂[i + 1] := fun i hi ↦
          hadj₂ (i + 1) (by simp; omega)
        have hdisj_R : List.Disjoint R₁ R₂ := by
          intro x hx₁ hx₂
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx₁
          obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hx₂
          have hij : i = j := by
            have d1 := hdist₁' i hi; have d2 := hdist₂' j hj; rw [heq] at d2; omega
          subst hij; clear hx₁ hx₂
          suffices h0eq : R₁[0]'hR₁ = R₂[0]'hR₂ from
            hu12 (h1₁.symm.trans (h0eq.trans h1₂)).symm
          induction i with
          | zero => exact heq.symm
          | succ m ihm =>
            have hadj_m : T.Adj R₂[m + 1] R₁[m] := heq ▸ (hadj₁' m hi).symm
            obtain ⟨qm, hqm⟩ := hT.connected.exists_walk_length_eq_dist w R₂[m]
            have hpm : qm.IsPath := qm.isPath_of_length_eq_dist hqm
            have hnot_m1 : R₂[m + 1] ∉ qm.support := fun hm1 ↦ by
              have hd1 := T.dist_le (qm.takeUntil R₂[m + 1] hm1)
              have hd2 := Walk.length_takeUntil_le_length qm hm1
              rw [hqm] at hd2
              have d1 := hdist₂' m (by omega); have d2 := hdist₂' (m + 1) hj; omega
            have hp_step : (qm.concat (hadj₂' m hj)).IsPath := hpm.concat hnot_m1 (hadj₂' m hj)
            have hnot_r1 : R₁[m] ∉ (qm.concat (hadj₂' m hj)).support := by
              by_contra hm_in
              rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm_in
              rcases hm_in with hm_in | hr1_eq
              · have htake_eq := Walk.take_spec qm hm_in
                have hlen_sum := congrArg Walk.length htake_eq
                rw [Walk.length_append, hqm] at hlen_sum
                have hd1 := T.dist_le (qm.takeUntil R₁[m] hm_in)
                have d1 := hdist₁' m (by omega); have d2 := hdist₂' m (by omega)
                have hdrop_len : (qm.dropUntil R₁[m] hm_in).length = 0 := by omega
                have hlen0 : ∀ {a b : V} (p_walk : T.Walk a b), p_walk.length = 0 → b = a := by
                  intro a b p_walk hp_len
                  cases p_walk with
                  | nil => rfl
                  | cons _ _ => simp at hp_len
                exact hu12
                  (h1₁.symm.trans ((ihm (by omega) (by omega) (hlen0 _ hdrop_len)).trans h1₂)).symm
              · have d1 := hdist₁' m (by omega); have d2 := hdist₂' (m + 1) hj
                rw [hr1_eq] at d1; omega
            have hp_two : ((qm.concat (hadj₂' m hj)).concat hadj_m).IsPath :=
              hp_step.concat hnot_r1 hadj_m
            have d_two := dist_eq_length_of_isPath hT hp_two
            have d1 := hdist₁' m (by omega); have d2 := hdist₂' m (by omega)
            simp only [Walk.length_concat, hqm, d2] at d_two; omega
        let L := R₁.reverse ++ (w :: R₂)
        have hnod_L : L.Nodup := by
          refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnodR₁,
            List.nodup_cons.mpr ⟨hw_not₂, hnodR₂⟩, fun x hx₁ y hy hxy ↦ ?_⟩
          subst hxy
          rw [List.mem_reverse] at hx₁
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hw_not₁ hx₁
          · exact hdisj_R hx₁ hy'
        have hL_len : L.length = R₁.length + 1 + R₂.length := by simp [L]; omega
        have hget_rev : ∀ i (hi : i < R₁.length), L[i]'(by omega) = R₁[R₁.length - 1 - i] := by
          intro i hi
          rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
        have hget_w : L[R₁.length]'(by omega) = w := by
          rw [List.getElem_append_right (by simp)]; simp
        have hget_r2 : ∀ j (hj : j < R₂.length), L[R₁.length + 1 + j]'(by omega) = R₂[j] := by
          intro j hj
          rw [List.getElem_append_right (by simp; omega)]
          have hidx : R₁.length + 1 + j - R₁.reverse.length = j + 1 := by simp; omega
          simp only [hidx, List.getElem_cons_succ]
        have hL0 : L[0]'(by omega) = R₁[R₁.length - 1] := by simpa using hget_rev 0 hR₁
        have hLlast : L[L.length - 1]'(by omega) = R₂[R₂.length - 1] := by
          have heq : L.length - 1 = R₁.length + 1 + (R₂.length - 1) := by omega
          have h1 : L[L.length - 1]'(by omega) = L[R₁.length + 1 + (R₂.length - 1)]'(by omega) := by
            congr 1
          rw [h1, hget_r2 (R₂.length - 1) (by omega)]
        refine finish_list L (by omega) hnod_L (hL0 ▸ hleaf₁) (hLlast ▸ hleaf₂)
          (hL0 ▸ hlast₁) (hLlast ▸ hlast₂)
          (List.mem_append_right _ (by simp)) (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
        · by_cases hi1 : i + 1 < R₁.length
          · rw [hget_rev i (by omega), hget_rev (i + 1) hi1]
            have hidx : (R₁.length - 1 - (i + 1)) + 1 = R₁.length - 1 - i := by omega
            simpa [hidx] using (hadj₁' (R₁.length - 1 - (i + 1)) (by omega)).symm
          · by_cases hi_eq1 : i + 1 = R₁.length
            · have hi0 : i = R₁.length - 1 := by omega
              have h0 : L[i]'(by omega) = L[R₁.length - 1]'(by omega) := by congr 1
              have h1 : L[i + 1]'(by omega) = L[R₁.length]'(by omega) := by congr 1
              rw [h0, hget_rev (R₁.length - 1) (by omega), h1, hget_w]
              have hsub : R₁.length - 1 - (R₁.length - 1) = 0 := by omega
              simp only [hsub, h1₁]; exact hwu₁.symm
            · by_cases hi_eqw : i = R₁.length
              · subst hi_eqw
                have h1 : L[R₁.length + 1]'(by omega) = L[R₁.length + 1 + 0]'(by omega) := rfl
                rw [hget_w, h1, hget_r2 0 hR₂, h1₂]; exact hwu₂
              · have hj : i - (R₁.length + 1) + 1 < R₂.length := by omega
                have h1 : L[i]'(by omega) =
                    L[R₁.length + 1 + (i - (R₁.length + 1))]'(by omega) := by
                  congr 1; omega
                have h2 : L[i + 1]'(by omega) =
                    L[R₁.length + 1 + (i - (R₁.length + 1) + 1)]'(by omega) := by
                  congr 1; omega
                rw [h1, h2, hget_r2 _ (by omega), hget_r2 _ hj]
                exact hadj₂' _ hj
        · by_cases hi_lt : i < R₁.length
          · rw [hget_rev i hi_lt] at hnot
            let k := R₁.length - i
            have hk_eq : (w :: R₁)[k]'(by simp; omega) = R₁[R₁.length - 1 - i]'(by omega) := by
              have h1' : (w :: R₁)[k]'(by simp; omega) =
                  (w :: R₁)[(R₁.length - 1 - i) + 1]'(by simp; omega) := by congr 1; omega
              exact h1'.trans (List.getElem_cons_succ _ _ _ _)
            obtain ⟨_, hk2, hpW, hnW⟩ := hflank₁ k (by simp; omega) (hk_eq ▸ hnot)
            simp only [List.length_cons] at hk2
            refine ⟨by omega, by omega, ?_, ?_⟩
            · rw [hget_rev (i - 1) (by omega)]
              have h1 : k + 1 = (R₁.length - 1 - (i - 1)) + 1 := by omega
              simpa [h1] using hnW
            · by_cases hi1 : i + 1 < R₁.length
              · rw [hget_rev (i + 1) hi1]
                have h1 : k - 1 = (R₁.length - 1 - (i + 1)) + 1 := by omega
                simpa [h1] using hpW
              · have h1 : L[i + 1]'(by omega) = L[R₁.length]'(by omega) := by congr 1; omega
                have h2 : k - 1 = 0 := by omega
                rw [h1, hget_w]
                simp only [h2, List.getElem_cons_zero] at hpW
                exact hpW
          · by_cases hi_w : i = R₁.length
            · subst hi_w; rw [hget_w] at hnot; exact absurd hw hnot
            · let j := i - R₁.length
              have hj_lt : j - 1 < R₂.length := by omega
              have h1 : L[i]'(by omega) = L[R₁.length + 1 + (j - 1)]'(by omega) := by
                congr 1; omega
              rw [h1, hget_r2 _ hj_lt] at hnot
              have hj_eq : (w :: R₂)[j]'(by simp; omega) = R₂[j - 1]'hj_lt := by
                have h2' : (w :: R₂)[j]'(by simp; omega) =
                    (w :: R₂)[(j - 1) + 1]'(by simp; omega) := by congr 1; omega
                exact h2'.trans (List.getElem_cons_succ _ _ _ _)
              obtain ⟨_, hj2, hpW, hnW⟩ := hflank₂ j (by simp; omega) (hj_eq ▸ hnot)
              simp only [List.length_cons] at hj2
              refine ⟨by omega, by omega, ?_, ?_⟩
              · by_cases hj1 : j = 1
                · have h2 : L[i - 1]'(by omega) = L[R₁.length]'(by omega) := by congr 1; omega
                  have h3 : j - 1 = 0 := by omega
                  rw [h2, hget_w]
                  simp only [h3, List.getElem_cons_zero] at hpW
                  exact hpW
                · have h2 : L[i - 1]'(by omega) =
                      L[R₁.length + 1 + (j - 2)]'(by omega) := by congr 1; omega
                  have hpW_eq : (w :: R₂)[j - 1]'(by simp; omega) = R₂[j - 2]'(by omega) := by
                    have h3' : (w :: R₂)[j - 1]'(by simp; omega) =
                        (w :: R₂)[(j - 2) + 1]'(by simp; omega) := by congr 1; omega
                    exact h3'.trans (List.getElem_cons_succ _ _ _ _)
                  rw [h2, hget_r2 _ (by omega)]
                  exact hpW_eq ▸ hpW
              · have h2 : L[i + 1]'(by omega) = L[R₁.length + 1 + j]'(by omega) := by
                  congr 1; omega
                rw [h2, hget_r2 _ (by omega)]
                exact hnW

private lemma exists_third_of_three_le_card [Finite V] (h3 : 3 ≤ Nat.card V) (a b : V) :
    ∃ c : V, c ≠ a ∧ c ≠ b := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    have := Finset.card_insert_le a {b}; simp at this; omega
  obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hc
  exact ⟨c, hc.1, hc.2⟩

/-- **Corollary 3.11 (`cor:biggerthantwo`, repaired with `3 ≤ Nat.card V`)**: In a finite tree `T`
with at least three vertices, if `W` is a minimal fort of `T` and `w ∈ W` is not part of a double
pendant, then `3 ≤ W.ncard`. -/
theorem IsMinimalFort.three_le_ncard_of_not_areDoublePendants [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard3 : 3 ≤ Nat.card V) {W : Set V} (hW : IsMinimalFort T W)
    {w : V} (hw : w ∈ W) (hndp : ∀ w', ¬ AreDoublePendants T w w') :
    3 ≤ W.ncard := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₁, x₂, p, hx12, hl₁, hl₂, hx₁W, hx₂W, hp, _, _⟩ :=
    @IsFort.exists_leaf_to_leaf_path_mem V _ hnt T hT W hW.1 w hw
  by_contra hlt3
  have hpair_sub : ({x₁, x₂} : Set V) ⊆ W := Set.pair_subset hx₁W hx₂W
  have hpair_ncard : ({x₁, x₂} : Set V).ncard = 2 := Set.ncard_pair hx12
  have hle : W.ncard ≤ ({x₁, x₂} : Set V).ncard := by omega
  have hWeq : W = {x₁, x₂} :=
    (Set.eq_of_subset_of_ncard_le hpair_sub hle (Set.toFinite W)).symm
  have hw_eq : w = x₁ ∨ w = x₂ := by
    have : w ∈ ({x₁, x₂} : Set V) := hWeq ▸ hw
    simpa using this
  cases p with
  | nil => exact hx12 rfl
  | @cons _ u _ hxu q =>
    rw [Walk.cons_isPath_iff] at hp
    cases q with
    | nil =>
      obtain ⟨z, hz1, hz2⟩ := exists_third_of_three_le_card hcard3 x₁ x₂
      obtain ⟨r, hr⟩ := (hT.existsUnique_path x₁ z).exists
      cases r with
      | nil => exact hz1 rfl
      | @cons _ y _ hxy r' =>
        have hyx2 : y = x₂ := hl₁.eq_of_adj hxy hxu
        subst hyx2
        cases r' with
        | nil => exact hz2 rfl
        | @cons _ a _ hua r'' =>
          have hax : a = x₁ := hl₂.eq_of_adj hua hxu.symm
          subst hax
          rw [Walk.cons_isPath_iff] at hr
          exact hr.2 (List.mem_cons_of_mem _ (by simp))
    | @cons _ v _ huv q' =>
      have hu_ne1 : u ≠ x₁ := (T.ne_of_adj hxu).symm
      have hu_ne2 : u ≠ x₂ := fun hux2 ↦
        ((Walk.cons_isPath_iff huv q').mp hp.1).2 (hux2 ▸ Walk.end_mem_support q')
      have hu_not_W : u ∉ W := by rw [hWeq]; simp [hu_ne1, hu_ne2]
      obtain ⟨z, hzW, hzx1, huz⟩ := hW.1.exists_ne_adj_mem_of_adj hu_not_W hx₁W hxu.symm
      have hzx2 : z = x₂ := by
        have : z ∈ ({x₁, x₂} : Set V) := hWeq ▸ hzW
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        exact this.resolve_left hzx1
      have hux2 : T.Adj u x₂ := hzx2 ▸ huz
      have hp2 : (Walk.cons hxu (Walk.cons hux2 Walk.nil)).IsPath :=
        (isPath_cons_nil hux2).cons (by simp [T.ne_of_adj hxu, hx12])
      have hpeq := (hT.existsUnique_path x₁ x₂).unique
        ((Walk.cons_isPath_iff hxu (Walk.cons huv q')).mpr hp) hp2
      have hveq : v = x₂ := by
        have := congrArg (fun w0 ↦ w0.support[2]?) hpeq
        simpa using this
      have hdp12 : AreDoublePendants T x₁ x₂ := ⟨hx12, hl₁, hl₂, u, hxu.symm, hveq ▸ huv⟩
      rcases hw_eq with rfl | rfl
      · exact hndp x₂ hdp12
      · exact hndp x₁ hdp12.symm

/-- Counterexample to Corollary 3.11 without $|V(T)| \ge 3$ on $T = P_1 = K_1$: `Set.univ` is a
minimal fort of cardinality `1` containing `0`, and `0` is not in a double pendant. -/
theorem not_three_le_ncard_pathGraph_one_erratum :
    ∃ (W : Set (Fin 1)) (w : Fin 1),
      IsMinimalFort (pathGraph 1) W ∧ w ∈ W ∧
        (∀ w', ¬ AreDoublePendants (pathGraph 1) w w') ∧ W.ncard < 3 := by
  refine ⟨Set.univ, 0, ⟨isFort_univ _, fun U hU hUfort ↦ ?_⟩, Set.mem_univ 0,
    fun w' hdp ↦ hdp.ne (Subsingleton.elim 0 w'), by simp⟩
  obtain ⟨x, hxU⟩ := hUfort.nonempty
  have huniv : U = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hxU
  exact hU.ne huniv

/-- Counterexample to Corollary 3.11 without $|V(T)| \ge 3$ on $T = P_2 = K_2$: `Set.univ` is a
minimal fort of cardinality `2` containing `0`, and `0` is not in a double pendant. -/
theorem not_three_le_ncard_pathGraph_two_erratum :
    ∃ (W : Set (Fin 2)) (w : Fin 2),
      IsMinimalFort (pathGraph 2) W ∧ w ∈ W ∧
        (∀ w', ¬ AreDoublePendants (pathGraph 2) w w') ∧ W.ncard < 3 := by
  refine ⟨Set.univ, 0, ⟨isFort_univ _, fun U hU hUfort ↦ ?_⟩, Set.mem_univ 0,
    fun w' ⟨_, _, _, c, hc0, hcw'⟩ ↦ ?_, by simp⟩
  · obtain ⟨x, hxU⟩ := hUfort.nonempty
    have hy_not : (1 - x : Fin 2) ∉ U := fun hyU ↦ hU.ne
      (Set.eq_univ_iff_forall.mpr fun z ↦ by fin_cases x <;> fin_cases z <;> simp_all)
    exact hUfort.2 (1 - x) hy_not ⟨x, ⟨by fin_cases x <;> decide, hxU⟩,
      fun z ⟨_, hzU⟩ ↦ by fin_cases x <;> fin_cases z <;> simp_all⟩
  · fin_cases w' <;> fin_cases c <;> simp_all [pathGraph_adj]

end LeafToLeaf

/-! ### 2. Star-Removal Invariance of Irrelevant Vertices (Lemma 3.14) -/

section StarRemovalIrrelevance

variable {V : Type*}

/-- The surviving vertex set after performing a single star removal at `v`. -/
def singleStarRemoveSet (G : SimpleGraph V) (v : V) : Set V :=
  (insert v (G.leafNeighbors v))ᶜ

lemma singleStarRemoveSet_def (G : SimpleGraph V) (v : V) :
    singleStarRemoveSet G v = (insert v (G.leafNeighbors v))ᶜ := rfl

@[simp, grind =]
lemma mem_singleStarRemoveSet_iff {G : SimpleGraph V} {v x : V} :
    x ∈ singleStarRemoveSet G v ↔ x ≠ v ∧ x ∉ G.leafNeighbors v := by
  simp [singleStarRemoveSet_def, not_or]

/-- The graph obtained from `G` by performing a single star removal at `v`. -/
def singleStarRemove (G : SimpleGraph V) (v : V) : SimpleGraph (singleStarRemoveSet G v) :=
  G.induce (singleStarRemoveSet G v)

lemma singleStarRemove_def (G : SimpleGraph V) (v : V) :
    singleStarRemove G v = G.induce (singleStarRemoveSet G v) := rfl

private lemma isZeroForcingSet_union_starPieces_iff [Finite V] {G : SimpleGraph V} {U : Set V}
    {I : Set V} (hI : ∀ v ∈ I, HasDoublePendant G v)
    (hU : U = (⋃ v ∈ I, insert v (G.leafNeighbors v))ᶜ)
    {ℓ : V → V} (hℓ : ∀ v ∈ I, ℓ v ∈ G.leafNeighbors v)
    (S' : Set U) :
    G.IsZeroForcingSet ((Subtype.val '' S') ∪ ⋃ v ∈ I, G.leafNeighbors v \ {ℓ v}) ↔
      (G.induce U).IsZeroForcingSet S' := by
  classical
  let A : Set V := ⋃ v ∈ I, G.leafNeighbors v \ {ℓ v}
  let S : Set V := (Subtype.val '' S') ∪ A
  have hmemU : ∀ x : V, x ∈ U ↔ ∀ v ∈ I, x ≠ v ∧ x ∉ G.leafNeighbors v := by
    intro x; rw [hU]; simp [not_or]
  have hA_notU : ∀ x ∈ A, x ∉ U := by
    rintro x hxA hxU
    simp only [A, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hxA
    obtain ⟨v, hvI, hxv, _⟩ := hxA
    exact ((hmemU x).mp hxU v hvI).2 hxv
  have hdisj_I : ∀ {v₁ v₂ : V}, v₁ ∈ I → v₂ ∈ I → v₁ ≠ v₂ →
      Disjoint (insert v₁ (G.leafNeighbors v₁)) (insert v₂ (G.leafNeighbors v₂)) := by
    intro v₁ v₂ hv₁ hv₂ hne
    rw [Set.disjoint_left]; rintro x (rfl | hx1) (rfl | hx2)
    · exact hne rfl
    · obtain ⟨a, b, hab, ha, hb⟩ := hI x hv₁
      exact hab (IsLeaf.eq_of_adj hx2.2 ha.1 hb.1)
    · obtain ⟨a, b, hab, ha, hb⟩ := hI x hv₂
      exact hab (IsLeaf.eq_of_adj hx1.2 ha.1 hb.1)
    · exact Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne hne) hx1 hx2
  refine ⟨fun hS ↦ ?_, fun hS' ↦ ?_⟩
  · have hiter : ∀ k : ℕ, (G.zeroForcingStep^[k] S) ∩ U ⊆
        Subtype.val '' ((G.induce U).zeroForcingStep^[k] S') := by
      intro k; induction k with
      | zero =>
        rintro x ⟨hxS, hxU⟩
        rcases hxS with hx1 | hxA
        · exact hx1
        · exact absurd hxA (fun h ↦ hA_notU x h hxU)
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        set D := G.zeroForcingStep^[k] S
        set E := (G.induce U).zeroForcingStep^[k] S'
        rintro x ⟨hxD1, hxU⟩
        rcases (G.mem_zeroForcingStep D x).mp hxD1 with hxD | ⟨u, huD, hx_not_D, hux, huniq⟩
        · obtain ⟨y, hyE, rfl⟩ := ih ⟨hxD, hxU⟩
          exact ⟨y, ((G.induce U).mem_zeroForcingStep E y).mpr (Or.inl hyE), rfl⟩
        · have huU : u ∈ U := by
            rw [hmemU]; intro v hvI
            refine ⟨?_, fun hu_leaf ↦ ((hmemU x).mp hxU v hvI).1
              (IsLeaf.eq_of_adj hu_leaf.2 hux hu_leaf.1.symm)⟩
            rintro rfl
            have hℓ_ne_x : ℓ u ≠ x := fun heq ↦
              ((hmemU x).mp hxU u hvI).2 (heq ▸ hℓ u hvI)
            have hℓ_not_S : ℓ u ∉ S := by
              rintro (⟨y, _, hy⟩ | hxA)
              · exact ((hmemU (ℓ u)).mp (hy ▸ y.2) u hvI).2 (hℓ u hvI)
              · simp only [A, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hxA
                obtain ⟨v', hv'I, hv'ℓ, hne⟩ := hxA
                by_cases huv : v' = u
                · subst huv; exact hne rfl
                · exact Set.disjoint_left.mp (hdisj_I hv'I hvI huv)
                    (Or.inr hv'ℓ) (Or.inr (hℓ u hvI))
            have hℓ_in_D : ℓ u ∈ D := by
              by_contra hℓD
              exact hℓ_ne_x (huniq (ℓ u) (hℓ u hvI).1 hℓD)
            have hex_step : ∀ m : ℕ,
                ℓ u ∈ G.zeroForcingStep^[m] S → x ∈ G.zeroForcingStep^[m] S := by
              intro m; induction m with
              | zero => intro h0; exact absurd h0 hℓ_not_S
              | succ m ihm =>
                rw [Function.iterate_succ_apply' G.zeroForcingStep m S]
                intro hm1
                rcases (G.mem_zeroForcingStep (G.zeroForcingStep^[m] S) (ℓ u)).mp hm1 with
                  hm | ⟨z, _, _, hzu, huniq_m⟩
                · exact (G.mem_zeroForcingStep _ x).mpr (Or.inl (ihm hm))
                · have hzu_eq : z = u :=
                    IsLeaf.eq_of_adj (hℓ u hvI).2 hzu.symm (hℓ u hvI).1.symm
                  subst hzu_eq
                  by_contra hx_not_m
                  have hx_not_m0 : x ∉ G.zeroForcingStep^[m] S :=
                    fun hx0 ↦ hx_not_m ((G.mem_zeroForcingStep _ x).mpr (Or.inl hx0))
                  exact ((hmemU x).mp hxU z hvI).2 ((huniq_m x hux hx_not_m0) ▸ hℓ z hvI)
            exact hx_not_D (hex_step k hℓ_in_D)
          obtain ⟨u', hu'E, rfl⟩ := ih ⟨huD, huU⟩
          refine ⟨⟨x, hxU⟩, ((G.induce U).mem_zeroForcingStep E ⟨x, hxU⟩).mpr ?_, rfl⟩
          by_cases hxE : (⟨x, hxU⟩ : U) ∈ E
          · exact Or.inl hxE
          · refine Or.inr ⟨u', hu'E, hxE, hux, fun w' hu'w' hw'E ↦ ?_⟩
            have hwD : w'.1 ∉ D := fun hwD ↦ by
              obtain ⟨z', hz'E, hzeq⟩ := ih ⟨hwD, w'.2⟩
              exact hw'E (Subtype.ext hzeq ▸ hz'E)
            exact Subtype.ext (huniq w'.1 hu'w' hwD)
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]; intro x'
    obtain ⟨k, hk⟩ := (G.mem_zeroForcingClosure S x'.1).mp (hS ▸ Set.mem_univ x'.1)
    obtain ⟨y', hy'E, hyeq⟩ := hiter k ⟨hk, x'.2⟩
    exact ((G.induce U).mem_zeroForcingClosure S' x').mpr ⟨k, Subtype.ext hyeq ▸ hy'E⟩
  · have hstep_v : ∀ v ∈ I, v ∈ G.zeroForcingClosure S := by
      intro v hvI
      obtain ⟨a, b, hab, ha, hb⟩ := hI v hvI
      have hother : ∃ c ∈ G.leafNeighbors v, c ≠ ℓ v := by
        by_cases haℓ : a = ℓ v
        · exact ⟨b, hb, fun h ↦ hab (haℓ.trans h.symm)⟩
        · exact ⟨a, ha, haℓ⟩
      obtain ⟨c, hc_mem, hc_ne⟩ := hother
      have hcS : c ∈ S := Or.inr (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvI, hc_mem, hc_ne⟩⟩)
      by_cases hvS : v ∈ S
      · exact G.subset_zeroForcingClosure S hvS
      · exact G.zeroForcingStep_subset_zeroForcingClosure S ((G.mem_zeroForcingStep S v).mpr
          (Or.inr ⟨c, hcS, hvS, hc_mem.1.symm,
            fun w hcw _ ↦ IsLeaf.eq_of_adj hc_mem.2 hcw hc_mem.1.symm⟩))
    have hiterU : ∀ k : ℕ, Subtype.val '' ((G.induce U).zeroForcingStep^[k] S') ⊆
        G.zeroForcingClosure S := by
      intro k; induction k with
      | zero =>
        rintro _ ⟨x', hx', rfl⟩
        exact G.subset_zeroForcingClosure S (Or.inl ⟨x', hx', rfl⟩)
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rintro _ ⟨x', hx'1, rfl⟩
        rcases ((G.induce U).mem_zeroForcingStep _ x').mp hx'1 with hx' |
          ⟨u', hu'E, _, hu'x', huniq'⟩
        · exact ih ⟨x', hx', rfl⟩
        · have hu_cl : u'.1 ∈ G.zeroForcingClosure S := ih ⟨u', hu'E, rfl⟩
          by_cases hx_cl : x'.1 ∈ G.zeroForcingClosure S
          · exact hx_cl
          · rw [← G.zeroForcingClosure_idem S]
            refine G.zeroForcingStep_subset_zeroForcingClosure _
              ((G.mem_zeroForcingStep _ x'.1).mpr (Or.inr ⟨u'.1, hu_cl, hx_cl, hu'x',
                fun w huw hw_cl ↦ ?_⟩))
            have hwU : w ∈ U := by
              rw [hmemU]; intro v hvI
              refine ⟨fun hwv ↦ hw_cl (hwv ▸ hstep_v v hvI), fun hwℓ ↦ ?_⟩
              exact ((hmemU u'.1).mp u'.2 v hvI).1
                (IsLeaf.eq_of_adj hwℓ.2 huw.symm hwℓ.1.symm)
            have hw'E : (⟨w, hwU⟩ : U) ∉ (G.induce U).zeroForcingStep^[k] S' :=
              fun hm ↦ hw_cl (ih ⟨⟨w, hwU⟩, hm, rfl⟩)
            exact congrArg Subtype.val (huniq' ⟨w, hwU⟩ huw hw'E)
    have hU_cl : U ⊆ G.zeroForcingClosure S := by
      intro x hxU
      obtain ⟨k, hk⟩ := ((G.induce U).mem_zeroForcingClosure S' ⟨x, hxU⟩).mp
        (hS' ▸ Set.mem_univ _)
      exact hiterU k ⟨⟨x, hxU⟩, hk, rfl⟩
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]; intro x
    by_cases hxU : x ∈ U
    · exact hU_cl hxU
    · rw [hmemU] at hxU; push Not at hxU
      obtain ⟨v, hvI, hxv⟩ := hxU
      rcases Classical.em (x = v) with rfl | hne
      · exact hstep_v x hvI
      · have hxℓ : x ∈ G.leafNeighbors v := hxv hne
        by_cases hx_eq : x = ℓ v
        · subst hx_eq
          by_cases hx_cl : ℓ v ∈ G.zeroForcingClosure S
          · exact hx_cl
          · rw [← G.zeroForcingClosure_idem S]
            refine G.zeroForcingStep_subset_zeroForcingClosure _
              ((G.mem_zeroForcingStep _ (ℓ v)).mpr (Or.inr ⟨v, hstep_v v hvI, hx_cl,
                (hℓ v hvI).1, fun w hvw hw_cl ↦ by_contra fun hw_ne ↦ ?_⟩))
            by_cases hwU : w ∈ U
            · exact hw_cl (hU_cl hwU)
            · rw [hmemU] at hwU; push Not at hwU
              obtain ⟨v', hv'I, hwv'⟩ := hwU
              by_cases hvv' : v' = v
              · subst hvv'
                have hw_leaf : w ∈ G.leafNeighbors v' := hwv' (G.ne_of_adj hvw).symm
                exact hw_cl (G.subset_zeroForcingClosure S (Or.inr
                  (Set.mem_iUnion.mpr ⟨v', Set.mem_iUnion.mpr ⟨hv'I, hw_leaf, hw_ne⟩⟩)))
              · by_cases hwv_eq : w = v'
                · exact hw_cl (hwv_eq ▸ hstep_v v' hv'I)
                · exact hvv'
                    (IsLeaf.eq_of_adj (hwv' hwv_eq).2 (hwv' hwv_eq).1.symm hvw.symm)
        · exact G.subset_zeroForcingClosure S (Or.inr
            (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvI, hxℓ, hx_eq⟩⟩))

/-- Removing double-pendant stars preserves fort-irrelevance of surviving vertices in any finite
graph. -/
theorem isFortIrrelevant_induce_starPieces_of_isFortIrrelevant [Finite V] {G : SimpleGraph V}
    {I : Set V} (hI : ∀ v ∈ I, HasDoublePendant G v)
    {U : Set V} (hU : U = (⋃ v ∈ I, insert v (G.leafNeighbors v))ᶜ) (u : U)
    (hu : IsFortIrrelevant G u.1) :
    IsFortIrrelevant (G.induce U) u := by
  classical
  have hmemU : ∀ x : V, x ∈ U ↔ ∀ v ∈ I, x ≠ v ∧ x ∉ G.leafNeighbors v := by
    intro x; rw [hU]; simp [not_or]
  rw [isFortIrrelevant_iff_isZeroForcingIrrelevant] at hu ⊢
  have hex_ℓ : ∀ v ∈ I, ∃ x, x ∈ G.leafNeighbors v := fun v hvI ↦ by
    obtain ⟨a, _, _, ha, _⟩ := hI v hvI; exact ⟨a, ha⟩
  choose ℓ hℓ_spec using fun v : I ↦ hex_ℓ v.1 v.2
  let ℓ' : V → V := fun v ↦ if hv : v ∈ I then ℓ ⟨v, hv⟩ else v
  have hℓ : ∀ v ∈ I, ℓ' v ∈ G.leafNeighbors v := fun v hvI ↦ by
    simp only [ℓ', dite_eq_left, hvI]; exact hℓ_spec ⟨v, hvI⟩
  intro S' hS' huS'
  let S : Set V := (Subtype.val '' S') ∪ ⋃ v ∈ I, G.leafNeighbors v \ {ℓ' v}
  have hS_zf : G.IsZeroForcingSet S :=
    (isZeroForcingSet_union_starPieces_iff hI hU hℓ S').mpr hS'.1
  obtain ⟨M, hMS, hMmin⟩ := exists_subset_isMinimalZeroForcingSet hS_zf
  have huM : u.1 ∉ M := hu M hMmin
  let M' : Set U := {x : U | x.1 ∈ M}
  have hM_sub : M ⊆ (Subtype.val '' M') ∪ ⋃ v ∈ I, G.leafNeighbors v \ {ℓ' v} := by
    intro x hxM
    by_cases hxU : x ∈ U
    · exact Or.inl ⟨⟨x, hxU⟩, hxM, rfl⟩
    · rw [hmemU] at hxU; push Not at hxU
      obtain ⟨v, hvI, hxv⟩ := hxU
      rcases Classical.em (x = v) with rfl | hne
      · exact absurd hxM ((hI x hvI).isZeroForcingIrrelevant M hMmin)
      · refine Or.inr (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvI, hxv hne, fun hxeq ↦ ?_⟩⟩)
        subst hxeq
        rcases hMS hxM with ⟨y, _, hy⟩ | hxA
        · exact ((hmemU (ℓ' v)).mp (hy ▸ y.2) v hvI).2 (hℓ v hvI)
        · simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hxA
          obtain ⟨v', hv'I, hv'ℓ, hne'⟩ := hxA
          by_cases hvv' : v' = v
          · subst hvv'; exact hne' rfl
          · exact Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne hvv') hv'ℓ (hℓ v hvI)
  have hM'_zf : (G.induce U).IsZeroForcingSet M' :=
    (isZeroForcingSet_union_starPieces_iff hI hU hℓ M').mp (by
      rw [isZeroForcingSet_iff]
      exact Set.eq_univ_of_univ_subset (hMmin.1 ▸ G.zeroForcingClosure_mono hM_sub))
  have hM'S' : M' ⊆ S' := fun x hxM' ↦ by
    rcases hMS hxM' with ⟨y, hyS', hyeq⟩ | hxA
    · exact Subtype.ext hyeq ▸ hyS'
    · simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hxA
      obtain ⟨v, hvI, hux, _⟩ := hxA
      exact absurd hux ((hmemU x.1).mp x.2 v hvI).2
  have huM' : u ∉ M' := huM
  exact hS'.2 M' ⟨hM'S', fun hS'M' ↦ huM' (hS'M' huS')⟩ hM'_zf

end StarRemovalIrrelevance

end Papers.arxiv_2501_19357
