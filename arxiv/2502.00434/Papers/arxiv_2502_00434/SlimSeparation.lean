module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Existence
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import Papers.arxiv_2502_00434.RankLowerBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential Separation between Slim Complete SDNNFs and OBDDs / d-SDNNFs

Unconditional proof under standard Lean axioms of the exponential separation between complete
SDNNF width and both complete OBDD width and d-SDNNF width for monotone 2-DNF functions of
constant-degree spectral expanders (built from `Cslib.RotationMap.expander` in `CslibFrontier`):

1. **Balanced cuts and vtree size**: `length_validPosList_eq`,
   `numGates_le_two_mul_card_mul_sdnnfWidth`, `vtree_balanced_cut`, and `perm_balanced_cut`.
2. **Expander balanced-cut induced matchings and graph padding**: `edgeConflicts`,
   `edgeConflicts_symm`, `exists_inducedMatching_of_rotationMap_expander`, and `padGraph`.
3. **Main separation theorem**: `exists_slimSDNNF_exp_obdd_and_dSDNNF_lowerBound`, proving that
   for every sufficiently large `n` there is a Boolean function on `Fin n` computed by complete
   SDNNFs of width `O(n)` for every full vtree, while every complete OBDD and every d-SDNNF
   computing it has width at least `2 ^ (c₂ * n) / n` for a universal constant `c₂ > 0`.
4. **Concrete nontrivial witnesses**: `vtree_balanced_cut_witness` and `padGraph_fin3_witness`.

## Source correspondence

Corresponds to `main.tex` §3.1
(`\label{lemma:slimSDNNF_do_not_give_slimOBDD}`) and §4 (`\label{section:lower_bounds}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Balanced Cuts and Vtree Position Count -/

section BalancedCuts

private lemma length_vars_pos {V : Type*} (τ : Vtree V) : 1 ≤ τ.vars.length := by
  induction τ with
  | leaf _ => simp
  | node l r ihl _ =>
    rw [Vtree.vars_node, List.length_append]
    omega

/-- The number of valid positions of any vtree `τ` equals `2 * τ.vars.length - 1`. -/
theorem length_validPosList_eq {V : Type*} (τ : Vtree V) :
    τ.validPosList.length = 2 * τ.vars.length - 1 := by
  induction τ with
  | leaf v => simp
  | node l r ihl ihr =>
    have hl : 1 ≤ l.vars.length := length_vars_pos l
    have hr : 1 ≤ r.vars.length := length_vars_pos r
    simp only [Vtree.validPosList_node, List.length_cons, List.length_append, List.length_map,
      Vtree.vars_node, ihl, ihr]
    omega

/-- The total number of gates of an NNF circuit structured by a full vtree `τ` on `Fin n` is at
most `2 * n * D.sdnnfWidth τ lam`. -/
theorem numGates_le_two_mul_card_mul_sdnnfWidth {n : ℕ} (D : NNFCircuit (Fin n))
    (τ : Vtree (Fin n)) (hτ : τ.IsFullOver)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) :
    D.numGates ≤ 2 * n * D.sdnnfWidth τ lam := by
  have hcard_pos : Fintype.card {p : List Bool // p ∈ τ.ValidPos} ≤ 2 * n := by
    have hvars_len : τ.vars.length = n := by
      have hperm := List.toFinset_card_of_nodup hτ.1
      have huniv : τ.vars.toFinset = Finset.univ := by
        ext v; simp [hτ.2 v]
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hperm
      exact hperm.symm
    change (Finset.univ : Finset {p : List Bool // p ∈ τ.ValidPos}).card ≤ 2 * n
    have hlen : (Finset.univ : Finset {p : List Bool // p ∈ τ.ValidPos}).card =
        τ.validPosList.length := by
      change (τ.validPosList.pmap _ _).length = τ.validPosList.length
      exact List.length_pmap
    rw [hlen, length_validPosList_eq, hvars_len]
    omega
  have hsum : D.numGates = ∑ p : {p : List Bool // p ∈ τ.ValidPos},
      (Finset.univ.filter fun g : Fin D.numGates ↦ lam g = p).card := by
    simpa [Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise
        (f := lam) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
  rw [hsum]
  calc ∑ p : {p : List Bool // p ∈ τ.ValidPos},
          (Finset.univ.filter fun g : Fin D.numGates ↦ lam g = p).card
      ≤ ∑ _p : {p : List Bool // p ∈ τ.ValidPos}, D.sdnnfWidth τ lam :=
        Finset.sum_le_sum fun p _ ↦ D.card_fiber_le_sdnnfWidth τ lam p
    _ = Fintype.card {p : List Bool // p ∈ τ.ValidPos} * D.sdnnfWidth τ lam := by simp
    _ ≤ 2 * n * D.sdnnfWidth τ lam := Nat.mul_le_mul_right _ hcard_pos

private lemma vtree_balanced_cut_aux {V : Type*} [DecidableEq V] (σ : Vtree V) (hσ : σ.IsValid)
    (Y : Finset V) (hY2 : 2 ≤ Y.card)
    (hheavy : 2 * Y.card < 3 * (Y.filter (· ∈ σ.vars)).card) :
    ∃ p : List Bool, p ∈ σ.ValidPos ∧
      Y.card ≤ 3 * ((Y : Set V) ∩ σ.posVars p).ncard ∧
      3 * ((Y : Set V) ∩ σ.posVars p).ncard ≤ 2 * Y.card := by
  induction σ with
  | leaf v =>
    have hle1 : (Y.filter (· ∈ (Vtree.leaf v).vars)).card ≤ 1 := by
      have hsub : Y.filter (· ∈ (Vtree.leaf v).vars) ⊆ {v} := by
        intro x hx
        simpa using (Finset.mem_filter.mp hx).2
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  | node l r ihl ihr =>
    rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append] at hσ
    have hdisj : Disjoint (Y.filter (· ∈ l.vars)) (Y.filter (· ∈ r.vars)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hσ.2.2 x (Finset.mem_filter.mp hx1).2 x (Finset.mem_filter.mp hx2).2 rfl
    have hunion : Y.filter (· ∈ (Vtree.node l r).vars) =
        (Y.filter (· ∈ l.vars)) ∪ (Y.filter (· ∈ r.vars)) := by
      ext x; simp [and_or_left]
    have hadd : (Y.filter (· ∈ (Vtree.node l r).vars)).card =
        (Y.filter (· ∈ l.vars)).card + (Y.filter (· ∈ r.vars)).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hL_sub : (Vtree.node l r).subtreeAt [false] = some l := by simp
    have hR_sub : (Vtree.node l r).subtreeAt [true] = some r := by simp
    by_cases hlr : (Y.filter (· ∈ r.vars)).card ≤ (Y.filter (· ∈ l.vars)).card
    · by_cases hbal : 3 * (Y.filter (· ∈ l.vars)).card ≤ 2 * Y.card
      · have hpv : (Vtree.node l r).posVars [false] = l.varSet :=
          Vtree.posVars_of_subtreeAt hL_sub
        have hnc : ((Y : Set V) ∩ (Vtree.node l r).posVars [false]).ncard =
            (Y.filter (· ∈ l.vars)).card := by
          rw [hpv, ← Set.ncard_coe_finset (Y.filter (· ∈ l.vars))]
          congr 1; ext v; simp
        refine ⟨[false], by simp [Vtree.validPos_def], ?_, ?_⟩
        · rw [hnc]; omega
        · rw [hnc]; exact hbal
      · obtain ⟨p, hp, h1, h2⟩ := ihl hσ.1 (by omega)
        refine ⟨false :: p, by simpa [Vtree.validPos_def] using hp, ?_, ?_⟩
        · simpa [Vtree.posVars_def] using h1
        · simpa [Vtree.posVars_def] using h2
    · by_cases hbal : 3 * (Y.filter (· ∈ r.vars)).card ≤ 2 * Y.card
      · have hpv : (Vtree.node l r).posVars [true] = r.varSet :=
          Vtree.posVars_of_subtreeAt hR_sub
        have hnc : ((Y : Set V) ∩ (Vtree.node l r).posVars [true]).ncard =
            (Y.filter (· ∈ r.vars)).card := by
          rw [hpv, ← Set.ncard_coe_finset (Y.filter (· ∈ r.vars))]
          congr 1; ext v; simp
        refine ⟨[true], by simp [Vtree.validPos_def], ?_, ?_⟩
        · rw [hnc]; omega
        · rw [hnc]; exact hbal
      · obtain ⟨p, hp, h1, h2⟩ := ihr hσ.2.1 (by omega)
        refine ⟨true :: p, by simpa [Vtree.validPos_def] using hp, ?_, ?_⟩
        · simpa [Vtree.posVars_def] using h1
        · simpa [Vtree.posVars_def] using h2

/-- Every valid vtree `τ` containing a finite variable set `Y` of cardinality at least `2` has a
valid position `p` whose subtree contains between `|Y| / 3` and `2 |Y| / 3` elements of `Y`. -/
theorem vtree_balanced_cut {V : Type*} (τ : Vtree V) (hτ : τ.IsValid)
    (Y : Finset V) (hY : ∀ v ∈ Y, v ∈ τ.vars) (hY2 : 2 ≤ Y.card) :
    ∃ p : List Bool, p ∈ τ.ValidPos ∧
      Y.card ≤ 3 * ((Y : Set V) ∩ τ.posVars p).ncard ∧
      3 * ((Y : Set V) ∩ τ.posVars p).ncard ≤ 2 * Y.card := by
  classical
  have hfilt : Y.filter (· ∈ τ.vars) = Y := Finset.filter_true_of_mem hY
  exact vtree_balanced_cut_aux τ hτ Y hY2 (by rw [hfilt]; omega)

/-- For any variable ordering `π : Fin n ≃ Fin n` and any subset `Y ⊆ Fin n` of size at least `2`,
there is a prefix cutoff `k < n` such that exactly `Y.card / 2` elements of `Y` precede `k` under
`π`, giving a balanced cut of `Y`. -/
theorem perm_balanced_cut {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Finset (Fin n))
    (hY2 : 2 ≤ Y.card) :
    ∃ k : Fin n,
      let A := Finset.univ.filter fun v : Fin n ↦ (π.symm v).val < k.val
      Y.card ≤ 3 * (Y ∩ A).card ∧ 3 * (Y ∩ A).card ≤ 2 * Y.card := by
  let cnt : ℕ → ℕ := fun k ↦ (Y.filter fun v ↦ (π.symm v).val < k).card
  have hcnt0 : cnt 0 = 0 := by simp [cnt]
  have hcntn : cnt n = Y.card := by
    have : (Y.filter fun v ↦ (π.symm v).val < n) = Y :=
      Finset.filter_true_of_mem fun v _ ↦ (π.symm v).isLt
    simp [cnt]
  have hstep : ∀ k < n, cnt (k + 1) ≤ cnt k + 1 := by
    intro k hk
    have hsub : (Y.filter fun v ↦ (π.symm v).val < k + 1) ⊆
        insert (π ⟨k, hk⟩) (Y.filter fun v ↦ (π.symm v).val < k) := by
      intro v hv
      obtain ⟨hvY, hlt⟩ := Finset.mem_filter.mp hv
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvY, hlt'⟩)
      · exact Finset.mem_insert.mpr (.inl (by
          have : π.symm v = ⟨k, hk⟩ := Fin.ext heq
          simpa using congrArg π this))
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hex : ∀ t ≤ Y.card, ∃ k ≤ n, cnt k = t := by
    intro t ht
    have haux : ∀ m ≤ n, t ≤ cnt m → ∃ k ≤ m, cnt k = t := by
      intro m
      induction m with
      | zero =>
        intro _ hle
        rw [hcnt0] at hle
        exact ⟨0, le_rfl, by rw [hcnt0]; omega⟩
      | succ m ih =>
        intro hm hle
        by_cases hprev : t ≤ cnt m
        · obtain ⟨k, hk, hEq⟩ := ih (Nat.le_of_succ_le hm) hprev
          exact ⟨k, Nat.le_succ_of_le hk, hEq⟩
        · have hs := hstep m (Nat.lt_of_succ_le hm)
          exact ⟨m + 1, le_rfl, by omega⟩
    exact haux n le_rfl (hcntn ▸ ht)
  obtain ⟨k, hk_le, hcntk⟩ := hex (Y.card / 2) (Nat.div_le_self _ _)
  have hk_lt : k < n := by
    rcases Nat.lt_or_eq_of_le hk_le with hlt | rfl
    · exact hlt
    · rw [hcntn] at hcntk; omega
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · have hEq : (Y ∩ Finset.univ.filter fun v : Fin n ↦ (π.symm v).val < k).card = cnt k := by
      congr 1; ext v; simp
    rw [hEq, hcntk]
    omega
  · have hEq : (Y ∩ Finset.univ.filter fun v : Fin n ↦ (π.symm v).val < k).card = cnt k := by
      congr 1; ext v; simp
    rw [hEq, hcntk]
    omega

end BalancedCuts

/-! ### 2. Expander Balanced-Cut Induced Matchings and Graph Padding -/

section ExpanderMatching

/-- Two directed edges `e₁ e₂` conflict in `G` if they share an endpoint (matching side) or have
any edge of `G` between their endpoints. -/
@[expose] def edgeConflicts {V : Type*} (G : SimpleGraph V) (e₁ e₂ : V × V) : Prop :=
  e₂.1 = e₁.1 ∨ e₂.2 = e₁.2 ∨
    G.Adj e₁.1 e₂.1 ∨ G.Adj e₁.1 e₂.2 ∨ G.Adj e₁.2 e₂.1 ∨ G.Adj e₁.2 e₂.2

/-- Definitional expansion of `edgeConflicts`. -/
lemma edgeConflicts_def {V : Type*} (G : SimpleGraph V) (e₁ e₂ : V × V) :
    edgeConflicts G e₁ e₂ =
      (e₂.1 = e₁.1 ∨ e₂.2 = e₁.2 ∨
        G.Adj e₁.1 e₂.1 ∨ G.Adj e₁.1 e₂.2 ∨ G.Adj e₁.2 e₂.1 ∨ G.Adj e₁.2 e₂.2) := by rfl

instance instDecidableRelEdgeConflicts {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (edgeConflicts G) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

lemma edgeConflicts_symm {V : Type*} {G : SimpleGraph V} {e₁ e₂ : V × V}
    (h : edgeConflicts G e₁ e₂) : edgeConflicts G e₂ e₁ := by
  rw [edgeConflicts_def] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl h.symm
  · exact .inr (.inl h.symm)
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inr (.inr (.inr (.inl h.symm))))
  · exact .inr (.inr (.inr (.inl h.symm)))
  · exact .inr (.inr (.inr (.inr (.inr h.symm))))

private lemma card_filter_edgeConflicts_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d)
    (E : Finset (V × V)) (hE : ∀ e ∈ E, G.Adj e.1 e.2) (e₁ : V × V) :
    (E.filter fun e₂ ↦ edgeConflicts G e₁ e₂).card ≤ 4 * d * (d + 1) := by
  let S : Finset V := {e₁.1, e₁.2} ∪ G.neighborFinset e₁.1 ∪ G.neighborFinset e₁.2
  have hS_card : S.card ≤ 2 + 2 * d := by
    have h1 := Finset.card_union_le ({e₁.1, e₁.2} ∪ G.neighborFinset e₁.1) (G.neighborFinset e₁.2)
    have h2 := Finset.card_union_le ({e₁.1, e₁.2} : Finset V) (G.neighborFinset e₁.1)
    have hpair : ({e₁.1, e₁.2} : Finset V).card ≤ 2 := Finset.card_le_two
    have hd1 : (G.neighborFinset e₁.1).card ≤ d := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg e₁.1
    have hd2 : (G.neighborFinset e₁.2).card ≤ d := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg e₁.2
    have hS_def : S = {e₁.1, e₁.2} ∪ G.neighborFinset e₁.1 ∪ G.neighborFinset e₁.2 := by rfl
    rw [hS_def]
    omega
  have hsub : (E.filter fun e₂ ↦ edgeConflicts G e₁ e₂) ⊆
      (E.filter fun e₂ ↦ e₂.1 ∈ S) ∪ (E.filter fun e₂ ↦ e₂.2 ∈ S) := by
    intro e₂ he₂
    obtain ⟨he₂E, hconf⟩ := Finset.mem_filter.mp he₂
    rw [edgeConflicts_def] at hconf
    rcases hconf with h | h | h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he₂E, by simp [S, h]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he₂E, by simp [S, h]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he₂E, by
        simp [S, G.mem_neighborFinset, h]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he₂E, by
        simp [S, G.mem_neighborFinset, h]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he₂E, by
        simp [S, G.mem_neighborFinset, h]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he₂E, by
        simp [S, G.mem_neighborFinset, h]⟩)
  have hleft : (E.filter fun e₂ ↦ e₂.1 ∈ S).card ≤ S.card * d := by
    have hsub' : (E.filter fun e₂ ↦ e₂.1 ∈ S) ⊆
        S.biUnion fun x ↦ (G.neighborFinset x).map
          ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      intro ⟨x, y⟩ hxy
      obtain ⟨hxyE, hxS⟩ := Finset.mem_filter.mp hxy
      exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_map.mpr
        ⟨y, (G.mem_neighborFinset x y).mpr (hE _ hxyE), rfl⟩⟩
    calc (E.filter fun e₂ ↦ e₂.1 ∈ S).card
        ≤ (S.biUnion fun x ↦ (G.neighborFinset x).map
            ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card := Finset.card_le_card hsub'
      _ ≤ ∑ x ∈ S, ((G.neighborFinset x).map
            ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card := Finset.card_biUnion_le
      _ = ∑ x ∈ S, G.degree x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.card_map, G.card_neighborFinset_eq_degree]
      _ ≤ ∑ _x ∈ S, d := Finset.sum_le_sum fun x _ ↦ hdeg x
      _ = S.card * d := by simp
  have hright : (E.filter fun e₂ ↦ e₂.2 ∈ S).card ≤ S.card * d := by
    have hsub' : (E.filter fun e₂ ↦ e₂.2 ∈ S) ⊆
        S.biUnion fun y ↦ (G.neighborFinset y).map
          ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      intro ⟨x, y⟩ hxy
      obtain ⟨hxyE, hyS⟩ := Finset.mem_filter.mp hxy
      exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_map.mpr
        ⟨x, (G.mem_neighborFinset y x).mpr (hE _ hxyE).symm, rfl⟩⟩
    calc (E.filter fun e₂ ↦ e₂.2 ∈ S).card
        ≤ (S.biUnion fun y ↦ (G.neighborFinset y).map
            ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card := Finset.card_le_card hsub'
      _ ≤ ∑ y ∈ S, ((G.neighborFinset y).map
            ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card := Finset.card_biUnion_le
      _ = ∑ y ∈ S, G.degree y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.card_map, G.card_neighborFinset_eq_degree]
      _ ≤ ∑ _y ∈ S, d := Finset.sum_le_sum fun y _ ↦ hdeg y
      _ = S.card * d := by simp
  calc (E.filter fun e₂ ↦ edgeConflicts G e₁ e₂).card
      ≤ ((E.filter fun e₂ ↦ e₂.1 ∈ S) ∪ (E.filter fun e₂ ↦ e₂.2 ∈ S)).card :=
        Finset.card_le_card hsub
    _ ≤ (E.filter fun e₂ ↦ e₂.1 ∈ S).card + (E.filter fun e₂ ↦ e₂.2 ∈ S).card :=
        Finset.card_union_le _ _
    _ ≤ S.card * d + S.card * d := Nat.add_le_add hleft hright
    _ ≤ (2 + 2 * d) * d + (2 + 2 * d) * d :=
        Nat.add_le_add (Nat.mul_le_mul_right d hS_card) (Nat.mul_le_mul_right d hS_card)
    _ = 4 * d * (d + 1) := by ring

private lemma greedy_inducedMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d)
    (E : Finset (V × V)) (hE : ∀ e ∈ E, G.Adj e.1 e.2) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ edgeConflicts G e₁ e₂) ∧
      E.card ≤ 4 * d * (d + 1) * M.card := by
  classical
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | _ k ih =>
    by_cases hempty : E = ∅
    · subst hempty
      refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩
      simp at hcard
      simp [← hcard]
    · obtain ⟨e₁, he₁⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let E' := E.filter fun e₂ ↦ ¬ edgeConflicts G e₁ e₂
      have he₁_not : e₁ ∉ E' := fun h ↦
        (Finset.mem_filter.mp h).2 (Or.inl rfl)
      have hE'_ssub : E' ⊂ E := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ E, fun h ↦ he₁_not (h ▸ he₁)⟩
      have hE'_lt : E'.card < k := hcard ▸ Finset.card_lt_card hE'_ssub
      obtain ⟨M', hM'sub, hM'ind, hM'card⟩ :=
        ih E'.card hE'_lt E' (fun e he ↦ hE e (Finset.filter_subset _ E he)) rfl
      have he₁_notM' : e₁ ∉ M' := fun h ↦ he₁_not (hM'sub h)
      refine ⟨insert e₁ M', Finset.insert_subset he₁ (hM'sub.trans (Finset.filter_subset _ E)),
        ?_, ?_⟩
      · intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (hne rfl).elim
          · exact (Finset.mem_filter.mp (hM'sub hy')).2
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact fun h ↦ (Finset.mem_filter.mp (hM'sub hx')).2 (edgeConflicts_symm h)
          · exact hM'ind x hx' y hy' hne
      · have hsplit : E.card =
            (E.filter fun e₂ ↦ edgeConflicts G e₁ e₂).card + E'.card := by
          simpa [E'] using (Finset.card_filter_add_card_filter_not
            (s := E) (p := fun e₂ ↦ edgeConflicts G e₁ e₂)).symm
        have hconf := card_filter_edgeConflicts_le G hdeg E hE e₁
        rw [Finset.card_insert_of_notMem he₁_notM', ← hcard, hsplit]
        nlinarith

/-- Every balanced partition `(A, Aᶜ)` of the simple graph underlying a constant-degree rotation-map
expander `R : Cslib.RotationMap (Fin n) (Fin d)` (`γ ≤ R.edgeExpansion`) admits an induced
matching `M ⊆ Rel.interedges R.toSimpleGraph.Adj A Aᶜ` of size at least
`γ * n / (12 * d ^ 2 * (d + 1))`. -/
theorem exists_inducedMatching_of_rotationMap_expander {n d : ℕ}
    (R : Cslib.RotationMap (Fin n) (Fin d)) {γ : ℝ}
    (hexp : γ ≤ R.edgeExpansion)
    (A : Finset (Fin n)) (hAlo : n ≤ 3 * A.card) (hAhi : 3 * A.card ≤ 2 * n) :
    ∃ M ⊆ Rel.interedges R.toSimpleGraph.Adj A Aᶜ,
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ edgeConflicts R.toSimpleGraph e₁ e₂) ∧
      γ * (n : ℝ) ≤ 12 * (d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * (M.card : ℝ) := by
  classical
  let G := R.toSimpleGraph
  have hdeg : ∀ v : Fin n, G.degree v ≤ d := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.image (R.neighbor v) := by
      intro w hw
      obtain ⟨_, i, rfl⟩ := R.toSimpleGraph_adj.mp ((G.mem_neighborFinset v w).mp hw)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    calc (G.neighborFinset v).card
        ≤ (Finset.univ.image (R.neighbor v)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
  have hcut_le : (R.interedges A Aᶜ).card ≤ (Rel.interedges G.Adj A Aᶜ).card * d := by
    have hcard := Finset.card_le_card_of_injOn
      (s := R.interedges A Aᶜ)
      (t := (Rel.interedges G.Adj A Aᶜ) ×ˢ (Finset.univ : Finset (Fin d)))
      (fun p : Fin n × Fin d ↦ ((p.1, R.neighbor p.1 p.2), p.2))
      (fun p hp ↦ by
        rw [Finset.mem_coe] at hp ⊢
        obtain ⟨hp1, hp2⟩ := Cslib.RotationMap.mem_interedges.mp hp
        have hne : p.1 ≠ R.neighbor p.1 p.2 := fun heq ↦
          (Finset.mem_compl.mp hp2) (heq ▸ hp1)
        exact Finset.mem_product.mpr
          ⟨Rel.mem_interedges_iff.mpr ⟨hp1, hp2, R.toSimpleGraph_adj.mpr ⟨hne, p.2, rfl⟩⟩,
           Finset.mem_univ _⟩)
      (fun p₁ _ p₂ _ heq ↦ by
        dsimp only at heq
        exact Prod.ext (congrArg (fun x ↦ x.1.1) heq) (congrArg (fun x ↦ x.2) heq))
    simpa [Finset.card_product] using hcard
  have hRcut : γ * (n : ℝ) / 3 ≤ ((R.interedges A Aᶜ).card : ℝ) := by
    have h1 := R.edgeExpansion_mul_card_div_three_le_card_interedges
      (S := A) (by simpa using hAlo) (by simpa using hAhi)
    simp only [Fintype.card_fin] at h1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : γ * (n : ℝ) / 3 ≤ R.edgeExpansion * (n : ℝ) / 3 := by
      have := mul_le_mul_of_nonneg_right hexp hn0
      linarith
    exact h2.trans h1
  have hE_adj : ∀ e ∈ Rel.interedges G.Adj A Aᶜ, G.Adj e.1 e.2 := fun e he ↦
    (Rel.mem_interedges_iff.mp he).2.2
  obtain ⟨M, hMsub, hMind, hMcard⟩ :=
    greedy_inducedMatching G hdeg (Rel.interedges G.Adj A Aᶜ) hE_adj
  have hcut_r : ((R.interedges A Aᶜ).card : ℝ) ≤
      ((Rel.interedges G.Adj A Aᶜ).card : ℝ) * (d : ℝ) := by
    exact_mod_cast hcut_le
  have hMcard_r : ((Rel.interedges G.Adj A Aᶜ).card : ℝ) ≤
      4 * (d : ℝ) * ((d + 1 : ℕ) : ℝ) * (M.card : ℝ) := by
    exact_mod_cast hMcard
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine ⟨M, hMsub, hMind, ?_⟩
  nlinarith

/-- Embed a simple graph `G` on `Fin n'` into `Fin n` (`n' ≤ n`) by leaving vertices `≥ n'`
isolated. -/
def padGraph {n' n : ℕ} (_hle : n' ≤ n) (G : SimpleGraph (Fin n')) : SimpleGraph (Fin n) where
  Adj u v := ∃ (hu : u.val < n') (hv : v.val < n'), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ G.loopless.irrefl _ hadj⟩

/-- Definitional expansion of `padGraph`. -/
lemma padGraph_def {n' n : ℕ} (hle : n' ≤ n) (G : SimpleGraph (Fin n')) (u v : Fin n) :
    (padGraph hle G).Adj u v =
      (∃ (hu : u.val < n') (hv : v.val < n'), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) := by rfl

@[simp, grind =]
lemma padGraph_adj_iff {n' n : ℕ} {hle : n' ≤ n} {G : SimpleGraph (Fin n')} {u v : Fin n} :
    (padGraph hle G).Adj u v ↔
      ∃ (hu : u.val < n') (hv : v.val < n'), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by rfl

end ExpanderMatching

/-! ### 3. Main Separation Theorem (`lemma:slimSDNNF_do_not_give_slimOBDD`) -/

section MainSeparation

private lemma exists_emb_of_inducedMatching {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A_big : Set (Fin n)) (A : Finset (Fin n))
    (hA_agree : ∀ u : Fin n, u ∈ A ↔ u ∈ A_big)
    (M : Finset (Fin n × Fin n)) (hMsub : M ⊆ Rel.interedges G.Adj A Aᶜ)
    (hMind : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ edgeConflicts G e₁ e₂) :
    ∃ emb : (Fin M.card → Bool) → (Fin M.card → Bool) → (Fin n → Bool),
      (∀ a b₁ b₂ v, v ∈ A_big → emb a b₁ v = emb a b₂ v) ∧
      (∀ a₁ a₂ b v, v ∉ A_big → emb a₁ b v = emb a₂ b v) ∧
      (∀ a b, graphMonotone2DNF G (emb a b) = true ↔
        ∃ i : Fin M.card, a i = true ∧ b i = true) := by
  classical
  let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let leftV : Fin M.card → Fin n := fun i ↦ (eM i).1.1
  let rightV : Fin M.card → Fin n := fun i ↦ (eM i).1.2
  have hleft_in : ∀ i, leftV i ∈ A_big := fun i ↦
    (hA_agree _).mp (Rel.mem_interedges_iff.mp (hMsub (eM i).2)).1
  have hright_out : ∀ i, rightV i ∉ A_big := fun i hmem ↦
    (Finset.mem_compl.mp (Rel.mem_interedges_iff.mp (hMsub (eM i).2)).2.1) ((hA_agree _).mpr hmem)
  have hleft_inj : Function.Injective leftV := by
    intro i j hij; by_contra hne
    have hneM : (eM i).1 ≠ (eM j).1 := fun heq ↦ hne (eM.injective (Subtype.ext heq))
    exact hMind _ (eM i).2 _ (eM j).2 hneM (.inl hij.symm)
  have hright_inj : Function.Injective rightV := by
    intro i j hij; by_contra hne
    have hneM : (eM i).1 ≠ (eM j).1 := fun heq ↦ hne (eM.injective (Subtype.ext heq))
    exact hMind _ (eM i).2 _ (eM j).2 hneM (.inr (.inl hij.symm))
  let emb : (Fin M.card → Bool) → (Fin M.card → Bool) → (Fin n → Bool) := fun a b v ↦
    if hv : ∃ i, leftV i = v then a (Classical.choose hv)
    else if hv' : ∃ j, rightV j = v then b (Classical.choose hv')
    else false
  have hemb_left : ∀ a b i, emb a b (leftV i) = a i := fun a b i ↦ by
    have hex : ∃ k, leftV k = leftV i := ⟨i, rfl⟩
    simp only [emb, hex, ↓reduceDIte]
    rw [hleft_inj (Classical.choose_spec hex)]
  have hemb_right : ∀ a b j, emb a b (rightV j) = b j := fun a b j ↦ by
    have hno : ¬ ∃ k, leftV k = rightV j := by
      rintro ⟨k, hk⟩; exact hright_out j (hk ▸ hleft_in k)
    have hex : ∃ k, rightV k = rightV j := ⟨j, rfl⟩
    simp only [emb, hno, hex, ↓reduceDIte]
    rw [hright_inj (Classical.choose_spec hex)]
  refine ⟨emb, ?_, ?_, ?_⟩
  · intro a b₁ b₂ v hvA
    dsimp only [emb]
    by_cases h1 : ∃ i, leftV i = v
    · simp [h1]
    · have h2 : ¬ ∃ j, rightV j = v := by rintro ⟨j, rfl⟩; exact hright_out j hvA
      simp [h1, h2]
  · intro a₁ a₂ b v hvB
    dsimp only [emb]
    have h1 : ¬ ∃ i, leftV i = v := by rintro ⟨i, rfl⟩; exact hvB (hleft_in i)
    by_cases h2 : ∃ j, rightV j = v <;> simp [h1, h2]
  · intro a b
    rw [graphMonotone2DNF_eq_true_iff]
    constructor
    · rintro ⟨u, v, hadj, heu, hev⟩
      have hu_case : (∃ i, leftV i = u ∧ a i = true) ∨ (∃ i, rightV i = u ∧ b i = true) := by
        dsimp only [emb] at heu
        by_cases h1 : ∃ i, leftV i = u
        · simp only [h1, ↓reduceDIte] at heu
          exact .inl ⟨Classical.choose h1, Classical.choose_spec h1, heu⟩
        · by_cases h2 : ∃ j, rightV j = u
          · simp only [h1, h2, ↓reduceDIte] at heu
            exact .inr ⟨Classical.choose h2, Classical.choose_spec h2, heu⟩
          · simp [h1, h2] at heu
      have hv_case : (∃ j, leftV j = v ∧ a j = true) ∨ (∃ j, rightV j = v ∧ b j = true) := by
        dsimp only [emb] at hev
        by_cases h1 : ∃ j, leftV j = v
        · simp only [h1, ↓reduceDIte] at hev
          exact .inl ⟨Classical.choose h1, Classical.choose_spec h1, hev⟩
        · by_cases h2 : ∃ j, rightV j = v
          · simp only [h1, h2, ↓reduceDIte] at hev
            exact .inr ⟨Classical.choose h2, Classical.choose_spec h2, hev⟩
          · simp [h1, h2] at hev
      rcases hu_case with ⟨i, rfl, hai⟩ | ⟨i, rfl, hbi⟩ <;>
        rcases hv_case with ⟨j, rfl, haj⟩ | ⟨j, rfl, hbj⟩
      · by_cases hij : i = j
        · subst hij; exact (G.loopless.irrefl _ hadj).elim
        · exact (hMind _ (eM i).2 _ (eM j).2 (fun heq ↦ hij (eM.injective (Subtype.ext heq)))
            (.inr (.inr (.inl hadj)))).elim
      · by_cases hij : i = j
        · subst hij; exact ⟨i, hai, hbj⟩
        · exact (hMind _ (eM i).2 _ (eM j).2 (fun heq ↦ hij (eM.injective (Subtype.ext heq)))
            (.inr (.inr (.inr (.inl hadj))))).elim
      · by_cases hij : i = j
        · subst hij; exact ⟨i, haj, hbi⟩
        · exact (hMind _ (eM i).2 _ (eM j).2 (fun heq ↦ hij (eM.injective (Subtype.ext heq)))
            (.inr (.inr (.inr (.inr (.inl hadj)))))).elim
      · by_cases hij : i = j
        · subst hij; exact (G.loopless.irrefl _ hadj).elim
        · exact (hMind _ (eM i).2 _ (eM j).2 (fun heq ↦ hij (eM.injective (Subtype.ext heq)))
            (.inr (.inr (.inr (.inr (.inr hadj)))))).elim
    · rintro ⟨i, hai, hbi⟩
      have hadj : G.Adj (eM i).1.1 (eM i).1.2 := (Rel.mem_interedges_iff.mp (hMsub (eM i).2)).2.2
      exact ⟨leftV i, rightV i, hadj, (hemb_left a b i).trans hai, (hemb_right a b i).trans hbi⟩

/-- **Exponential separation between slim complete SDNNFs and OBDDs / d-SDNNFs**
(`lemma:slimSDNNF_do_not_give_slimOBDD`): there exist constants `C₁ : ℕ`, `c₂ > 0`, and `N₀ : ℕ`
such that for every `n ≥ N₀` there is a Boolean function `f : (Fin n → Bool) → Bool` computed by
complete SDNNFs of width at most `C₁ * n` for every full vtree `τ` over `Fin n`, whereas every
complete OBDD and every d-SDNNF computing `f` has width at least `2 ^ (c₂ * n) / n`. -/
theorem exists_slimSDNNF_exp_obdd_and_dSDNNF_lowerBound :
    ∃ (C₁ : ℕ) (c₂ : ℝ) (N₀ : ℕ), 0 < c₂ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        (∀ τ : Vtree (Fin n), τ.IsFullOver →
          HasCompleteSDNNFWidthLe f τ (C₁ * n)) ∧
        (∀ (π : Equiv.Perm (Fin n)) (B : CompleteOBDD (Fin n) π),
          (∀ α, B.eval α = f α) →
          (2 : ℝ) ^ (c₂ * (n : ℝ)) / (n : ℝ) ≤ (B.width : ℝ)) ∧
        (∀ (τ : Vtree (Fin n)) (D : NNFCircuit (Fin n))
            (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}),
          τ.IsFullOver → D.IsDSDNNF τ lam → (∀ α, D.eval α = f α) →
          (2 : ℝ) ^ (c₂ * (n : ℝ)) / (n : ℝ) ≤ (D.sdnnfWidth τ lam : ℝ)) := by
  classical
  let d : ℕ := 120
  let K : ℝ := 12 * (d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * 6000
  let C₁ : ℕ := 2 * d + 1
  let c₂ : ℝ := 1 / (2 * K)
  let N₀ : ℕ := 4 * (12 * d ^ 2 * (d + 1) * 6000)
  have hK_pos : 0 < K := by dsimp only [K, d]; norm_num
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  refine ⟨C₁, c₂, N₀, hc₂_pos, fun n hn ↦ ?_⟩
  have hN₀_ge2 : 2 ≤ N₀ := by dsimp only [N₀, d]; norm_num
  have hn2 : 2 ≤ n := hN₀_ge2.trans hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
  let R := Cslib.RotationMap.expander (Fin n)
  let G : SimpleGraph (Fin n) := R.toSimpleGraph
  let f : (Fin n → Bool) → Bool := graphMonotone2DNF G
  have hdeg : ∀ v : Fin n, G.degree v ≤ d := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.image (R.neighbor v) := by
      intro w hw
      obtain ⟨_, i, rfl⟩ := R.toSimpleGraph_adj.mp ((G.mem_neighborFinset v w).mp hw)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    calc (G.neighborFinset v).card
        ≤ (Finset.univ.image (R.neighbor v)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 120)).card := Finset.card_image_le
      _ = d := by simp [d]
  let x : ℝ := (2 : ℝ) ^ (c₂ * (n : ℝ))
  have hx_ge4 : (4 : ℝ) ≤ x := by
    have hcn : (2 : ℝ) ≤ c₂ * (n : ℝ) := by
      dsimp only [c₂]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)]
      have hn_r : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hN₀ : (N₀ : ℝ) = 4 * K := by
        simp only [N₀, K, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcn
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    exact h22 ▸ hpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmatch_pow : ∀ M : Finset (Fin n × Fin n),
      (1 / 6000 : ℝ) * (n : ℝ) ≤ 12 * (d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * (M.card : ℝ) →
      x ^ 2 ≤ ((2 ^ M.card : ℕ) : ℝ) := by
    intro M hM
    have hm_ge : 2 * (c₂ * (n : ℝ)) ≤ (M.card : ℝ) := by
      dsimp only [c₂]
      have h1 : (n : ℝ) ≤ K * (M.card : ℝ) := by
        dsimp only [K]
        calc (n : ℝ) = 6000 * ((1 / 6000 : ℝ) * (n : ℝ)) := by ring
          _ ≤ 6000 * (12 * (d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * (M.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hM (by norm_num)
          _ = 12 * (d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * 6000 * (M.card : ℝ) := by ring
      have h3 : 2 * (1 / (2 * K) * (n : ℝ)) = (n : ℝ) / K := by field_simp
      rw [h3, div_le_iff₀ hK_pos]; linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm_ge
    have hxsq : x ^ 2 = (2 : ℝ) ^ (2 * (c₂ * (n : ℝ))) := by
      dsimp only [x]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (c₂ * (n : ℝ))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring_nf
    have hnat : ((2 ^ M.card : ℕ) : ℝ) = (2 : ℝ) ^ (M.card : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; rfl
    rw [hxsq, hnat]
    exact hpow
  refine ⟨f, ?_, ?_, ?_⟩
  · intro τ hτ
    exact monotone2DNF_hasCompleteSDNNFWidthLe (by omega) G hdeg τ hτ
  · intro π B hBeval
    obtain ⟨k, hlo, hhi⟩ := perm_balanced_cut π (Finset.univ : Finset (Fin n)) (by simp [hn2])
    let A : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ (π.symm v).val < k.val
    have hlo' : n ≤ 3 * A.card := by simpa [A] using hlo
    have hhi' : 3 * A.card ≤ 2 * n := by simpa [A] using hhi
    obtain ⟨M, hMsub, hMind, hMcard⟩ :=
      exists_inducedMatching_of_rotationMap_expander R
        (Cslib.RotationMap.le_edgeExpansion_expander (Fin n)) A hlo' hhi'
    obtain ⟨emb, hembA, hembB, hemb_eval⟩ :=
      exists_emb_of_inducedMatching G {v | (π.symm v).val < k.val} A
        (fun u ↦ by simp [A]) M hMsub hMind
    have hrank := two_pow_le_obddWidth_add_one B k emb
      (fun a b₁ b₂ v hv ↦ hembA a b₁ b₂ v hv)
      (fun a₁ a₂ b v hv ↦ hembB a₁ a₂ b v (by simp; omega))
      (fun a b ↦ by rw [hBeval]; exact hemb_eval a b)
    have hrank_r : ((2 ^ M.card : ℕ) : ℝ) ≤ (B.width : ℝ) + 1 := by exact_mod_cast hrank
    have hxsq := hmatch_pow M hMcard
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hdiv_le : x / (n : ℝ) ≤ x := div_le_self (by linarith) h1n
    change x / (n : ℝ) ≤ (B.width : ℝ)
    nlinarith
  · intro τ D lam hτ hD hDeval
    obtain ⟨t, ht, hlo, hhi⟩ :=
      vtree_balanced_cut τ hτ.1 (Finset.univ : Finset (Fin n)) (fun v _ ↦ hτ.2 v) (by simp [hn2])
    let A : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u ∈ τ.posVars t
    have hA_card :
        A.card = (((Finset.univ : Finset (Fin n)) : Set (Fin n)) ∩ τ.posVars t).ncard := by
      rw [← Set.ncard_coe_finset A]
      congr 1; ext v; simp [A]
    have hlo' : n ≤ 3 * A.card := by simpa [hA_card] using hlo
    have hhi' : 3 * A.card ≤ 2 * n := by simpa [hA_card] using hhi
    obtain ⟨M, hMsub, hMind, hMcard⟩ :=
      exists_inducedMatching_of_rotationMap_expander R
        (Cslib.RotationMap.le_edgeExpansion_expander (Fin n)) A hlo' hhi'
    obtain ⟨emb, hembA, hembB, hemb_eval⟩ :=
      exists_emb_of_inducedMatching G (τ.posVars t) A (fun u ↦ by simp [A]) M hMsub hMind
    have hrank := two_pow_le_numGates_add_two_of_isDSDNNF D τ lam hτ.1 hD t ht emb
      hembA hembB (fun a b ↦ by rw [hDeval]; exact hemb_eval a b)
    have hgates := numGates_le_two_mul_card_mul_sdnnfWidth D τ hτ lam
    have hcomb : ((2 ^ M.card : ℕ) : ℝ) ≤ 2 * (n : ℝ) * (D.sdnnfWidth τ lam : ℝ) + 2 := by
      exact_mod_cast hrank.trans (Nat.add_le_add_right hgates 2)
    have hxsq := hmatch_pow M hMcard
    rw [div_le_iff₀ hn_pos]
    nlinarith

end MainSeparation

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete witness for `vtree_balanced_cut` and `length_validPosList_eq` on the 4-leaf balanced
vtree over `Fin 4`. -/
theorem vtree_balanced_cut_witness :
    let τ : Vtree (Fin 4) := .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))
    τ.validPosList.length = 7 ∧
    ∃ p ∈ τ.ValidPos,
    4 ≤ 3 * (((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∩ τ.posVars p).ncard ∧
    3 * (((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∩ τ.posVars p).ncard ≤ 8 := by
  intro τ
  have hlen : τ.validPosList.length = 7 := by
    rw [length_validPosList_eq]
    decide
  refine ⟨hlen, ?_⟩
  simpa using vtree_balanced_cut τ (by rw [Vtree.isValid_iff]; decide) Finset.univ
    (fun v _ ↦ by fin_cases v <;> simp [τ]) (by decide)

/-- Concrete witness for `padGraph`: padding `K₂` on `Fin 2` to `Fin 3` preserves the single edge
`{0, 1}` while leaving vertex `2` isolated. -/
theorem padGraph_fin3_witness :
    let G := padGraph (by decide : 2 ≤ 3) (⊤ : SimpleGraph (Fin 2))
    G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧ ¬ G.Adj 1 2 ∧
    (by classical exact graphMonotone2DNF G ![true, true, false] = true) ∧
    (by classical exact graphMonotone2DNF G ![true, false, true] = false) := by
  classical
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, hv, _⟩; omega
  · rintro ⟨_, hv, _⟩; omega
  · simp only [graphMonotone2DNF_eq_true_iff]
    exact ⟨0, 1, ⟨by decide, by decide, by decide⟩, rfl, rfl⟩
  · simp only [Bool.eq_false_iff, ne_eq, graphMonotone2DNF_eq_true_iff, not_exists, not_and]
    intro u v ⟨hu, hv, hadj⟩ h1 h2
    fin_cases u <;> fin_cases v
    · exact absurd (hadj rfl) False.elim
    · simp at h2
    · simp at hv
    · simp at h1
    · exact absurd (hadj rfl) False.elim
    · simp at hv
    · simp at hu
    · simp at hu
    · simp at hu

end Witnesses

end Papers.arxiv_2502_00434
