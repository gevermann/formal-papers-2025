module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2504_11656.AdditiveUpperBound
public import Papers.arxiv_2504_11656.GoodCycles
public import Papers.arxiv_2504_11656.WitnessedUpperBound

/-!
# Tightness Constructions, Critical-Exponent Bounds, and Cycle-Spectrum Open Problems

This module completes the cross-section synthesis and concluding results of Di Braccio,
Katsamaktsis, Ma, Malekshahian, and Zhao, *Leaf-to-leaf paths and cycles in degree-critical
graphs* (arXiv:2504.11656):

1. **Radially symmetric 1--3 trees (`radialOneThreeTree`)**: for every depth `d ≥ 1`, the 1--3 tree
   obtained by joining a central root to the roots of three perfect binary trees on `d` layers has
   `3 * 2 ^ d - 2` vertices and exact leaf-to-leaf path-length set `{0, 2, 4, ..., 2 * d}` of
   cardinality `d + 1`. For every `d ≥ 2`, `d + 1 < log₂(3 * 2 ^ d - 2)`, refuting the uncorrected
   `log₂ n` formulation of Conjecture 6.3 of Narins–Pokrovskiy–Szabó while witnessing tightness of
   the corrected bound `log₂(n + 2) - 1` up to `< 1`.
2. **Two-sided bounds on the short-path critical exponent `c*` (`shortPathCritExponent`)**:
   combining `two_thirds_le_shortPathCritExponent` with
   `exists_oneThreeTree_leafToLeafPathLengthsIn_le` establishes
   `2 / 3 ≤ shortPathCritExponent ≤ upperBoundExponent < 1`.
3. **Cycle-spectrum open problems**: connects the unconditional logarithmic cycle-count bound for
   degree `3`-critical graphs with `SimpleGraph.NarinsPokrovskiySzaboManyCyclesConjecture` and
   records the unboundedness of distinct cycle lengths under
   `SimpleGraph.NarinsPokrovskiySzaboEvenCyclesConjecture`.

## Main declarations

- `radialOneThreeTree`, `card_radialOneThreeTree_verts`, `isTree_radialOneThreeTree`,
  `isOneThreeTree_radialOneThreeTree`, `leafToLeafPathLengths_radialOneThreeTree`,
  `card_leafToLeafPathLengths_radialOneThreeTree`,
  `card_leafToLeafPathLengths_radialOneThreeTree_lt_logb`
- `shortPathCritExponent_le_upperBoundExponent`, `shortPathCritExponent_bounds`
- `narinsPokrovskiySzaboEvenCyclesConjecture_implies_unbounded_cycleLengths`

## Source correspondence

Corresponds to `main.tex`:
- Conjecture `\label{conj:manycycles}` (lines 118–122):
  `SimpleGraph.NarinsPokrovskiySzaboManyCyclesConjecture`,
  `exists_const_logb_le_card_cycleLengths_three`.
- Counterexample to uncorrected Conjecture 6.3 and tightness of `\label{conj:anylengths}`
  (line 144): `radialOneThreeTree`, `leafToLeafPathLengths_radialOneThreeTree`,
  `card_leafToLeafPathLengths_radialOneThreeTree`,
  `card_leafToLeafPathLengths_radialOneThreeTree_lt_logb`.
- Section 5 (`\label{sec:conclud}`, lines 992–1004):
  `shortPathCritExponent_le_upperBoundExponent`, `shortPathCritExponent_bounds`.
- Problem `\label{pb:allcycles}` (lines 1009–1011):
  `SimpleGraph.NarinsPokrovskiySzaboEvenCyclesConjecture`,
  `narinsPokrovskiySzaboEvenCyclesConjecture_implies_unbounded_cycleLengths`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11656

open SimpleGraph

/-! ### 1. Radially Symmetric 1--3 Trees and Tightness of `\label{conj:anylengths}` -/

section RadialOneThreeTree

/-- Radially symmetric 1--3 tree of depth `d` on `Option (Fin 3 × Fin (2 ^ d - 1))`: a root `none`
joined to the roots `(j, 0)` of three disjoint copies of `binHeapTree (2 ^ d - 1)`. -/
def radialOneThreeTree (d : ℕ) : SimpleGraph (Option (Fin 3 × Fin (2 ^ d - 1))) where
  Adj
    | none, none => False
    | none, some (_, y) => y.val = 0
    | some (_, x), none => x.val = 0
    | some (i, x), some (j, y) => i = j ∧ (binHeapTree (2 ^ d - 1)).Adj x y
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun
    | none => by simp
    | some (_, x) => fun h ↦ (binHeapTree (2 ^ d - 1)).loopless.irrefl x h.2⟩

theorem radialOneThreeTree_adj_iff (d : ℕ) (u v : Option (Fin 3 × Fin (2 ^ d - 1))) :
    (radialOneThreeTree d).Adj u v ↔ match u, v with
      | none, none => False
      | none, some (_, y) => y.val = 0
      | some (_, x), none => x.val = 0
      | some (i, x), some (j, y) => i = j ∧ (binHeapTree (2 ^ d - 1)).Adj x y := by
  rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩ <;> rfl

/-- Decidable adjacency instance for `radialOneThreeTree d`. -/
instance instDecidableRelRadialOneThreeTreeAdj (d : ℕ) :
    DecidableRel (radialOneThreeTree d).Adj := fun u v ↦ by
  rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩ <;>
    rw [radialOneThreeTree_adj_iff] <;> dsimp <;> infer_instance

/-- For `d ≥ 1`, `radialOneThreeTree d` has `3 * 2 ^ d - 2` vertices. -/
theorem card_radialOneThreeTree_verts {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (Option (Fin 3 × Fin (2 ^ d - 1))) = 3 * 2 ^ d - 2 := by
  have hpow : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hd)
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  omega

private abbrev radialBranchHom (d : ℕ) (j : Fin 3) :
    binHeapTree (2 ^ d - 1) →g radialOneThreeTree d :=
  ⟨fun x ↦ some (j, x), fun h ↦ ⟨rfl, h⟩⟩

private lemma one_le_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) : 1 ≤ 2 ^ d - 1 := by
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd; simp at this; omega

/-- For `d ≥ 1`, `radialOneThreeTree d` is a tree. -/
theorem isTree_radialOneThreeTree {d : ℕ} (hd : 1 ≤ d) : (radialOneThreeTree d).IsTree := by
  have hk1 : 1 ≤ 2 ^ d - 1 := one_le_two_pow_sub_one hd
  have hpow : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hd)
  have hTb := isTree_binHeapTree hk1
  have : Nonempty (Option (Fin 3 × Fin (2 ^ d - 1))) := ⟨none⟩
  have hreach : ∀ u : Option (Fin 3 × Fin (2 ^ d - 1)),
      (radialOneThreeTree d).Reachable none u := by
    rintro (_ | ⟨j, x⟩)
    · exact Reachable.refl _
    · have hadj : (radialOneThreeTree d).Adj none (some (j, ⟨0, hk1⟩)) := rfl
      exact (Adj.reachable hadj).trans
        ⟨(hTb.uniquePath ⟨0, hk1⟩ x).map (radialBranchHom d j)⟩
  refine isTree_iff_connected_and_card.mpr
    ⟨Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v), ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_radialOneThreeTree_verts hd]
  let S : Finset (Option (Fin 3 × Fin (2 ^ d - 1))) := Finset.univ.erase none
  have hcardS : S.card = 3 * 2 ^ d - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ none), Finset.card_univ,
      card_radialOneThreeTree_verts hd]
    omega
  suffices (radialOneThreeTree d).edgeFinset.card = S.card by omega
  let parent : (Fin 3 × Fin (2 ^ d - 1)) → Option (Fin 3 × Fin (2 ^ d - 1)) := fun ⟨j, x⟩ ↦
    if x.val = 0 then none else some (j, ⟨(x.val + 1) / 2 - 1, by omega⟩)
  have hpadj : ∀ p : Fin 3 × Fin (2 ^ d - 1), (radialOneThreeTree d).Adj (parent p) (some p) := by
    rintro ⟨j, x⟩; dsimp [parent]; split_ifs with hx
    · rw [radialOneThreeTree_adj_iff]; exact hx
    · rw [radialOneThreeTree_adj_iff]; exact ⟨rfl, binHeapTree_adj.mpr (Or.inl (by dsimp; omega))⟩
  refine Eq.symm <| Finset.card_bij
    (fun u hu ↦ match u, hu with
      | some p, _ => s(parent p, some p)
      | none, hu => absurd rfl (Finset.mem_erase.mp hu).1)
    (fun u hu ↦ by
      rcases u with _ | p
      · exact absurd rfl (Finset.mem_erase.mp hu).1
      · exact mem_edgeFinset.mpr (hpadj p))
    (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    (fun e he ↦ ?_)
  · rcases u₁ with _ | ⟨j₁, x₁⟩; · exact absurd rfl (Finset.mem_erase.mp hu₁).1
    rcases u₂ with _ | ⟨j₂, x₂⟩; · exact absurd rfl (Finset.mem_erase.mp hu₂).1
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · dsimp [parent] at h1 h2
      split_ifs at h1 h2; simp [Prod.ext_iff, Fin.ext_iff] at h1 h2
      omega
  · induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, radialOneThreeTree_adj_iff] at he
    rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩
    · exact he.elim
    · dsimp only at he
      refine ⟨some (j, y), Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, ?_⟩
      simp [parent, he]
    · dsimp only at he
      refine ⟨some (i, x), Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, ?_⟩
      simp [parent, he, Sym2.eq_swap]
    · dsimp only at he
      obtain ⟨rfl, hxy_adj⟩ := he
      rcases binHeapTree_adj.mp hxy_adj with hxy | hyx
      · have hy0 : y.val ≠ 0 := by omega
        refine ⟨some (i, y), Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, ?_⟩
        simp only [parent, hy0, ↓reduceIte]
        have hpx : (⟨(y.val + 1) / 2 - 1, by omega⟩ : Fin (2 ^ d - 1)) = x :=
          Fin.ext (by dsimp; omega)
        rw [hpx]
      · have hx0 : x.val ≠ 0 := by omega
        refine ⟨some (i, x), Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, ?_⟩
        simp only [parent, hx0, ↓reduceIte]
        have hpy : (⟨(x.val + 1) / 2 - 1, by omega⟩ : Fin (2 ^ d - 1)) = y :=
          Fin.ext (by dsimp; omega)
        rw [hpy, Sym2.eq_swap]

private lemma degree_radialOneThreeTree_none {d : ℕ} (hd : 1 ≤ d) :
    (radialOneThreeTree d).degree none = 3 := by
  have hk1 : 1 ≤ 2 ^ d - 1 := one_le_two_pow_sub_one hd
  rw [← card_neighborFinset_eq_degree]
  have heq : (radialOneThreeTree d).neighborFinset none =
      (Finset.univ : Finset (Fin 3)).map
        ⟨fun j ↦ some (j, ⟨0, hk1⟩), fun _ _ h ↦ (Prod.ext_iff.mp (Option.some.inj h)).1⟩ := by
    ext v; rcases v with _ | ⟨j, y⟩
    · simp
    · simp only [mem_neighborFinset, radialOneThreeTree_adj_iff, Finset.mem_map, Finset.mem_univ,
        true_and]
      exact ⟨fun hy ↦ ⟨j, congrArg some (Prod.ext rfl (Fin.ext (by dsimp; omega)))⟩,
        fun ⟨j', hj'⟩ ↦ by cases hj'; rfl⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma degree_radialOneThreeTree_some (d : ℕ) (j : Fin 3) (x : Fin (2 ^ d - 1)) :
    (radialOneThreeTree d).degree (some (j, x)) =
      (binHeapTree (2 ^ d - 1)).degree x + if x.val = 0 then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let emb : Fin (2 ^ d - 1) ↪ Option (Fin 3 × Fin (2 ^ d - 1)) :=
    ⟨fun y ↦ some (j, y), fun _ _ h ↦ (Prod.ext_iff.mp (Option.some.inj h)).2⟩
  let S := ((binHeapTree (2 ^ d - 1)).neighborFinset x).map emb
  have hnone : none ∉ S := by simp [S, emb]
  have heq : (radialOneThreeTree d).neighborFinset (some (j, x)) =
      if x.val = 0 then insert none S else S := by
    ext v; rcases v with _ | ⟨i, y⟩
    · split_ifs with hx <;> simp [S, emb, radialOneThreeTree_adj_iff, hx]
    · by_cases hij : i = j
      · subst hij
        have hmemS : some (i, y) ∈ S ↔ (binHeapTree (2 ^ d - 1)).Adj x y := by
          change emb y ∈ S ↔ _; rw [Finset.mem_map' emb, mem_neighborFinset]
        split_ifs <;> simp [radialOneThreeTree_adj_iff, hmemS]
      · have hnotS : some (i, y) ∉ S := by
          intro hm; obtain ⟨y', -, hy'⟩ := Finset.mem_map.mp hm
          exact hij (Prod.ext_iff.mp (Option.some.inj hy')).1.symm
        split_ifs <;> simp [radialOneThreeTree_adj_iff, hnotS, Ne.symm hij]
  rw [heq]
  split_ifs <;> [rw [Finset.card_insert_of_notMem hnone, Finset.card_map];
    rw [Finset.card_map, add_zero]]

/-- For every `d ≥ 1`, `radialOneThreeTree d` is a 1--3 tree. -/
theorem isOneThreeTree_radialOneThreeTree {d : ℕ} (hd : 1 ≤ d) :
    IsOneThreeTree (radialOneThreeTree d) := by
  have hk1 : 1 ≤ 2 ^ d - 1 := one_le_two_pow_sub_one hd
  refine isOneThreeTree_iff.mpr ⟨isTree_radialOneThreeTree hd, fun u ↦ ?_⟩
  rcases u with _ | ⟨j, x⟩
  · exact Or.inr (degree_radialOneThreeTree_none hd)
  · rw [degree_radialOneThreeTree_some]
    by_cases hx0 : x.val = 0
    · rw [show x = ⟨0, hk1⟩ from Fin.ext hx0, degree_binHeapTree_root hk1]
      dsimp only
      rcases eq_or_lt_of_le hd with rfl | hd2
      · simp
      · have hpow : 4 ≤ 2 ^ d :=
          le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hd2)
        right; split_ifs <;> omega
    · simp only [hx0, ↓reduceIte, add_zero]
      have hodd : (2 ^ d - 1) % 2 = 1 := by
        obtain ⟨m, hm⟩ := dvd_pow_self 2 (by omega : d ≠ 0)
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        rw [hm] at h1 ⊢; omega
      exact degree_binHeapTree_of_odd_of_ne_zero hodd hx0

private def radialDepth (d : ℕ) : Option (Fin 3 × Fin (2 ^ d - 1)) → ℕ
  | none => 0
  | some (_, x) => Nat.log 2 (x.val + 1) + 1

private lemma radialDepth_adj_parity {d : ℕ} {u v : Option (Fin 3 × Fin (2 ^ d - 1))}
    (h : (radialOneThreeTree d).Adj u v) :
    (radialDepth d u + radialDepth d v) % 2 = 1 := by
  rw [radialOneThreeTree_adj_iff] at h
  rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩
  · exact h.elim
  · dsimp only at h; simp [radialDepth, h]
  · dsimp only at h; simp [radialDepth, h]
  · dsimp only at h
    rcases binHeapTree_adj.mp h.2 with hxy | hyx
    · have hlog : Nat.log 2 (y.val + 1) = Nat.log 2 (x.val + 1) + 1 := by
        rw [Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega), hxy]
      dsimp [radialDepth]; omega
    · have hlog : Nat.log 2 (x.val + 1) = Nat.log 2 (y.val + 1) + 1 := by
        rw [Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega), hyx]
      dsimp [radialDepth]; omega

private lemma walk_length_mod_two_eq_radialDepth {d : ℕ}
    {u v : Option (Fin 3 × Fin (2 ^ d - 1))} (p : (radialOneThreeTree d).Walk u v) :
    p.length % 2 = (radialDepth d u + radialDepth d v) % 2 := by
  induction p with
  | nil => rw [Walk.length_nil]; omega
  | @cons a b c hadj q ih =>
    have hp := radialDepth_adj_parity hadj
    rw [Walk.length_cons]; omega

private lemma dist_none_leaf_radialOneThreeTree {d : ℕ} (hd : 1 ≤ d)
    {u : Option (Fin 3 × Fin (2 ^ d - 1))} (hu : u ∈ treeLeaves (radialOneThreeTree d)) :
    (radialOneThreeTree d).dist none u = d ∧ radialDepth d u = d := by
  have hk1 : 1 ≤ 2 ^ d - 1 := one_le_two_pow_sub_one hd
  have hTr := isTree_radialOneThreeTree hd
  have hTb := isTree_binHeapTree hk1
  rw [mem_treeLeaves_iff] at hu
  rcases u with _ | ⟨j, x⟩
  · rw [degree_radialOneThreeTree_none hd] at hu; omega
  · rw [degree_radialOneThreeTree_some] at hu
    have hx_deg : (binHeapTree (2 ^ d - 1)).degree x ≤ 1 := by split_ifs at hu <;> omega
    have hroot_dist := dist_binHeapTree_root_of_pow_sub_one hd hx_deg
    have hadj0 : (radialOneThreeTree d).Adj none ((radialBranchHom d j) ⟨0, hk1⟩) := rfl
    let q := (hTb.uniquePath ⟨0, hk1⟩ x).map (radialBranchHom d j)
    have hqp : (Walk.cons hadj0 q).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr
        ⟨(hTb.uniquePath_isPath _ x).map
            (fun _ _ h ↦ (Prod.ext_iff.mp (Option.some.inj h)).2),
          fun hm ↦ by
            rw [Walk.support_map, List.mem_map] at hm
            rcases hm with ⟨_, -, h⟩; simp [radialBranchHom] at h⟩
    have hdist : (radialOneThreeTree d).dist none ((radialBranchHom d j) x) = d := by
      rw [← hTr.uniquePath_length_eq_dist, ← hTr.uniquePath_eq_of_isPath hqp, Walk.length_cons,
        Walk.length_map, hTb.uniquePath_length_eq_dist, hroot_dist]
      omega
    rw [dist_binHeapTree_root] at hroot_dist
    exact ⟨hdist, by dsimp [radialDepth]; omega⟩

/-- For every `d ≥ 1`, the leaf-to-leaf path lengths of `radialOneThreeTree d` are precisely
`{0, 2, 4, ..., 2 * d}`. -/
theorem leafToLeafPathLengths_radialOneThreeTree {d : ℕ} (hd : 1 ≤ d) :
    leafToLeafPathLengths (radialOneThreeTree d) = (Finset.range (d + 1)).image (2 * ·) := by
  have h13 := isOneThreeTree_radialOneThreeTree hd
  have hsub : leafToLeafPathLengths (radialOneThreeTree d) ⊆
      (Finset.range (d + 1)).image (2 * ·) := by
    intro l hl
    obtain ⟨u, hu, v, hv, p, hp, rfl⟩ := mem_leafToLeafPathLengths_iff.mp hl
    obtain ⟨hdu, hdepu⟩ := dist_none_leaf_radialOneThreeTree hd hu
    obtain ⟨hdv, hdepv⟩ := dist_none_leaf_radialOneThreeTree hd hv
    have hmod := walk_length_mod_two_eq_radialDepth p
    rw [hdepu, hdepv] at hmod
    have heven : p.length % 2 = 0 := by omega
    have hlen_eq : p.length = (radialOneThreeTree d).dist u v := by
      rw [← h13.isTree.uniquePath_length_eq_dist, h13.isTree.uniquePath_eq_of_isPath hp]
    have hle : p.length ≤ 2 * d := by
      have htri := h13.isTree.connected.dist_triangle (u := u) (v := none) (w := v)
      rw [dist_comm (u := u) (v := none), hdu, hdv, ← hlen_eq] at htri; omega
    exact Finset.mem_image.mpr ⟨p.length / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hcard_img : ((Finset.range (d + 1)).image (2 * ·)).card = d + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  have hlow := h13.logb_le_card_leafToLeafPathLengths
  rw [card_radialOneThreeTree_verts hd] at hlow
  have hpow : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hd)
  have hcast : ((3 * 2 ^ d - 2 : ℕ) : ℝ) + 2 = 3 * (2 : ℝ) ^ d := by
    have h1 : (3 * 2 ^ d - 2) + 2 = 3 * 2 ^ d := by omega
    exact_mod_cast h1
  rw [hcast, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlow
  have hlog3 : 1 < Real.logb 2 (3 : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hd_lt : (d : ℝ) < ((leafToLeafPathLengths (radialOneThreeTree d)).card : ℝ) := by linarith
  have hd_le : d + 1 ≤ (leafToLeafPathLengths (radialOneThreeTree d)).card := by
    have : d < (leafToLeafPathLengths (radialOneThreeTree d)).card := by exact_mod_cast hd_lt
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img]; exact hd_le)

/-- For every `d ≥ 1`, `radialOneThreeTree d` has exactly `d + 1` distinct leaf-to-leaf path
lengths. -/
theorem card_leafToLeafPathLengths_radialOneThreeTree {d : ℕ} (hd : 1 ≤ d) :
    (leafToLeafPathLengths (radialOneThreeTree d)).card = d + 1 := by
  rw [leafToLeafPathLengths_radialOneThreeTree hd,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

/-- Counterexample to the uncorrected `log₂ n` bound for 1--3 trees: for every `d ≥ 2`, the
`(3 * 2 ^ d - 2)`-vertex 1--3 tree `radialOneThreeTree d` has strictly fewer than
`log₂(3 * 2 ^ d - 2)` distinct leaf-to-leaf path lengths. -/
theorem card_leafToLeafPathLengths_radialOneThreeTree_lt_logb {d : ℕ} (hd : 2 ≤ d) :
    ((leafToLeafPathLengths (radialOneThreeTree d)).card : ℝ) <
      Real.logb 2 (Fintype.card (Option (Fin 3 × Fin (2 ^ d - 1))) : ℝ) := by
  rw [card_leafToLeafPathLengths_radialOneThreeTree (by omega),
    card_radialOneThreeTree_verts (by omega)]
  have hpow4 : 4 ≤ 2 ^ d := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hd)
  have hlt_nat : 2 ^ (d + 1) < 3 * 2 ^ d - 2 := by rw [Nat.pow_succ]; omega
  calc ((d + 1 : ℕ) : ℝ)
      = Real.logb 2 ((2 : ℝ) ^ (d + 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ < Real.logb 2 ((3 * 2 ^ d - 2 : ℕ) : ℝ) :=
          Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast hlt_nat)

end RadialOneThreeTree

/-! ### 2. Two-Sided Bounds on the Short-Path Critical Exponent `c*` -/

section CriticalExponentBounds

/-- Upper bound `c* ≤ (2 - log₂ 10 / log₂ 13)⁻¹` on the short-path critical exponent. -/
theorem shortPathCritExponent_le_upperBoundExponent :
    shortPathCritExponent ≤ upperBoundExponent := by
  rw [shortPathCritExponent_def]
  refine csSup_le ⟨(2 : ℝ) / 3, two_thirds_mem_shortPathExponentSet⟩ fun c hc ↦ ?_
  by_contra hgt
  push Not at hgt
  obtain ⟨-, C, hC, hspec⟩ := mem_shortPathExponentSet_iff.mp hc
  let c₀ := upperBoundExponent
  have hdiff : 0 < c - c₀ := sub_pos.mpr hgt
  let N : ℕ := Nat.ceil ((500 / C) ^ (1 / (c - c₀))) + 2
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  obtain ⟨n₀, hn₀⟩ := hspec N hN1
  let n : ℕ := 2 * (max n₀ N + 1)
  have hn_even : Even n := ⟨max n₀ N + 1, by ring⟩
  obtain ⟨T, hdec, hT, -, hup⟩ :=
    exists_oneThreeTree_leafToLeafPathLengthsIn_le hN1 (by dsimp [n]; omega : 2 ≤ n) hn_even
  have hlow := @hn₀ n (by dsimp [n]; omega) hn_even T hdec hT
  have hN_gt : (500 / C) ^ (1 / (c - c₀)) < (N : ℝ) := by
    have h1 : (Nat.ceil ((500 / C) ^ (1 / (c - c₀))) : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have hdiv_lt : 500 / C < (N : ℝ) ^ (c - c₀) := by
    calc 500 / C = ((500 / C) ^ (1 / (c - c₀))) ^ (c - c₀) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
      _ < (N : ℝ) ^ (c - c₀) := Real.rpow_lt_rpow (by positivity) hN_gt hdiff
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrict : 500 * (N : ℝ) ^ c₀ < C * (N : ℝ) ^ c := by
    calc 500 * (N : ℝ) ^ c₀
        < (C * (N : ℝ) ^ (c - c₀)) * (N : ℝ) ^ c₀ :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀' hC).mp hdiv_lt) (Real.rpow_pos_of_pos hN_pos c₀)
      _ = C * ((N : ℝ) ^ (c - c₀) * (N : ℝ) ^ c₀) := by ring
      _ = C * (N : ℝ) ^ c := by
          rw [← Real.rpow_add hN_pos, sub_add_cancel]
  linarith

/-- Complete two-sided bounds `2 / 3 ≤ c* ≤ (2 - log₂ 10 / log₂ 13)⁻¹ < 1` on `c*`. -/
theorem shortPathCritExponent_bounds :
    (2 : ℝ) / 3 ≤ shortPathCritExponent ∧
      shortPathCritExponent ≤ upperBoundExponent ∧
      upperBoundExponent < 1 :=
  ⟨two_thirds_le_shortPathCritExponent, shortPathCritExponent_le_upperBoundExponent,
    upperBoundExponent_lt_one⟩

end CriticalExponentBounds

/-! ### 3. Cycle-Spectrum Open Problems -/

section CycleOpenProblems

/-- Assuming `SimpleGraph.NarinsPokrovskiySzaboEvenCyclesConjecture`, there exists a function
`B : ℕ → ℕ` tending to infinity such that every `n`-vertex degree `3`-critical graph (`4 ≤ n`)
contains at least `B n` distinct cycle lengths. -/
theorem narinsPokrovskiySzaboEvenCyclesConjecture_implies_unbounded_cycleLengths
    (h : SimpleGraph.NarinsPokrovskiySzaboEvenCyclesConjecture) :
    ∃ B : ℕ → ℕ, Filter.Tendsto B Filter.atTop Filter.atTop ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        4 ≤ n → IsDegreeCritical 3 G → B n ≤ (cycleLengths G).card := by
  obtain ⟨C, hClim, hC⟩ := SimpleGraph.narinsPokrovskiySzaboEvenCyclesConjecture_iff.mp h
  refine ⟨fun n ↦ C n - 1, Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_, fun n G _ hn4 hG ↦ ?_⟩
  · obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hClim (M + 1)
    exact ⟨N₀, fun n hn ↦ by have := hN₀ n hn; omega⟩
  · have hsub : (Finset.Icc 2 (C n)).image (2 * ·) ⊆ cycleLengths G := by
      intro l hl
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hm2, hmC⟩ := Finset.mem_Icc.mp hm
      exact hC n G hn4 hG m hm2 hmC
    have hcard : ((Finset.Icc 2 (C n)).image (2 * ·)).card = C n - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ heq ↦ by omega), Nat.card_Icc]
      omega
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    exact hle

end CycleOpenProblems

end Papers.arxiv_2504_11656
