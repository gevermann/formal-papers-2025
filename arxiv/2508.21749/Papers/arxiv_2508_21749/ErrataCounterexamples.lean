module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749v3, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21749.RootedLowerBound
public import Papers.arxiv_2508_21749.UnrootedLowerBound
public import Papers.arxiv_2508_21749.UnrootedNetworks
import Papers.arxiv_2508_21749.RootedTreeEquiv
import Papers.arxiv_2508_21749.UnrootedTreeEquiv
import Mathlib.Tactic.FinCases

/-!
# Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2508.21749v3`)

Formalizes explicit counterexamples to local mathematical discrepancies in `main.tex`
(`arXiv:2508.21749v3`), together with joint non-vacuity witnesses for the main lower bounds and
asymptotic corollaries:
1. `erratum_obs_num_trees_counterexample`: refutes `obs:num-trees` (`main.tex:873-885`) when the
   implicit hypothesis `t ≤ (2 * n - 3)‼` is omitted (`n = 5`, `t = 106`).
2. `erratum_obs_u_num_trees_counterexample`: refutes `obs:u-num-trees` (`main.tex:984-996`) when
   the implicit hypothesis `t ≤ (2 * n - 5)‼` is omitted (`n = 6`, `t = 106`).
3. `erratum_prop_u_num_networks_arbitrary_spanning_tree`: constructs an explicit `8`-vertex
   leaf-connecting unrooted network (`n = 2`, `r = 3`) and an arbitrary spanning tree `T_s` with a
   nontrivial leaf- and `T_s`-fixing automorphism that permutes non-tree edges, witnessing the
   gap in Claim (a) of `prop:u-num-networks` (`main.tex:1106-1108`) resolved in
   `UnrootedNetworks.lean` by using a canonical Trémaux spanning tree `canonTremaux`.
4. `erratum_prop_u_num_trees_per_net_two_leaves`: witnesses the single-edge tree `K₂` at
   `n = 2`, `r = 0`, which has `1 < 2` leaf-incident edge and displays `1 > 2⁻¹` tree
   (`main.tex:1138-1159`).
5. Joint non-vacuity witnesses for `thm_r_bound`, `thm_u_r_bound`, `cor_t_const`,
   `cor_t_below_log`, `cor_t_log`, `cor_sub_root_log_trees_unrooted`,
   `cor_sublog_trees_unrooted`, and `cor_log_trees_unrooted`.
-/

public section

open Filter SimpleGraph
open scoped Nat Asymptotics

namespace Papers.arxiv_2508_21749

/-! ### 1. Missing Upper Bound `t ≤ (2 * n - 3)‼` and `t ≤ (2 * n - 5)‼` Counterexamples -/

section TreeSetCountCounterexamples

/-- Counterexample to Observation 8 (`obs:num-trees`, `main.tex:873-885`) without
`t ≤ (2 * n - 3)‼`: at `n = 5` and `t = 106`, there are `0` `t`-element subsets of
`RootedTree 5`, strictly less than `(5 / 2) ^ (106 * 5) / 106 ^ 106`. -/
theorem erratum_obs_num_trees_counterexample :
    let n : ℕ := 5
    let t : ℕ := 106
    1 ≤ t ∧ 5 ≤ n ∧
      (Fintype.card {Tset : Finset (RootedTree n) // Tset.card = t} : ℝ) <
        ((n : ℝ) / 2) ^ (t * n) / (t : ℝ) ^ t := by
  intro n t
  have hcard : Fintype.card {Tset : Finset (RootedTree n) // Tset.card = t} = 0 := by
    rw [Fintype.card_finset_len, card_rootedTree (by omega)]
    have h7 : (2 * n - 3)‼ = 105 := by decide
    rw [h7, Nat.choose_eq_zero_of_lt (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  rw [hcard, Nat.cast_zero]
  positivity

/-- Counterexample to Observation 13 (`obs:u-num-trees`, `main.tex:984-996`) without
`t ≤ (2 * n - 5)‼`: at `n = 6` and `t = 106`, there are `0` `t`-element subsets of
`UnrootedTree 6`, strictly less than `((6 - 1) / 2) ^ (106 * (6 - 1)) / 106 ^ 106`. -/
theorem erratum_obs_u_num_trees_counterexample :
    let n : ℕ := 6
    let t : ℕ := 106
    1 ≤ t ∧ 6 ≤ n ∧
      (Fintype.card {Tset : Finset (UnrootedTree n) // Tset.card = t} : ℝ) <
        (((n : ℝ) - 1) / 2) ^ (t * (n - 1)) / (t : ℝ) ^ t := by
  intro n t
  have hcard : Fintype.card {Tset : Finset (UnrootedTree n) // Tset.card = t} = 0 := by
    rw [Fintype.card_finset_len, card_unrootedTree (by omega)]
    have h7 : (2 * n - 5)‼ = 105 := by decide
    rw [h7, Nat.choose_eq_zero_of_lt (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  rw [hcard, Nat.cast_zero]
  positivity

end TreeSetCountCounterexamples

/-! ### 2. Arbitrary Spanning-Tree Rigidity Counterexample (`prop:u-num-networks` Claim (a)) -/

section SpanningTreeRigidityCounterexample

private def ceTreeBool (a b : Fin 8) : Bool :=
  match a.1, b.1 with
  | 0, 2 | 2, 0 => true
  | 2, 3 | 3, 2 => true
  | 3, 1 | 1, 3 => true
  | 2, 4 | 4, 2 => true
  | 3, 5 | 5, 3 => true
  | 4, 6 | 6, 4 => true
  | 4, 7 | 7, 4 => true
  | _, _ => false

private def ceExtraBool (a b : Fin 8) : Bool :=
  match a.1, b.1 with
  | 5, 6 | 6, 5 => true
  | 5, 7 | 7, 5 => true
  | 6, 7 | 7, 6 => true
  | _, _ => false

private def ceTreeAdj : SimpleGraph (Fin 8) where
  Adj a b := ceTreeBool a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def ceNetAdj : SimpleGraph (Fin 8) where
  Adj a b := (ceTreeBool a b || ceExtraBool a b) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel ceTreeAdj.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (ceTreeBool a b = true))

private instance : DecidableRel ceNetAdj.Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((ceTreeBool a b || ceExtraBool a b) = true))

private lemma ceTreeAdj_le : ceTreeAdj ≤ ceNetAdj := by
  intro a b h; change (ceTreeBool a b || ceExtraBool a b) = true; rw [h]; rfl

private lemma ceTreeAdj_isTree : ceTreeAdj.IsTree := by
  have h02 : ceTreeAdj.Adj 0 2 := by decide
  have h23 : ceTreeAdj.Adj 2 3 := by decide
  have h31 : ceTreeAdj.Adj 3 1 := by decide
  have h24 : ceTreeAdj.Adj 2 4 := by decide
  have h35 : ceTreeAdj.Adj 3 5 := by decide
  have h46 : ceTreeAdj.Adj 4 6 := by decide
  have h47 : ceTreeAdj.Adj 4 7 := by decide
  have hreach : ∀ v : Fin 8, ceTreeAdj.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .rfl
    · exact h02.reachable.trans (h23.reachable.trans h31.reachable)
    · exact h02.reachable
    · exact h02.reachable.trans h23.reachable
    · exact h02.reachable.trans h24.reachable
    · exact h02.reachable.trans (h23.reachable.trans h35.reachable)
    · exact h02.reachable.trans (h24.reachable.trans h46.reachable)
    · exact h02.reachable.trans (h24.reachable.trans h47.reachable)
  have hconn : ceTreeAdj.Connected :=
    SimpleGraph.Connected.mk (nonempty := ⟨0⟩) fun u v ↦ (hreach u).symm.trans (hreach v)
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  convert (by decide : ceTreeAdj.edgeFinset.card + 1 = Fintype.card (Fin 8))

private def ceNetLab (v : Fin 8) : ℕ :=
  match v.1 with | 0 => 1 | 1 => 2 | _ => 0

private lemma ceNetAdj_deg (v : Fin 8) : ceNetAdj.degree v = if v.1 < 2 then 1 else 3 := by
  fin_cases v <;> decide

private def ceNetRaw : RawUnrootedNetwork 2 (Fin 8) where
  adj := ceNetAdj
  leafLab := ceNetLab
  connected := ceTreeAdj_isTree.connected.mono ceTreeAdj_le
  leaf_iff_degree_one v := by
    have h : ceNetLab v ≠ 0 ↔ ceNetAdj.degree v = 1 := by
      rw [ceNetAdj_deg v]; fin_cases v <;> decide
    convert h
  internal_three_le_degree v hv := by
    have h : 3 ≤ ceNetAdj.degree v := by
      rw [ceNetAdj_deg v]; fin_cases v <;> simp_all [ceNetLab]
    convert h
  binary_degree v := by
    have h : ceNetAdj.degree v ≤ 3 := by
      rw [ceNetAdj_deg v]; split_ifs <;> omega
    convert h
  leafLab_le v := by fin_cases v <;> decide
  existsUnique_leafLab k hk1 hk2 := by
    interval_cases k
    · exact ⟨0, rfl, fun v hv ↦ by fin_cases v <;> simp_all [ceNetLab]⟩
    · exact ⟨1, rfl, fun v hv ↦ by fin_cases v <;> simp_all [ceNetLab]⟩

private lemma ceNetRaw_reticCount : ceNetRaw.reticCount = 3 := by
  have hdec : ceNetAdj.edgeFinset.card + 1 - Fintype.card (Fin 8) = 3 := by decide
  have hcard : ∀ [inst : Fintype ceNetRaw.adj.edgeSet],
      (@SimpleGraph.edgeFinset (Fin 8) ceNetRaw.adj inst).card = ceNetAdj.edgeFinset.card := by
    intro inst
    exact Finset.card_bij (fun e _ ↦ e)
      (fun e he ↦ by rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact he)
      (fun _ _ _ _ h ↦ h)
      (fun e he ↦ ⟨e, by rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact he, rfl⟩)
  classical
  rw [ceNetRaw.reticCount_eq, hcard, hdec]

private lemma ceNetRaw_isLeafConnecting : ceNetRaw.IsLeafConnecting := by
  let w₁ : ceNetAdj.Walk 0 1 :=
    .cons (v := 2) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil))
  let w₂ : ceNetAdj.Walk 0 1 :=
    .cons (v := 2) (by decide) (.cons (v := 4) (by decide) (.cons (v := 6) (by decide)
      (.cons (v := 5) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil)))))
  let w₃ : ceNetAdj.Walk 0 1 :=
    .cons (v := 2) (by decide) (.cons (v := 4) (by decide) (.cons (v := 7) (by decide)
      (.cons (v := 5) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil)))))
  let w₄ : ceNetAdj.Walk 0 1 :=
    .cons (v := 2) (by decide) (.cons (v := 4) (by decide) (.cons (v := 6) (by decide)
      (.cons (v := 7) (by decide) (.cons (v := 5) (by decide)
        (.cons (v := 3) (by decide) (.cons (by decide) .nil))))))
  have hw_cov : ∀ u v : Fin 8, ceNetAdj.Adj u v →
      s(u, v) ∈ w₁.edges ∨ s(u, v) ∈ w₂.edges ∨ s(u, v) ∈ w₃.edges ∨ s(u, v) ∈ w₄.edges := by
    decide
  have hw₁_p : w₁.IsPath := by rw [Walk.isPath_def]; decide
  have hw₂_p : w₂.IsPath := by rw [Walk.isPath_def]; decide
  have hw₃_p : w₃.IsPath := by rw [Walk.isPath_def]; decide
  have hw₄_p : w₄.IsPath := by rw [Walk.isPath_def]; decide
  rw [RawUnrootedNetwork.isLeafConnecting_def]
  intro e he
  dsimp only [ceNetRaw] at he ⊢
  refine Sym2.inductionOn e (fun u v (huv : ceNetAdj.Adj u v) ↦ ?_) he
  rcases hw_cov u v huv with h1 | h2 | h3 | h4
  · exact ⟨0, 1, by decide, by decide, w₁, hw₁_p, h1⟩
  · exact ⟨0, 1, by decide, by decide, w₂, hw₂_p, h2⟩
  · exact ⟨0, 1, by decide, by decide, w₃, hw₃_p, h3⟩
  · exact ⟨0, 1, by decide, by decide, w₄, hw₄_p, h4⟩

/-- Counterexample to the arbitrary spanning-tree rigidity step in Claim (a) of Proposition 14
(`prop:u-num-networks`, `main.tex:1106-1108`): on an `8`-vertex leaf-connecting unrooted network
(`n = 2`, `r = 3`), there exist a spanning tree `T_s` and a leaf-preserving network automorphism
`iso` fixing `T_s` edgewise while permuting non-tree edges. -/
theorem erratum_prop_u_num_networks_arbitrary_spanning_tree :
    ∃ (N : RawUnrootedNetwork 2 (Fin 8)) (T_s : SimpleGraph (Fin 8))
      (iso : RawUnrootedNetwork.Iso N N),
      N.reticCount = 3 ∧ N.IsLeafConnecting ∧ T_s ≤ N.adj ∧ T_s.IsTree ∧
        (∀ u v, T_s.Adj u v ↔ T_s.Adj (iso.toSimpleGraphIso u) (iso.toSimpleGraphIso v)) ∧
        ∃ e ∈ nonTreeEdges N T_s, Sym2.map iso.toSimpleGraphIso e ≠ e := by
  let swap67 : Equiv.Perm (Fin 8) := Equiv.swap 6 7
  have hnet_eq : ∀ u v : Fin 8, ceNetAdj.Adj u v ↔ ceNetAdj.Adj (swap67 u) (swap67 v) := by
    decide
  have htree_eq : ∀ u v : Fin 8, ceTreeAdj.Adj u v ↔ ceTreeAdj.Adj (swap67 u) (swap67 v) := by
    decide
  have hlab_eq : ∀ v : Fin 8, ceNetLab (swap67 v) = ceNetLab v := by decide
  let iso : RawUnrootedNetwork.Iso ceNetRaw ceNetRaw :=
    { toSimpleGraphIso := ⟨swap67, fun {a b} ↦ (hnet_eq a b).symm⟩
      leafLab_map := hlab_eq }
  have he_mem : s((5 : Fin 8), 6) ∈ nonTreeEdges ceNetRaw ceTreeAdj :=
    mem_nonTreeEdges.mpr ⟨by change ceNetAdj.Adj 5 6; decide,
      by change ¬ ceTreeAdj.Adj 5 6; decide⟩
  have he_ne : Sym2.map iso.toSimpleGraphIso s((5 : Fin 8), 6) ≠ s((5 : Fin 8), 6) := by
    change Sym2.map swap67 s((5 : Fin 8), 6) ≠ s((5 : Fin 8), 6); decide
  exact ⟨ceNetRaw, ceTreeAdj, iso, ceNetRaw_reticCount, ceNetRaw_isLeafConnecting,
    ceTreeAdj_le, ceTreeAdj_isTree, htree_eq, s((5 : Fin 8), 6), he_mem, he_ne⟩

end SpanningTreeRigidityCounterexample

/-! ### 3. Two-Leaf Tree `K₂` Counterexample (`prop:u-num-trees-per-net` at `n = 2`, `r = 0`) -/

section TwoLeafSpanningCounterexample

private def k2Adj : SimpleGraph (Fin 2) where
  Adj a b := a ≠ b
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance : DecidableRel k2Adj.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b))

private def k2Lab (v : Fin 2) : ℕ := v.1 + 1

private lemma k2Adj_deg (v : Fin 2) : k2Adj.degree v = 1 := by
  fin_cases v <;> decide

private def k2Raw : RawUnrootedNetwork 2 (Fin 2) where
  adj := k2Adj
  leafLab := k2Lab
  connected := SimpleGraph.Connected.mk (nonempty := ⟨0⟩) fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact .rfl
  leaf_iff_degree_one v := by
    have h : k2Lab v ≠ 0 ↔ k2Adj.degree v = 1 := by
      rw [k2Adj_deg v]; fin_cases v <;> decide
    convert h
  internal_three_le_degree v hv := by fin_cases v <;> simp [k2Lab] at hv
  binary_degree v := by
    have h : k2Adj.degree v ≤ 3 := by rw [k2Adj_deg v]; omega
    convert h
  leafLab_le v := by fin_cases v <;> decide
  existsUnique_leafLab k hk1 hk2 := by
    interval_cases k
    · exact ⟨0, rfl, fun v hv ↦ by fin_cases v <;> simp_all [k2Lab]⟩
    · exact ⟨1, rfl, fun v hv ↦ by fin_cases v <;> simp_all [k2Lab]⟩

private lemma k2Raw_reticCount : k2Raw.reticCount = 0 := by
  have hdec : k2Adj.edgeFinset.card + 1 - Fintype.card (Fin 2) = 0 := by decide
  have hcard : ∀ [inst : Fintype k2Raw.adj.edgeSet],
      (@SimpleGraph.edgeFinset (Fin 2) k2Raw.adj inst).card = k2Adj.edgeFinset.card := by
    intro inst
    exact Finset.card_bij (fun e _ ↦ e)
      (fun e he ↦ by rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact he)
      (fun _ _ _ _ h ↦ h)
      (fun e he ↦ ⟨e, by rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact he, rfl⟩)
  classical
  rw [k2Raw.reticCount_eq, hcard, hdec]

/-- Counterexample to Proposition 15 (`prop:u-num-trees-per-net`, `main.tex:1138-1159`) at
`n = 2`, `r = 0`: the single-edge tree `K₂` (`UnrootedNetwork 2 0`) has only `1 < 2`
leaf-incident edge and displays `1` tree on `2` leaves, strictly exceeding
`(2 : ℝ) ^ ((2 : ℤ) + 3 * 0 - 3) = 1 / 2`. -/
theorem erratum_prop_u_num_trees_per_net_two_leaves :
    ∃ (N : RawUnrootedNetwork 2 (Fin 2)) (hret : N.reticCount = 0),
      (∀ [inst : Fintype N.adj.edgeSet],
        (@SimpleGraph.edgeFinset (Fin 2) N.adj inst).card = 1) ∧
      1 ≤ (by classical exact
        (Finset.univ.filter fun T : UnrootedTree 2 ↦ (UnrootedNetwork.mk N hret).Displays T).card) ∧
      (2 : ℝ) ^ ((2 : ℤ) + 3 * 0 - 3) < (by classical exact
        ((Finset.univ.filter fun T : UnrootedTree 2 ↦
          (UnrootedNetwork.mk N hret).Displays T).card : ℝ)) := by
  have hdec : k2Adj.edgeFinset.card = 1 := by decide
  classical
  let T : UnrootedTree 2 := UnrootedNetwork.mk k2Raw k2Raw_reticCount
  have hmem : T ∈ Finset.univ.filter fun T' : UnrootedTree 2 ↦ T.Displays T' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ T, UnrootedTree.displays_self T⟩
  have hcard_ge1 : 1 ≤ (Finset.univ.filter fun T' : UnrootedTree 2 ↦ T.Displays T').card :=
    Finset.card_pos.mpr ⟨T, hmem⟩
  have hreal : (2 : ℝ) ^ ((2 : ℤ) + 3 * 0 - 3) <
      ((Finset.univ.filter fun T' : UnrootedTree 2 ↦ T.Displays T').card : ℝ) := by
    have h1 : (1 : ℝ) ≤
        ((Finset.univ.filter fun T' : UnrootedTree 2 ↦ T.Displays T').card : ℝ) := by
      exact_mod_cast hcard_ge1
    norm_num; linarith
  have hedge : ∀ [inst : Fintype k2Raw.adj.edgeSet],
      (@SimpleGraph.edgeFinset (Fin 2) k2Raw.adj inst).card = 1 := by
    intro inst
    have hbij : (@SimpleGraph.edgeFinset (Fin 2) k2Raw.adj inst).card = k2Adj.edgeFinset.card :=
      Finset.card_bij (fun e _ ↦ e)
        (fun e he ↦ by rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact he)
        (fun _ _ _ _ h ↦ h)
        (fun e he ↦ ⟨e, by rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact he, rfl⟩)
    exact hbij.trans hdec
  exact ⟨k2Raw, k2Raw_reticCount, hedge, hcard_ge1, hreal⟩

end TwoLeafSpanningCounterexample

/-! ### 4. Joint Non-Vacuity Witnesses for Main Lower Bounds and Corollaries -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for `thm_r_bound` (`n = 6`, `t = 1`). -/
theorem thm_r_bound_nonvacuous :
    6 ≤ 6 ∧ 1 ≤ 1 ∧
      ((minRootedRetic 6 1 : ℝ) >
        ((1 - 1 : ℝ) * 6 * Real.logb 2 6 - 6 * 1 * 6 - 1 * Real.logb 2 1) /
          (Real.logb 2 6 + 1 + Real.logb 2 1)) :=
  ⟨le_rfl, le_rfl, by simpa only [Nat.cast_one, Nat.cast_ofNat] using
    (thm_r_bound (n := 6) (t := 1) le_rfl le_rfl).1⟩

/-- Joint non-vacuity witness for `thm_u_r_bound` (`n = 6`, `t = 1`). -/
theorem thm_u_r_bound_nonvacuous :
    6 ≤ 6 ∧ 1 ≤ 1 ∧
      ((minUnrootedRetic 6 1 : ℝ) >
        ((1 - 1 : ℝ) * 6 * Real.logb 2 6 -
            1 * (8 * 6 + Real.logb 2 6 + Real.logb 2 1 - 1)) /
          (Real.logb 2 6 + 3 * 1 + Real.logb 2 1)) :=
  ⟨le_rfl, le_rfl, by simpa only [Nat.cast_one, Nat.cast_ofNat] using
    (thm_u_r_bound (n := 6) (t := 1) le_rfl le_rfl).1⟩

private lemma one_isLittleO_logb2 :
    (fun _ : ℕ ↦ ((1 : ℕ) : ℝ)) =o[atTop] fun n ↦ Real.logb 2 n := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.logb 2 n) atTop atTop := by
    simpa only [Real.logb, Function.comp_def] using
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hlim.eventually_ge_atTop (1 / c)] with n hn
  rw [Nat.cast_one, norm_one, Real.norm_of_nonneg (le_trans (by positivity) hn)]
  exact (div_le_iff₀' hc).mp hn

private lemma one_isLittleO_sqrt_logb2 :
    (fun _ : ℕ ↦ ((1 : ℕ) : ℝ)) =o[atTop] fun n ↦ Real.sqrt (Real.logb 2 n) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.logb 2 n)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ by
      have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 n) atTop atTop := by
        simpa only [Real.logb, Function.comp_def] using
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
            (Real.log_pos (by norm_num))
      filter_upwards [hlog.eventually_ge_atTop (max B 0 ^ 2)] with n hn
      exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hn)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hlim.eventually_ge_atTop (1 / c)] with n hn
  rw [Nat.cast_one, norm_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_iff₀' hc).mp hn

/-- Joint non-vacuity witness for the rooted asymptotic corollaries (`cor_t_const`,
`cor_t_below_log`, and `cor_t_log` at `t := fun _ ↦ 1`, `c := 1`). -/
theorem rooted_corollaries_nonvacuous :
    (∃ err : ℕ → ℝ, err =o[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (RootedTree n), S.card = 1 ∧
        ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((1 : ℝ) - 1) * n - err n ≤ r) ∧
    (∃ err : ℕ → ℝ, err =o[atTop] (fun n ↦ ((1 : ℕ) : ℝ) * n) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (RootedTree n), S.card = 1 ∧
        ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((1 : ℝ) - 1) * n - err n ≤ r) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∃ S : Finset (RootedTree n), S.card = ⌊1 * Real.logb 2 n⌋₊ ∧
      ∀ r (N : RootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        (1 / (1 + 1) - ε) * n * Real.logb 2 n < r) :=
  ⟨by simpa only [Nat.cast_one] using cor_t_const one_isLittleO_sqrt_logb2,
    by simpa only [Nat.cast_one] using cor_t_below_log one_isLittleO_logb2,
    (cor_t_log (c := 1) zero_lt_one).2.1⟩

/-- Joint non-vacuity witness for the unrooted asymptotic corollaries
(`cor_sub_root_log_trees_unrooted`, `cor_sublog_trees_unrooted`, and `cor_log_trees_unrooted`
at `t := fun _ ↦ 1`, `c := 1`). -/
theorem unrooted_corollaries_nonvacuous :
    (∃ err : ℕ → ℝ, err =o[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (UnrootedTree n), S.card = 1 ∧
        ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((1 : ℝ) - 1) * n - err n ≤ r) ∧
    (∃ err : ℕ → ℝ, err =o[atTop] (fun n ↦ ((1 : ℕ) : ℝ) * n) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (UnrootedTree n), S.card = 1 ∧
        ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
          ((1 : ℝ) - 1) * n - err n ≤ r) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∃ S : Finset (UnrootedTree n), S.card = ⌊1 * Real.logb 2 n⌋₊ ∧
      ∀ r (N : UnrootedNetwork n r), (∀ T ∈ S, N.Displays T) →
        (1 / (3 * 1 + 1) - ε) * n * Real.logb 2 n < r) :=
  ⟨by simpa only [Nat.cast_one] using cor_sub_root_log_trees_unrooted one_isLittleO_sqrt_logb2,
    by simpa only [Nat.cast_one] using cor_sublog_trees_unrooted one_isLittleO_logb2,
    (cor_log_trees_unrooted (c := 1) zero_lt_one).2.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2508_21749
