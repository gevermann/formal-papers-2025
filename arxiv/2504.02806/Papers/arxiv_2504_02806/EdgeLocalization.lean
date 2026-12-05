module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Turán's Theorem", arXiv:2504.02806,
   https://arxiv.org/abs/2504.02806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02806.TuranBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Based Localization of Turán's Theorem

This module formalizes the edge-localized Turán theorem of Bradač (2022) and Malec–Tompkins
(2023) (`\label{thm:GTuran}` and Remark 1.6 in *Vertex-Based Localization of Turán's Theorem*,
`arXiv:2504.02806`), proved under standard Lean axioms.

## Main declarations

- `edgeCliqueWeight`: the maximum order `r` of a clique in `G` containing `e` (`0` if none),
  together with its API (`edgeCliqueWeight_def`, `two_le_edgeCliqueWeight_of_mem_edgeFinset`,
  `exists_isNClique_edgeCliqueWeight`, `le_edgeCliqueWeight_of_isNClique`,
  `edgeCliqueWeight_le_cliqueNum`, `edgeCliqueWeight_eq_cliqueNum_of_isNClique`,
  `edgeCliqueWeight_induce_le`, `edgeCliqueWeight_congr`, `edgeCliqueWeight_turanGraph`).
- `bradac_malec_tompkins_le`: for every finite simple graph `G`,
  `∑ e ∈ G.edgeFinset, k(e) / (k(e) - 1) ≤ |V(G)|^2 / 2`.
- `bradac_malec_tompkins_eq_iff`, `bradac_malec_tompkins_eq_iff_exists`,
  `bradac_malec_tompkins_theorem`: sharp equality characterization in terms of regular Turán
  graphs with at least one edge (or `|V(G)| = 0`).
- `bradac_malec_tompkins_counterexample_fin2`: counterexample on `(⊥ : SimpleGraph (Fin 2))`
  documenting the `r = 1, n ≥ 1` boundary case of `\label{thm:GTuran}`.
- `recover_weak_turan_from_edge_localization`: recovery of `weak_turan_theorem` (Remark 1.6).

## Source correspondence

- `\label{thm:GTuran}`: `edgeCliqueWeight`, `bradac_malec_tompkins_le`,
  `bradac_malec_tompkins_eq_iff`, `bradac_malec_tompkins_eq_iff_exists`,
  `bradac_malec_tompkins_theorem`, `bradac_malec_tompkins_counterexample_fin2`.
- Remark 1.6: `recover_weak_turan_from_edge_localization`.

## Formalization Notes

- For `(⊥ : SimpleGraph (Fin 2))` (`r = 1, n = 2`), `IsRegularTuranGraph` holds while the edge
  sum is `0 ≠ 2 = n^2 / 2`; `\label{thm:GTuran}` requires `n = 0` or `G` to have at least one
  edge (`r ≥ 2`).
-/

@[expose] public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Edge Clique Weight `edgeCliqueWeight` and API -/

/-- The edge clique weight `k(e)` of `e : Sym2 V` in a finite simple graph `G`: the maximum
order `r` of a clique `s` of `G` with `e ∈ s.sym2`, or `0` if no such clique exists. -/
noncomputable def edgeCliqueWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun s : Finset V ↦ e ∈ s.sym2 ∧ G.IsClique (s : Set V)).sup Finset.card

theorem edgeCliqueWeight_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) :
    edgeCliqueWeight G e =
      let _ := Classical.propDecidable
      (Finset.univ.filter fun s : Finset V ↦ e ∈ s.sym2 ∧ G.IsClique (s : Set V)).sup
        Finset.card :=
  rfl

private lemma mem_edgeCliqueFilter_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) (s : Finset V) :
    s ∈ (let _ := Classical.propDecidable
      Finset.univ.filter fun t : Finset V ↦ e ∈ t.sym2 ∧ G.IsClique (t : Set V)) ↔
      e ∈ s.sym2 ∧ G.IsClique (s : Set V) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Any clique `s` of size `r` containing `e` in `s.sym2` bounds `edgeCliqueWeight G e` from
below by `r`. -/
theorem le_edgeCliqueWeight_of_isNClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Sym2 V} {r : ℕ} {s : Finset V}
    (he : e ∈ s.sym2) (hs : G.IsNClique r s) :
    r ≤ edgeCliqueWeight G e := by
  rw [edgeCliqueWeight_def, ← hs.card_eq]
  refine Finset.le_sup (f := Finset.card) ?_
  exact (mem_edgeCliqueFilter_iff G e s).mpr ⟨he, hs.isClique⟩

/-- Every edge `e ∈ G.edgeSet` lies in a `2`-clique and hence satisfies
`2 ≤ edgeCliqueWeight G e`. -/
theorem two_le_edgeCliqueWeight_of_mem_edgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    2 ≤ edgeCliqueWeight G e := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at he
    have hcl : G.IsNClique 2 {u, v} := by
      refine ⟨?_, Finset.card_pair he.ne⟩
      rw [SimpleGraph.isClique_iff]
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact he
      · exact he.symm
      · exact (hab rfl).elim
    have hmem : s(u, v) ∈ ({u, v} : Finset V).sym2 := by
      rw [Finset.mem_sym2_iff]
      intro x hx
      simp only [Sym2.mem_iff] at hx
      simp [hx]
    exact le_edgeCliqueWeight_of_isNClique hmem hcl

/-- Every edge `e ∈ G.edgeFinset` satisfies `2 ≤ edgeCliqueWeight G e`. -/
theorem two_le_edgeCliqueWeight_of_mem_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    2 ≤ edgeCliqueWeight G e :=
  two_le_edgeCliqueWeight_of_mem_edgeSet (mem_edgeFinset.mp he)

/-- Whenever `0 < edgeCliqueWeight G e`, there exists a clique `s` of order
`edgeCliqueWeight G e` containing `e` in `s.sym2`. -/
theorem exists_isNClique_edgeCliqueWeight {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Sym2 V} (hw : 0 < edgeCliqueWeight G e) :
    ∃ s : Finset V, e ∈ s.sym2 ∧ G.IsNClique (edgeCliqueWeight G e) s := by
  classical
  let F : Finset (Finset V) :=
    Finset.univ.filter fun s : Finset V ↦ e ∈ s.sym2 ∧ G.IsClique (s : Set V)
  have hne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : edgeCliqueWeight G e = 0 := by
      rw [edgeCliqueWeight_def]
      refine le_antisymm (Finset.sup_le fun s hs ↦ ?_) (Nat.zero_le _)
      obtain ⟨he_m, hcl_s⟩ := (mem_edgeCliqueFilter_iff G e s).mp hs
      have hsF : s ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ s, he_m, hcl_s⟩
      rw [hempty] at hsF
      exact (Finset.notMem_empty s hsF).elim
    omega
  obtain ⟨s, hsF, hsup⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  rw [Finset.mem_filter] at hsF
  have hsup_eq : edgeCliqueWeight G e = #s := by
    rw [edgeCliqueWeight_def]
    refine le_antisymm (Finset.sup_le fun t ht ↦ ?_) (Finset.le_sup (f := Finset.card) ?_)
    · obtain ⟨he_t, hcl_t⟩ := (mem_edgeCliqueFilter_iff G e t).mp ht
      have htF : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ t, he_t, hcl_t⟩
      exact (Finset.le_sup (f := Finset.card) htF).trans_eq hsup
    · exact (mem_edgeCliqueFilter_iff G e s).mpr ⟨hsF.2.1, hsF.2.2⟩
  exact ⟨s, hsF.2.1, hsF.2.2, hsup_eq.symm⟩

/-- The edge clique weight of any pair `e` is at most the clique number `G.cliqueNum`. -/
theorem edgeCliqueWeight_le_cliqueNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) :
    edgeCliqueWeight G e ≤ G.cliqueNum := by
  rw [edgeCliqueWeight_def]
  refine Finset.sup_le ?_
  intro s hs
  obtain ⟨-, hcl⟩ := (mem_edgeCliqueFilter_iff G e s).mp hs
  exact hcl.card_le_cliqueNum

/-- If `s` is a maximum clique of `G` (`G.IsNClique G.cliqueNum s`) containing `e` in `s.sym2`,
then `edgeCliqueWeight G e = G.cliqueNum`. -/
theorem edgeCliqueWeight_eq_cliqueNum_of_isNClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Sym2 V} {s : Finset V}
    (he : e ∈ s.sym2) (hs : G.IsNClique G.cliqueNum s) :
    edgeCliqueWeight G e = G.cliqueNum :=
  le_antisymm (edgeCliqueWeight_le_cliqueNum G e) (le_edgeCliqueWeight_of_isNClique he hs)

/-- Passing to an induced subgraph does not increase `edgeCliqueWeight`. -/
theorem edgeCliqueWeight_induce_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) [Fintype S] (e : Sym2 S) :
    edgeCliqueWeight (G.induce S) e ≤ edgeCliqueWeight G (e.map Subtype.val) := by
  rw [edgeCliqueWeight_def]
  refine Finset.sup_le ?_
  intro t ht
  obtain ⟨he_mem, hcl_t⟩ := (mem_edgeCliqueFilter_iff (G.induce S) e t).mp ht
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let s : Finset V := t.map emb
  have hmem : e.map Subtype.val ∈ s.sym2 := by
    rw [Finset.mem_sym2_iff] at he_mem ⊢
    intro x hx
    rw [Sym2.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨a, he_mem a ha, rfl⟩
  have hcl : G.IsClique (s : Set V) := by
    rw [SimpleGraph.isClique_iff] at hcl_t ⊢
    intro x hx y hy hxy
    simp only [s, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (congrArg Subtype.val h)
    exact hcl_t ha hb hab
  have hnc : G.IsNClique (#t) s := ⟨hcl, Finset.card_map emb⟩
  exact le_edgeCliqueWeight_of_isNClique hmem hnc

private lemma edgeCliqueWeight_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (e : Sym2 V) :
    edgeCliqueWeight G e ≤ edgeCliqueWeight H (e.map f) := by
  rw [edgeCliqueWeight_def]
  refine Finset.sup_le ?_
  intro s hs
  obtain ⟨he_mem, hcl_s⟩ := (mem_edgeCliqueFilter_iff G e s).mp hs
  let emb : V ↪ W := f.toEquiv.toEmbedding
  let t : Finset W := s.map emb
  have hmem : e.map f ∈ t.sym2 := by
    rw [Finset.mem_sym2_iff] at he_mem ⊢
    intro x hx
    rw [Sym2.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨a, he_mem a ha, rfl⟩
  have hcl : H.IsClique (t : Set W) := by
    rw [SimpleGraph.isClique_iff] at hcl_s ⊢
    intro x hx y hy hxy
    simp only [t, emb, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, Finset.coe_map,
      Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (congrArg f h)
    exact f.map_rel_iff.mpr (hcl_s ha hb hab)
  have hnc : H.IsNClique (#s) t := ⟨hcl, Finset.card_map emb⟩
  exact le_edgeCliqueWeight_of_isNClique hmem hnc

/-- `edgeCliqueWeight` is invariant under graph isomorphisms. -/
theorem edgeCliqueWeight_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (e : Sym2 V) :
    edgeCliqueWeight G e = edgeCliqueWeight H (e.map f) := by
  apply le_antisymm (edgeCliqueWeight_le_of_iso f e)
  have h := edgeCliqueWeight_le_of_iso f.symm (e.map f)
  have hmap : (e.map f).map f.symm = e := by
    rw [Sym2.map_map]
    simp
  rwa [hmap] at h

/-- For `2 ≤ r ≤ n`, every edge of `turanGraph n r` has edge clique weight equal to `r`. -/
theorem edgeCliqueWeight_turanGraph {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    {e : Sym2 (Fin n)} (he : e ∈ (turanGraph n r).edgeFinset) :
    edgeCliqueWeight (turanGraph n r) e = r := by
  classical
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) hr
  have hr_pos : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hr
  apply le_antisymm
  · exact (edgeCliqueWeight_le_cliqueNum (turanGraph n r) e).trans_eq
      (turanGraph_cliqueNum_eq hr1 hrn)
  · induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, turanGraph_adj] at he
      let f : Fin r → Fin n := fun j ↦
        if j.1 = u.1 % r then u
        else if j.1 = v.1 % r then v
        else ⟨j.1, lt_of_lt_of_le j.2 hrn⟩
      have hf_mod : ∀ j : Fin r, (f j).1 % r = j.1 := by
        intro j
        dsimp only [f]
        split_ifs with h1 h2
        · exact h1.symm
        · exact h2.symm
        · exact Nat.mod_eq_of_lt j.2
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ h
        apply Fin.ext
        rw [← hf_mod j₁, ← hf_mod j₂, h]
      let s : Finset (Fin n) := Finset.univ.image f
      have hu_mem : u ∈ s := by
        refine Finset.mem_image.mpr ⟨⟨u.1 % r, Nat.mod_lt _ hr_pos⟩, Finset.mem_univ _, ?_⟩
        simp [f]
      have hv_mem : v ∈ s := by
        refine Finset.mem_image.mpr ⟨⟨v.1 % r, Nat.mod_lt _ hr_pos⟩, Finset.mem_univ _, ?_⟩
        simp [f, Ne.symm he]
      have he_mem : s(u, v) ∈ s.sym2 := by
        rw [Finset.mem_sym2_iff]
        intro x hx
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcl : (turanGraph n r).IsNClique r s := by
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.isClique_iff]
          intro x hx y hy hxy
          simp only [s, Finset.coe_image, Finset.mem_coe, Finset.mem_univ, true_and,
            Set.mem_image] at hx hy
          rcases hx with ⟨j₁, rfl⟩
          rcases hy with ⟨j₂, rfl⟩
          rw [turanGraph_adj, hf_mod j₁, hf_mod j₂]
          intro hmod
          exact hxy (congrArg f (Fin.ext hmod))
        · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      exact le_edgeCliqueWeight_of_isNClique he_mem hcl

/-! ### 2. Weight Function Monotonicity and Clique-Complement Decomposition -/

private noncomputable def edgeLocalWeight (k : ℕ) : ℝ :=
  (k : ℝ) / ((k : ℝ) - 1)

private lemma edgeLocalWeight_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    edgeLocalWeight b ≤ edgeLocalWeight a := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans ha hab
    linarith
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  dsimp only [edgeLocalWeight]
  rw [div_le_div_iff₀ hb1 ha1]
  nlinarith

private lemma edgeLocalWeight_eq_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    edgeLocalWeight a = edgeLocalWeight b ↔ a = b := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  constructor
  · intro heq
    dsimp only [edgeLocalWeight] at heq
    rw [div_eq_div_iff ha1.ne' hb1.ne'] at heq
    have hab_r : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective hab_r
  · rintro rfl
    rfl

private lemma sum_edgeFinset_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (f : Sym2 V → ℝ) :
    ∑ e ∈ G.edgeFinset, f e =
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C), f e) +
      (∑ e ∈ (G.induce {v : V | v ∉ C}).edgeFinset, f (e.map Subtype.val)) +
      (∑ v : {v : V // v ∉ C}, ∑ u ∈ C.filter (fun u ↦ G.Adj u v.1), f s(u, v.1)) := by
  let P₁ : Sym2 V → Prop := fun e ↦ ∀ x ∈ e, x ∈ C
  let P₂ : Sym2 V → Prop := fun e ↦ ∀ x ∈ e, x ∉ C
  let G' := G.induce {v : V | v ∉ C}
  have hsplit1 : ∑ e ∈ G.edgeFinset, f e =
      (∑ e ∈ G.edgeFinset.filter P₁, f e) +
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ P₁ e), f e) :=
    (Finset.sum_filter_add_sum_filter_not G.edgeFinset P₁ f).symm
  have hsplit2 : ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ P₁ e), f e =
      (∑ e ∈ (G.edgeFinset.filter (fun e ↦ ¬ P₁ e)).filter P₂, f e) +
      (∑ e ∈ (G.edgeFinset.filter (fun e ↦ ¬ P₁ e)).filter (fun e ↦ ¬ P₂ e), f e) :=
    (Finset.sum_filter_add_sum_filter_not _ P₂ f).symm
  have hmid : ∑ e ∈ (G.edgeFinset.filter (fun e ↦ ¬ P₁ e)).filter P₂, f e =
      ∑ e ∈ G'.edgeFinset, f (e.map Subtype.val) := by
    symm
    refine Finset.sum_nbij (Sym2.map Subtype.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e' he'
      induction e' using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he'
        change s(a.1, b.1) ∈ (G.edgeFinset.filter (fun e ↦ ¬ P₁ e)).filter P₂
        simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
        refine ⟨⟨he', ?_⟩, ?_⟩
        · intro h1
          exact a.2 (h1 a.1 (Sym2.mem_mk_left a.1 b.1))
        · intro x hx
          simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact a.2
          · exact b.2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∉ C := he.2 a (Sym2.mem_mk_left a b)
        have hb : b ∉ C := he.2 b (Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet]
        exact he.1.1
  have hcross :
      ∑ e ∈ (G.edgeFinset.filter (fun e ↦ ¬ P₁ e)).filter (fun e ↦ ¬ P₂ e), f e =
        ∑ v : {v : V // v ∉ C}, ∑ u ∈ C.filter (fun u ↦ G.Adj u v.1), f s(u, v.1) := by
    have hsig :
        (∑ v : {v : V // v ∉ C}, ∑ u ∈ C.filter (fun u ↦ G.Adj u v.1), f s(u, v.1)) =
          ∑ p ∈ (Finset.univ : Finset {v : V // v ∉ C}).sigma
            (fun v ↦ C.filter (fun u ↦ G.Adj u v.1)), f s(p.2, p.1.1) :=
      (Finset.sum_sigma (Finset.univ : Finset {v : V // v ∉ C})
        (fun v ↦ C.filter (fun u ↦ G.Adj u v.1)) (fun p ↦ f s(p.2, p.1.1))).symm
    rw [hsig]
    symm
    refine Finset.sum_nbij (fun p ↦ s(p.2, p.1.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_filter] at hp
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
      refine ⟨⟨hp.2.2, ?_⟩, ?_⟩
      · intro h1
        exact p.1.2 (h1 p.1.1 (Sym2.mem_mk_right p.2 p.1.1))
      · intro h2
        exact h2 p.2 (Sym2.mem_mk_left p.2 p.1.1) hp.2.1
    · rintro ⟨v₁, u₁⟩ hp₁ ⟨v₂, u₂⟩ hp₂ h
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      rw [Sym2.eq_iff] at h
      rcases h with ⟨hu, hv⟩ | ⟨h1, _⟩
      · cases Subtype.ext hv
        cases hu
        rfl
      · exact False.elim (v₂.2 (h1 ▸ hp₁.2.1))
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he
        have hadj : G.Adj a b := he.1.1
        by_cases ha : a ∈ C
        · have hb : b ∉ C := by
            intro hb
            apply he.1.2
            intro x hx
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> assumption
          refine ⟨⟨⟨b, hb⟩, a⟩, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_sigma]
          exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, hadj⟩⟩
        · have hb : b ∈ C := by
            by_contra hb
            apply he.2
            intro x hx
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> assumption
          refine ⟨⟨⟨a, ha⟩, b⟩, ?_, Sym2.eq_swap⟩
          rw [Finset.mem_coe, Finset.mem_sigma]
          exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hb, hadj.symm⟩⟩
  linarith

private lemma card_edgeFinset_filter_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} (hcl : G.IsClique (C : Set V)) :
    #(G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C)) = (#C).choose 2 := by
  have hcard : #(G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C)) =
      #(⊤ : SimpleGraph C).edgeFinset := by
    symm
    refine Finset.card_nbij (Sym2.map Subtype.val) ?_ ?_ ?_
    · intro e' he'
      induction e' using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, top_adj] at he'
        change s(a.1, b.1) ∈ (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C) : Set (Sym2 V))
        simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
        refine ⟨hcl a.2 b.2 (Subtype.coe_ne_coe.mpr he'), ?_⟩
        intro x hx
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact a.2
        · exact b.2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he
        have ha : a ∈ C := he.2 a (Sym2.mem_mk_left a b)
        have hb : b ∈ C := he.2 b (Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, top_adj]
        intro hab
        exact he.1.ne (congrArg Subtype.val hab)
  rw [hcard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private lemma sum_edgeFinset_clique_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsNClique G.cliqueNum C) (hω : 2 ≤ G.cliqueNum) :
    (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C),
      edgeLocalWeight (edgeCliqueWeight G e)) = (G.cliqueNum : ℝ) ^ 2 / 2 := by
  set ω := G.cliqueNum
  have hsum :
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C),
        edgeLocalWeight (edgeCliqueWeight G e)) =
        ∑ _e ∈ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C), edgeLocalWeight ω := by
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [Finset.mem_filter] at he
    have hmem : e ∈ C.sym2 := Finset.mem_sym2_iff.mpr he.2
    rw [edgeCliqueWeight_eq_cliqueNum_of_isNClique hmem hC]
  rw [hsum, Finset.sum_const, card_edgeFinset_filter_clique G hC.isClique, hC.card_eq, nsmul_eq_mul]
  have hchoose : 2 * ω.choose 2 = ω * (ω - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ω).two_dvd
  have hchoose_r : 2 * (ω.choose 2 : ℝ) = (ω : ℝ) * ((ω : ℝ) - 1) := by
    have h1 : ((2 * ω.choose 2 : ℕ) : ℝ) = ((ω * (ω - 1) : ℕ) : ℝ) := congrArg Nat.cast hchoose
    have hω1 : 1 ≤ ω := le_trans (by decide : 1 ≤ 2) hω
    push_cast [hω1] at h1
    exact h1
  have hω_sub_ne : (ω : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
    linarith
  dsimp only [edgeLocalWeight]
  calc
    (ω.choose 2 : ℝ) * ((ω : ℝ) / ((ω : ℝ) - 1))
      = (2 * (ω.choose 2 : ℝ)) * (ω : ℝ) / (2 * ((ω : ℝ) - 1)) := by
          field_simp [hω_sub_ne]
    _ = ((ω : ℝ) * ((ω : ℝ) - 1)) * (ω : ℝ) / (2 * ((ω : ℝ) - 1)) := by rw [hchoose_r]
    _ = (ω : ℝ) ^ 2 / 2 := by
          field_simp [hω_sub_ne]

private lemma isNClique_insert_neighbors {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} (hcl : G.IsClique (C : Set V))
    {v : V} (hv : v ∉ C) :
    G.IsNClique (#(C.filter (fun u ↦ G.Adj u v)) + 1)
      (insert v (C.filter (fun u ↦ G.Adj u v))) := by
  let N := C.filter (fun u ↦ G.Adj u v)
  have hvN : v ∉ N := fun h ↦ hv (Finset.mem_filter.mp h).1
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isClique_iff]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_filter] at ha hb
    rcases ha with rfl | ⟨haC, hadj_a⟩ <;> rcases hb with rfl | ⟨hbC, hadj_b⟩
    · exact (hab rfl).elim
    · exact hadj_b.symm
    · exact hadj_a
    · exact hcl haC hbC hab
  · rw [Finset.card_insert_of_notMem hvN, add_comm]

private lemma sum_cross_vertex_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} (hcl : G.IsClique (C : Set V))
    (hω : 2 ≤ G.cliqueNum) {v : V} (hv : v ∉ C) :
    (∑ u ∈ C.filter (fun u ↦ G.Adj u v), edgeLocalWeight (edgeCliqueWeight G s(u, v))) ≤
      (G.cliqueNum : ℝ) ∧
    ((∑ u ∈ C.filter (fun u ↦ G.Adj u v), edgeLocalWeight (edgeCliqueWeight G s(u, v))) =
      (G.cliqueNum : ℝ) ↔ #(C.filter (fun u ↦ G.Adj u v)) + 1 = G.cliqueNum) := by
  classical
  let N := C.filter (fun u ↦ G.Adj u v)
  have hnc : G.IsNClique (#N + 1) (insert v N) := isNClique_insert_neighbors hcl hv
  have hle_ω : #N + 1 ≤ G.cliqueNum := by
    calc
      #N + 1 = #(insert v N) := hnc.card_eq.symm
      _ ≤ G.cliqueNum := hnc.isClique.card_le_cliqueNum
  have hω_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := by
    have : (2 : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hω
    linarith
  rcases Nat.eq_zero_or_pos (#N) with hN0 | hNpos
  · have hNempty : N = ∅ := Finset.card_eq_zero.mp hN0
    change (∑ u ∈ N, edgeLocalWeight (edgeCliqueWeight G s(u, v))) ≤ (G.cliqueNum : ℝ) ∧
      ((∑ u ∈ N, edgeLocalWeight (edgeCliqueWeight G s(u, v))) = (G.cliqueNum : ℝ) ↔
        #N + 1 = G.cliqueNum)
    rw [hNempty, Finset.sum_empty]
    refine ⟨hω_pos.le, ?_⟩
    constructor
    · intro h0
      linarith
    · intro h1
      simp only [Finset.card_empty, Nat.zero_add] at h1
      omega
  · have h2 : 2 ≤ #N + 1 := by omega
    have hmem_pair : ∀ u ∈ N, s(u, v) ∈ (insert v N).sym2 := by
      intro u hu
      rw [Finset.mem_sym2_iff]
      intro x hx
      simp only [Sym2.mem_iff] at hx
      rcases hx with hx_u | hx_v
      · rw [hx_u]
        exact Finset.mem_insert_of_mem hu
      · rw [hx_v]
        exact Finset.mem_insert_self v N
    have hterm : ∀ u ∈ N,
        edgeLocalWeight (edgeCliqueWeight G s(u, v)) ≤ edgeLocalWeight (#N + 1) :=
      fun u hu ↦ edgeLocalWeight_anti h2 (le_edgeCliqueWeight_of_isNClique (hmem_pair u hu) hnc)
    have hN_ne : (#N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNpos).ne'
    have hsum_le :
        (∑ u ∈ N, edgeLocalWeight (edgeCliqueWeight G s(u, v))) ≤ (#N : ℝ) + 1 := by
      calc
        (∑ u ∈ N, edgeLocalWeight (edgeCliqueWeight G s(u, v)))
          ≤ ∑ _u ∈ N, edgeLocalWeight (#N + 1) := Finset.sum_le_sum hterm
        _ = (#N : ℝ) * (((#N + 1 : ℕ) : ℝ) / (((#N + 1 : ℕ) : ℝ) - 1)) := by
            simp [edgeLocalWeight]
        _ = (#N : ℝ) + 1 := by
            push_cast
            field_simp [hN_ne]
            ring
    have hle_ω_r : (#N : ℝ) + 1 ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hle_ω
    change (∑ u ∈ N, edgeLocalWeight (edgeCliqueWeight G s(u, v))) ≤ (G.cliqueNum : ℝ) ∧
      ((∑ u ∈ N, edgeLocalWeight (edgeCliqueWeight G s(u, v))) = (G.cliqueNum : ℝ) ↔
        #N + 1 = G.cliqueNum)
    refine ⟨hsum_le.trans hle_ω_r, ?_⟩
    constructor
    · intro heq
      have h1 : (#N : ℝ) + 1 = (G.cliqueNum : ℝ) := by linarith
      exact Nat.cast_injective (by exact_mod_cast h1 : ((#N + 1 : ℕ) : ℝ) = (G.cliqueNum : ℝ))
    · intro heq_nat
      have hnc_ω : G.IsNClique G.cliqueNum (insert v N) := heq_nat ▸ hnc
      have hterm_eq : ∀ u ∈ N,
          edgeLocalWeight (edgeCliqueWeight G s(u, v)) = edgeLocalWeight (#N + 1) := by
        intro u hu
        have hw_eq : edgeCliqueWeight G s(u, v) = G.cliqueNum :=
          edgeCliqueWeight_eq_cliqueNum_of_isNClique (hmem_pair u hu) hnc_ω
        rw [hw_eq, ← heq_nat]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      have hval : (#N : ℝ) * edgeLocalWeight (#N + 1) = (#N : ℝ) + 1 := by
        dsimp only [edgeLocalWeight]
        push_cast
        field_simp [hN_ne]
        ring
      rw [hval]
      have h1 : ((#N + 1 : ℕ) : ℝ) = (G.cliqueNum : ℝ) := congrArg Nat.cast heq_nat
      push_cast at h1
      exact h1

/-! ### 3. Bradač–Malec–Tompkins Edge-Localized Turán Bound -/

/-- **Bradač–Malec–Tompkins edge-localized Turán inequality**: for every finite simple graph `G`
on `n` vertices, `∑ e ∈ G.edgeFinset, k(e) / (k(e) - 1) ≤ n^2 / 2`. -/
theorem bradac_malec_tompkins_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset,
        (edgeCliqueWeight G e : ℝ) / ((edgeCliqueWeight G e : ℝ) - 1)) ≤
      (Fintype.card V : ℝ) ^ 2 / 2 := by
  classical
  change (∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e)) ≤ (Fintype.card V : ℝ) ^ 2 / 2
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hedge : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦ by
        induction e using Sym2.ind with
        | _ a _ => exact isEmptyElim a
      simp [hedge]
    · by_cases hω2 : 2 ≤ G.cliqueNum
      · obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
        set ω := G.cliqueNum
        let U := {v : V // v ∉ C}
        let G' := G.induce {v : V | v ∉ C}
        have hC_le_n : ω ≤ n := hn ▸ hC.card_eq ▸ C.card_le_univ
        have hcardU : Fintype.card U = n - ω := by
          rw [Fintype.card_subtype_compl, hn, Fintype.card_coe, hC.card_eq]
        have hcardU_lt : Fintype.card U < n := by
          have : 0 < ω := lt_of_lt_of_le (by decide : 0 < 2) hω2
          omega
        have h1 := sum_edgeFinset_clique_eq G hC hω2
        have h2 :
            (∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G (e'.map Subtype.val))) ≤
              ((n - ω : ℕ) : ℝ) ^ 2 / 2 := by
          calc
            (∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G (e'.map Subtype.val)))
              ≤ ∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G' e') := by
                refine Finset.sum_le_sum fun e' he' ↦ ?_
                exact edgeLocalWeight_anti (two_le_edgeCliqueWeight_of_mem_edgeFinset he')
                  (edgeCliqueWeight_induce_le G {v : V | v ∉ C} e')
            _ ≤ (Fintype.card U : ℝ) ^ 2 / 2 := ih (Fintype.card U) hcardU_lt G' rfl
            _ = ((n - ω : ℕ) : ℝ) ^ 2 / 2 := by rw [hcardU]
        have h3 :
            (∑ v : U, ∑ u ∈ C.filter (fun u ↦ G.Adj u v.1),
              edgeLocalWeight (edgeCliqueWeight G s(u, v.1))) ≤
              ((n - ω : ℕ) : ℝ) * (ω : ℝ) := by
          calc
            (∑ v : U, ∑ u ∈ C.filter (fun u ↦ G.Adj u v.1),
              edgeLocalWeight (edgeCliqueWeight G s(u, v.1)))
              ≤ ∑ _v : U, (ω : ℝ) :=
                Finset.sum_le_sum fun w _ ↦ (sum_cross_vertex_le G hC.isClique hω2 w.2).1
            _ = ((n - ω : ℕ) : ℝ) * (ω : ℝ) := by
                simp [hcardU]
        rw [sum_edgeFinset_decomp G C, h1]
        have hsub_cast : ((n - ω : ℕ) : ℝ) = (n : ℝ) - (ω : ℝ) := by
          push_cast [hC_le_n]
          rfl
        rw [hsub_cast] at h2 h3
        linarith [show ((ω : ℝ) ^ 2 / 2 + ((n : ℝ) - (ω : ℝ)) ^ 2 / 2 +
            ((n : ℝ) - (ω : ℝ)) * (ω : ℝ)) = (n : ℝ) ^ 2 / 2 by ring]
      · have hedge : G.edgeFinset = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
          have hle := (two_le_edgeCliqueWeight_of_mem_edgeFinset he).trans
            (edgeCliqueWeight_le_cliqueNum G e)
          omega
        rw [hedge, Finset.sum_empty]
        positivity

/-! ### 4. Equality Characterization and Boundary Counterexample -/

private lemma card_fin_mod_eq {m r : ℕ} (hr : 0 < r) (hdvd : r ∣ m) (j : Fin r) :
    #(Finset.univ.filter fun x : Fin m ↦ x.1 % r = j.1) = m / r := by
  rcases hdvd with ⟨q, rfl⟩
  let emb : Fin q ↪ Fin (r * q) :=
    ⟨fun t ↦ ⟨t.1 * r + j.1, by
      have ht : t.1 + 1 ≤ q := t.2
      calc
        t.1 * r + j.1 < t.1 * r + r := Nat.add_lt_add_left j.2 _
        _ = (t.1 + 1) * r := by ring
        _ ≤ q * r := Nat.mul_le_mul_right r ht
        _ = r * q := mul_comm q r⟩,
    by
      intro t₁ t₂ h
      have h1 : t₁.1 * r + j.1 = t₂.1 * r + j.1 := congrArg Fin.val h
      have h2 : t₁.1 * r = t₂.1 * r := Nat.add_right_cancel h1
      exact Fin.ext (Nat.mul_right_cancel hr h2)⟩
  have hset : (Finset.univ.filter fun x : Fin (r * q) ↦ x.1 % r = j.1) =
      Finset.univ.map emb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · intro hmod
      have hdiv_lt : x.1 / r < q := (Nat.div_lt_iff_lt_mul hr).mpr (by simp [mul_comm, x.2])
      refine ⟨⟨x.1 / r, hdiv_lt⟩, Fin.ext ?_⟩
      change (x.1 / r) * r + j.1 = x.1
      rw [← hmod, mul_comm (x.1 / r) r, Nat.div_add_mod]
    · rintro ⟨t, rfl⟩
      change (t.1 * r + j.1) % r = j.1
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin, Nat.mul_div_cancel_left q hr]

private lemma eq_imp_regular_turan {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heq : (∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e)) =
      (Fintype.card V : ℝ) ^ 2 / 2) :
    IsRegularTuranGraph G ∧ (Fintype.card V = 0 ∨ ¬ IsEmpty G.edgeSet) := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hG_bot : G = ⊥ := by
        ext x
        exact isEmptyElim x
      exact ⟨hG_bot ▸ isRegularTuranGraph_bot, Or.inl rfl⟩
    · by_cases hω2 : 2 ≤ G.cliqueNum
      · obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
        set ω := G.cliqueNum
        have hω_pos : 0 < ω := lt_of_lt_of_le (by decide : 0 < 2) hω2
        let U := {v : V // v ∉ C}
        let G' := G.induce {v : V | v ∉ C}
        have hC_le_n : ω ≤ n := hn ▸ hC.card_eq ▸ C.card_le_univ
        have hcardU : Fintype.card U = n - ω := by
          rw [Fintype.card_subtype_compl, hn, Fintype.card_coe, hC.card_eq]
        have hcardU_lt : Fintype.card U < n := by omega
        have h1 := sum_edgeFinset_clique_eq G hC hω2
        have h2a :
            (∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G (e'.map Subtype.val))) ≤
              ∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G' e') :=
          Finset.sum_le_sum fun e' he' ↦
            edgeLocalWeight_anti (two_le_edgeCliqueWeight_of_mem_edgeFinset he')
              (edgeCliqueWeight_induce_le G {v : V | v ∉ C} e')
        have h2b :
            (∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G' e')) ≤
              ((n - ω : ℕ) : ℝ) ^ 2 / 2 := by
          have hle := bradac_malec_tompkins_le G'
          change (∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G' e')) ≤
            (Fintype.card U : ℝ) ^ 2 / 2 at hle
          rwa [hcardU] at hle
        have h3a :
            (∑ v : U, ∑ u ∈ C.filter (fun u ↦ G.Adj u v.1),
              edgeLocalWeight (edgeCliqueWeight G s(u, v.1))) ≤
              ∑ _v : U, (ω : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ (sum_cross_vertex_le G hC.isClique hω2 w.2).1
        have h3b : (∑ _v : U, (ω : ℝ)) = ((n - ω : ℕ) : ℝ) * (ω : ℝ) := by
          simp [hcardU]
        have hsub_cast : ((n - ω : ℕ) : ℝ) = (n : ℝ) - (ω : ℝ) := by
          push_cast [hC_le_n]
          rfl
        have hdecomp := sum_edgeFinset_decomp G C (fun e ↦ edgeLocalWeight (edgeCliqueWeight G e))
        rw [hn, hdecomp, h1] at heq
        have h2b' :
            (∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G' e')) ≤
              ((n : ℝ) - (ω : ℝ)) ^ 2 / 2 := by
          rwa [hsub_cast] at h2b
        have h3b' : (∑ _v : U, (ω : ℝ)) = ((n : ℝ) - (ω : ℝ)) * (ω : ℝ) := by
          rwa [hsub_cast] at h3b
        have htot :
            (ω : ℝ) ^ 2 / 2 + ((n : ℝ) - (ω : ℝ)) ^ 2 / 2 + ((n : ℝ) - (ω : ℝ)) * (ω : ℝ) =
              (n : ℝ) ^ 2 / 2 := by
          ring
        have h2a_eq :
            (∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G (e'.map Subtype.val))) =
              ∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G' e') := by
          linarith
        have h2b_eq :
            (∑ e' ∈ G'.edgeFinset, edgeLocalWeight (edgeCliqueWeight G' e')) =
              (Fintype.card U : ℝ) ^ 2 / 2 := by
          rw [hcardU, hsub_cast]
          linarith
        have h3a_eq :
            (∑ v : U, ∑ u ∈ C.filter (fun u ↦ G.Adj u v.1),
              edgeLocalWeight (edgeCliqueWeight G s(u, v.1))) =
              ∑ _v : U, (ω : ℝ) := by
          linarith
        have hv_deg : ∀ v : U, #(C.filter (fun u ↦ G.Adj u v.1)) + 1 = ω := by
          intro v
          have hsum_v :
              (∑ u ∈ C.filter (fun u ↦ G.Adj u v.1),
                edgeLocalWeight (edgeCliqueWeight G s(u, v.1))) = (ω : ℝ) := by
            have := (Finset.sum_eq_sum_iff_of_le
              (fun w _ ↦ (sum_cross_vertex_le G hC.isClique hω2 w.2).1)).mp h3a_eq
            exact this v (Finset.mem_univ v)
          exact ((sum_cross_vertex_le G hC.isClique hω2 v.2).2).mp hsum_v
        rcases isEmpty_or_nonempty U with hU_empty | hU_ne
        · have hG_top : G = ⊤ := by
            ext x y
            simp only [top_adj]
            have hx : x ∈ C := by
              by_contra hxn
              exact isEmptyElim (⟨x, hxn⟩ : U)
            have hy : y ∈ C := by
              by_contra hyn
              exact isEmptyElim (⟨y, hyn⟩ : U)
            exact ⟨fun h ↦ h.ne, fun hxy ↦ hC.isClique hx hy hxy⟩
          have hC_card : 2 ≤ #C := by linarith [hC.card_eq]
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hC_card
          refine ⟨hG_top ▸ isRegularTuranGraph_top, Or.inr ?_⟩
          rw [not_isEmpty_iff]
          refine ⟨⟨s(a, b), ?_⟩⟩
          rw [mem_edgeSet]
          exact hC.isClique ha hb hab
        · obtain ⟨hreg', hne'⟩ := ih (Fintype.card U) hcardU_lt G' h2b_eq rfl
          have hU_pos : 0 < Fintype.card U := Fintype.card_pos
          have hedge' : ¬ IsEmpty G'.edgeSet := hne'.resolve_left hU_pos.ne'
          rw [not_isEmpty_iff] at hedge'
          obtain ⟨⟨ed', hed'⟩⟩ := hedge'
          rcases hreg' with ⟨r', hr'_pos, hdvd', ⟨iso'⟩⟩
          have hr'_le_U : r' ≤ Fintype.card U := Nat.le_of_dvd hU_pos hdvd'
          have hr'_ge2 : 2 ≤ r' := by
            by_contra hr'1
            have hr'eq1 : r' = 1 := by omega
            subst hr'eq1
            induction ed' using Sym2.ind with
            | _ a b =>
              rw [mem_edgeSet] at hed'
              have hadj_t := iso'.map_rel_iff.mpr hed'
              simp only [turanGraph_one, bot_adj] at hadj_t
          have hw_ed'_G' : edgeCliqueWeight G' ed' = r' := by
            rw [edgeCliqueWeight_congr iso' ed']
            have hed'_t : ed'.map iso' ∈ (turanGraph (Fintype.card U) r').edgeFinset := by
              induction ed' using Sym2.ind with
              | _ a b =>
                rw [mem_edgeSet] at hed'
                change s(iso' a, iso' b) ∈ (turanGraph (Fintype.card U) r').edgeFinset
                rw [mem_edgeFinset, mem_edgeSet]
                exact iso'.map_rel_iff.mpr hed'
            exact edgeCliqueWeight_turanGraph hr'_ge2 hr'_le_U hed'_t
          have hw_ed'_eq : edgeCliqueWeight G (ed'.map Subtype.val) = edgeCliqueWeight G' ed' := by
            have hpoint := (Finset.sum_eq_sum_iff_of_le (fun e' he' ↦
              edgeLocalWeight_anti (two_le_edgeCliqueWeight_of_mem_edgeFinset he')
                (edgeCliqueWeight_induce_le G {v : V | v ∉ C} e'))).mp h2a_eq
            have hlw := hpoint ed' (mem_edgeFinset.mpr hed')
            have hmap_mem : ed'.map Subtype.val ∈ G.edgeSet := by
              induction ed' using Sym2.ind with
              | _ a b =>
                rw [mem_edgeSet] at hed'
                change s(a.1, b.1) ∈ G.edgeSet
                rw [mem_edgeSet]
                exact hed'
            exact (edgeLocalWeight_eq_iff
              (two_le_edgeCliqueWeight_of_mem_edgeSet hmap_mem)
              (two_le_edgeCliqueWeight_of_mem_edgeSet hed')).mp hlw
          have hnon_nb : ∀ v : U, ∃! c : C, ¬ G.Adj c.1 v.1 := by
            intro v
            let N := C.filter (fun u ↦ G.Adj u v.1)
            have hN_sub : N ⊆ C := Finset.filter_subset _ C
            have hN_card : #N = #C - 1 := by
              have hdeg : #N + 1 = ω := hv_deg v
              have hC_card : #C = ω := hC.card_eq
              omega
            have hsdiff_card : #(C \ N) = 1 := by
              rw [Finset.card_sdiff_of_subset hN_sub, hN_card]
              have : 2 ≤ #C := by linarith [hC.card_eq]
              omega
            obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hsdiff_card
            have hc₀C : c₀ ∈ C := (Finset.mem_sdiff.mp (hc₀ ▸ Finset.mem_singleton_self c₀)).1
            refine ⟨⟨c₀, hc₀C⟩, ?_, ?_⟩
            · intro hadj
              have hc₀N : c₀ ∈ N := Finset.mem_filter.mpr ⟨hc₀C, hadj⟩
              exact (Finset.mem_sdiff.mp (hc₀ ▸ Finset.mem_singleton_self c₀)).2 hc₀N
            · rintro ⟨c, hcC⟩ hnot
              apply Subtype.ext
              have hc_sdiff : c ∈ C \ N :=
                Finset.mem_sdiff.mpr ⟨hcC, fun hcN ↦ hnot (Finset.mem_filter.mp hcN).2⟩
              rw [hc₀, Finset.mem_singleton] at hc_sdiff
              exact hc_sdiff
          choose φ hφ_not hφ_uniq using hnon_nb
          have hadj_C_U : ∀ (c : C) (v : U), G.Adj c.1 v.1 ↔ c ≠ φ v := by
            intro c v
            constructor
            · intro hadj hceq
              exact hφ_not v (hceq ▸ hadj)
            · intro hne
              by_contra hnot
              exact hne (hφ_uniq v c hnot)
          have hsame_fiber_not_adj : ∀ v₁ v₂ : U, φ v₁ = φ v₂ → ¬ G.Adj v₁.1 v₂.1 := by
            intro v₁ v₂ hφeq hadj
            have hv_ne : v₁ ≠ v₂ := fun h ↦ G.loopless.irrefl v₁.1 (h ▸ hadj)
            set c₀ := φ v₁
            let K := insert v₁.1 (insert v₂.1 (C.erase c₀.1))
            have hv₁_not : v₁.1 ∉ insert v₂.1 (C.erase c₀.1) := by
              simp only [Finset.mem_insert, Finset.mem_erase]
              rintro (h | ⟨_, hC⟩)
              · exact hv_ne (Subtype.ext h)
              · exact v₁.2 hC
            have hv₂_not : v₂.1 ∉ C.erase c₀.1 := fun h ↦ v₂.2 (Finset.mem_of_mem_erase h)
            have hK_card : #K = ω + 1 := by
              rw [Finset.card_insert_of_notMem hv₁_not, Finset.card_insert_of_notMem hv₂_not,
                Finset.card_erase_of_mem c₀.2, hC.card_eq]
              omega
            have hK_cl : G.IsClique (K : Set V) := by
              rw [SimpleGraph.isClique_iff]
              intro a ha b hb hab
              simp only [K, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
                Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
              rcases ha with rfl | rfl | ⟨haC, hac₀⟩ <;>
                rcases hb with rfl | rfl | ⟨hbC, hbc₀⟩
              · exact (hab rfl).elim
              · exact hadj
              · exact ((hadj_C_U ⟨b, hbC⟩ v₁).mpr (fun h ↦ hbc₀ (congrArg Subtype.val h))).symm
              · exact hadj.symm
              · exact (hab rfl).elim
              · have hne₂ : (⟨b, hbC⟩ : C) ≠ φ v₂ := by
                  rw [← hφeq]
                  exact fun h ↦ hbc₀ (congrArg Subtype.val h)
                exact ((hadj_C_U ⟨b, hbC⟩ v₂).mpr hne₂).symm
              · exact (hadj_C_U ⟨a, haC⟩ v₁).mpr (fun h ↦ hac₀ (congrArg Subtype.val h))
              · have hne₂ : (⟨a, haC⟩ : C) ≠ φ v₂ := by
                  rw [← hφeq]
                  exact fun h ↦ hac₀ (congrArg Subtype.val h)
                exact (hadj_C_U ⟨a, haC⟩ v₂).mpr hne₂
              · exact hC.isClique haC hbC hab
            have hle_ω := hK_cl.card_le_cliqueNum
            omega
          have hr'_eq_ω : r' = ω := by
            apply le_antisymm
            · rw [← hw_ed'_G', ← hw_ed'_eq]
              exact edgeCliqueWeight_le_cliqueNum G _
            · induction ed' using Sym2.ind with
              | _ v₁ v₂ =>
                rw [mem_edgeSet] at hed'
                have hφ_ne : φ v₁ ≠ φ v₂ := fun h ↦ hsame_fiber_not_adj v₁ v₂ h hed'
                let K := insert v₁.1 (insert v₂.1 ((C.erase (φ v₁).1).erase (φ v₂).1))
                have hc₂_mem : (φ v₂).1 ∈ C.erase (φ v₁).1 :=
                  Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hφ_ne.symm, (φ v₂).2⟩
                have hv₂_not : v₂.1 ∉ (C.erase (φ v₁).1).erase (φ v₂).1 :=
                  fun h ↦ v₂.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
                have hv₁_not : v₁.1 ∉ insert v₂.1 ((C.erase (φ v₁).1).erase (φ v₂).1) := by
                  simp only [Finset.mem_insert, Finset.mem_erase]
                  rintro (h | ⟨_, _, hC⟩)
                  · exact hed'.ne (Subtype.ext h)
                  · exact v₁.2 hC
                have hK_card : #K = ω := by
                  rw [Finset.card_insert_of_notMem hv₁_not, Finset.card_insert_of_notMem hv₂_not,
                    Finset.card_erase_of_mem hc₂_mem, Finset.card_erase_of_mem (φ v₁).2, hC.card_eq]
                  omega
                have hK_cl : G.IsClique (K : Set V) := by
                  rw [SimpleGraph.isClique_iff]
                  intro a ha b hb hab
                  simp only [K, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
                    Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
                  rcases ha with rfl | rfl | ⟨⟨haC, ha1⟩, ha2⟩ <;>
                    rcases hb with rfl | rfl | ⟨⟨hbC, hb1⟩, hb2⟩
                  · exact (hab rfl).elim
                  · exact hed'
                  · exact ((hadj_C_U ⟨b, hbC⟩ v₁).mpr (fun h ↦ hb1 (congrArg Subtype.val h))).symm
                  · exact hed'.symm
                  · exact (hab rfl).elim
                  · exact ((hadj_C_U ⟨b, hbC⟩ v₂).mpr (fun h ↦ hb2 (congrArg Subtype.val h))).symm
                  · exact (hadj_C_U ⟨a, haC⟩ v₁).mpr (fun h ↦ ha1 (congrArg Subtype.val h))
                  · exact (hadj_C_U ⟨a, haC⟩ v₂).mpr (fun h ↦ ha2 (congrArg Subtype.val h))
                  · exact hC.isClique haC hbC hab
                have hmem : s(v₁.1, v₂.1) ∈ K.sym2 := by
                  rw [Finset.mem_sym2_iff]
                  intro x hx
                  simp only [Sym2.mem_iff] at hx
                  rcases hx with rfl | rfl
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                have hle := le_edgeCliqueWeight_of_isNClique hmem ⟨hK_cl, hK_card⟩
                change edgeCliqueWeight G s(v₁.1, v₂.1) = edgeCliqueWeight G' s(v₁, v₂) at hw_ed'_eq
                omega
          subst hr'_eq_ω
          let col : U → Fin ω := fun v ↦ ⟨(iso' v).1 % ω, Nat.mod_lt _ hω_pos⟩
          have hadj_U_col : ∀ v₁ v₂ : U, G.Adj v₁.1 v₂.1 ↔ col v₁ ≠ col v₂ := by
            intro v₁ v₂
            change G'.Adj v₁ v₂ ↔ col v₁ ≠ col v₂
            rw [← iso'.map_rel_iff, turanGraph_adj]
            simp only [col, ne_eq, Fin.mk.injEq]
          have hcol_const : ∀ v₁ v₂ : U, φ v₁ = φ v₂ → col v₁ = col v₂ := by
            intro v₁ v₂ hφeq
            by_contra hne
            exact hsame_fiber_not_adj v₁ v₂ hφeq ((hadj_U_col v₁ v₂).mpr hne)
          let ψ : C → Fin ω := fun c ↦
            if h : ∃ v : U, φ v = c then col h.choose else ⟨0, hω_pos⟩
          have hψ_φ : ∀ v : U, ψ (φ v) = col v := by
            intro v
            have hex : ∃ w : U, φ w = φ v := ⟨v, rfl⟩
            simp only [ψ, hex, ↓reduceDIte]
            exact hcol_const hex.choose v hex.choose_spec
          have hψ_surj : Function.Surjective ψ := by
            intro j
            let x : Fin (Fintype.card U) := ⟨j.1, lt_of_lt_of_le j.2 hr'_le_U⟩
            let v : U := iso'.symm x
            refine ⟨φ v, ?_⟩
            rw [hψ_φ]
            apply Fin.ext
            simp only [col, v, iso'.apply_symm_apply, x]
            exact Nat.mod_eq_of_lt j.2
          have hcard_C_ω : Fintype.card C = Fintype.card (Fin ω) := by
            rw [Fintype.card_coe, hC.card_eq, Fintype.card_fin]
          have hψ_bij : Function.Bijective ψ :=
            (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ_surj, hcard_C_ω⟩
          have hφ_iff : ∀ (v : U) (c : C), φ v = c ↔ col v = ψ c := by
            intro v c
            rw [← hψ_φ v]
            exact hψ_bij.injective.eq_iff.symm
          have _ : Nonempty (Fin ω) := ⟨⟨0, hω_pos⟩⟩
          have hne_C : Nonempty C := Fintype.card_pos_iff.mp (hcard_C_ω ▸ Fintype.card_pos)
          let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          let P : C → Finset V := fun c ↦
            insert c.1 ((Finset.univ.filter fun v : U ↦ φ v = c).map emb)
          have hP_disj : Pairwise fun c₁ c₂ ↦ Disjoint (P c₁) (P c₂) := by
            intro c₁ c₂ hne
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            simp only [P, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
              Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk] at hx₁ hx₂
            rcases hx₁ with rfl | ⟨v₁, hφ₁, rfl⟩ <;> rcases hx₂ with h | ⟨v₂, hφ₂, hv₂⟩
            · exact hne (Subtype.ext h)
            · exact v₂.2 (hv₂ ▸ c₁.2)
            · exact v₁.2 (h ▸ c₂.2)
            · have hv_eq : v₂ = v₁ := Subtype.ext hv₂
              exact hne (hφ₁.symm.trans (hv_eq ▸ hφ₂))
          have hP_univ : Finset.univ.biUnion P = Finset.univ := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, P,
              Finset.mem_insert, Finset.mem_map, Finset.mem_filter, emb,
              Function.Embedding.coeFn_mk]
            by_cases hx : x ∈ C
            · exact ⟨⟨x, hx⟩, Or.inl rfl⟩
            · refine ⟨φ ⟨x, hx⟩, Or.inr ⟨⟨x, hx⟩, rfl, rfl⟩⟩
          have hP_hne : ∀ c : C, (P c).Nonempty := fun c ↦ ⟨c.1, Finset.mem_insert_self _ _⟩
          have hP_card : ∀ c : C, #(P c) = Fintype.card U / ω + 1 := by
            intro c
            have hc_not : c.1 ∉ (Finset.univ.filter fun v : U ↦ φ v = c).map emb := by
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                emb, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro v _ hv
              exact v.2 (hv ▸ c.2)
            rw [Finset.card_insert_of_notMem hc_not, Finset.card_map]
            congr 1
            have hfilter_eq : (Finset.univ.filter fun v : U ↦ φ v = c) =
                Finset.univ.filter fun v : U ↦ col v = ψ c := by
              ext v
              simp [hφ_iff]
            rw [hfilter_eq]
            have hbij_card : #(Finset.univ.filter fun v : U ↦ col v = ψ c) =
                #(Finset.univ.filter fun x : Fin (Fintype.card U) ↦ x.1 % ω = (ψ c).1) := by
              refine Finset.card_nbij (fun v ↦ iso' v) ?_ ?_ ?_
              · intro v hv
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                  col, Fin.ext_iff] at hv ⊢
                exact hv
              · intro v₁ _ v₂ _ h
                exact iso'.injective h
              · intro x hx
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                refine ⟨iso'.symm x, ?_, iso'.apply_symm_apply x⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                  col, Fin.ext_iff, iso'.apply_symm_apply, hx]
            rw [hbij_card]
            exact card_fin_mod_eq hω_pos hdvd' (ψ c)
          have hP_equal : ∀ c₁ c₂ : C, #(P c₁) = #(P c₂) := fun c₁ c₂ ↦
            (hP_card c₁).trans (hP_card c₂).symm
          have hP_adj : ∀ c₁ c₂ : C, ∀ x ∈ P c₁, ∀ y ∈ P c₂, G.Adj x y ↔ c₁ ≠ c₂ := by
            intro c₁ c₂ x hx y hy
            simp only [P, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
              Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk] at hx hy
            rcases hx with rfl | ⟨v₁, hφ₁, rfl⟩ <;> rcases hy with rfl | ⟨v₂, hφ₂, rfl⟩
            · constructor
              · intro hadj hceq
                exact G.loopless.irrefl c₁.1 (hceq ▸ hadj)
              · intro hne
                exact hC.isClique c₁.2 c₂.2 (Subtype.coe_ne_coe.mpr hne)
            · rw [hadj_C_U c₁ v₂, hφ₂]
            · rw [adj_comm, hadj_C_U c₂ v₁, hφ₁, ne_comm]
            · rw [hadj_U_col v₁ v₂, ← hψ_φ v₁, ← hψ_φ v₂, hφ₁, hφ₂]
              exact hψ_bij.injective.ne_iff
          refine ⟨isRegularTuranGraph_of_equal_parts P hP_disj hP_univ hP_hne hP_equal hP_adj,
            Or.inr ?_⟩
          rw [not_isEmpty_iff]
          refine ⟨⟨ed'.map Subtype.val, ?_⟩⟩
          induction ed' using Sym2.ind with
          | _ a b =>
            rw [mem_edgeSet] at hed'
            change s(a.1, b.1) ∈ G.edgeSet
            rw [mem_edgeSet]
            exact hed'
      · have hedge : G.edgeFinset = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
          have hle := (two_le_edgeCliqueWeight_of_mem_edgeFinset he).trans
            (edgeCliqueWeight_le_cliqueNum G e)
          omega
        rw [hedge, Finset.sum_empty, hn] at heq
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        nlinarith

private lemma regular_turan_imp_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : IsRegularTuranGraph G) (hne : Fintype.card V = 0 ∨ ¬ IsEmpty G.edgeSet) :
    (∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e)) =
      (Fintype.card V : ℝ) ^ 2 / 2 := by
  set n := Fintype.card V
  rcases hne with hn0 | hedge
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hE : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦ by
      induction e using Sym2.ind with
      | _ a _ => exact isEmptyElim a
    simp [hE, hn0]
  · rw [not_isEmpty_iff] at hedge
    obtain ⟨⟨e₀, he₀⟩⟩ := hedge
    have hn_pos : 0 < n := by
      induction e₀ using Sym2.ind with
      | _ a _ => exact Fintype.card_pos_iff.mpr ⟨a⟩
    rcases hreg with ⟨r, hr_pos, hdvd, ⟨iso⟩⟩
    have hr_le_n : r ≤ n := Nat.le_of_dvd hn_pos hdvd
    have hr_ge2 : 2 ≤ r := by
      by_contra hr1
      have hreq1 : r = 1 := by omega
      subst hreq1
      induction e₀ using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he₀
        have hadj_t := iso.map_rel_iff.mpr he₀
        simp only [turanGraph_one, bot_adj] at hadj_t
    have hsum :
        (∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e)) =
          ∑ _e ∈ G.edgeFinset, edgeLocalWeight r := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [edgeCliqueWeight_congr iso e]
      have hmap : e.map iso ∈ (turanGraph n r).edgeFinset := by
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          change s(iso a, iso b) ∈ (turanGraph n r).edgeFinset
          rw [mem_edgeFinset, mem_edgeSet]
          exact iso.map_rel_iff.mpr he
      rw [edgeCliqueWeight_turanGraph hr_ge2 hr_le_n hmap]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, iso.card_edgeFinset_eq,
      (card_edgeFinset_turanGraph_eq_iff_dvd n r hr_pos).mpr hdvd]
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'
    have hr_sub_ne : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      linarith
    dsimp only [edgeLocalWeight]
    field_simp [hr_ne, hr_sub_ne]

/-- **Sharp equality characterization for the Bradač–Malec–Tompkins theorem**: equality holds
in `bradac_malec_tompkins_le` if and only if `G` is a regular Turán graph with either `0`
vertices or at least one edge. -/
theorem bradac_malec_tompkins_eq_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset,
        (edgeCliqueWeight G e : ℝ) / ((edgeCliqueWeight G e : ℝ) - 1)) =
      (Fintype.card V : ℝ) ^ 2 / 2 ↔
      IsRegularTuranGraph G ∧ (Fintype.card V = 0 ∨ ¬ IsEmpty G.edgeSet) :=
  ⟨eq_imp_regular_turan G, fun ⟨hreg, hne⟩ ↦ regular_turan_imp_eq G hreg hne⟩

/-- Equivalent existential characterization of equality in `bradac_malec_tompkins_le`:
`G` is isomorphic to `turanGraph n r` for some divisor `r ∣ n` with `n = 0 ∨ 2 ≤ r`. -/
theorem bradac_malec_tompkins_eq_iff_exists {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset,
        (edgeCliqueWeight G e : ℝ) / ((edgeCliqueWeight G e : ℝ) - 1)) =
      (Fintype.card V : ℝ) ^ 2 / 2 ↔
      ∃ r : ℕ, (Fintype.card V = 0 ∨ 2 ≤ r) ∧ r ∣ Fintype.card V ∧
        Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  rw [bradac_malec_tompkins_eq_iff]
  set n := Fintype.card V
  constructor
  · rintro ⟨⟨r, hr_pos, hdvd, ⟨iso⟩⟩, hn0 | hedge⟩
    · exact ⟨r, Or.inl hn0, hdvd, ⟨iso⟩⟩
    · refine ⟨r, Or.inr ?_, hdvd, ⟨iso⟩⟩
      rw [not_isEmpty_iff] at hedge
      obtain ⟨⟨e₀, he₀⟩⟩ := hedge
      by_contra hr1
      have hreq1 : r = 1 := by omega
      subst hreq1
      induction e₀ using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he₀
        have hadj_t := iso.map_rel_iff.mpr he₀
        simp only [turanGraph_one, bot_adj] at hadj_t
  · rintro ⟨r, hn0 | hr2, hdvd, ⟨iso⟩⟩
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      have hG_bot : G = ⊥ := by
        ext x
        exact isEmptyElim x
      exact ⟨hG_bot ▸ isRegularTuranGraph_bot, Or.inl hn0⟩
    · have hr_pos : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hr2
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · exact ⟨⟨r, hr_pos, hdvd, ⟨iso⟩⟩, Or.inl hn0⟩
      · have hr_le_n : r ≤ n := Nat.le_of_dvd hn_pos hdvd
        refine ⟨⟨r, hr_pos, hdvd, ⟨iso⟩⟩, Or.inr ?_⟩
        rw [not_isEmpty_iff]
        let u : Fin n := ⟨0, hn_pos⟩
        let v : Fin n := ⟨1, lt_of_lt_of_le hr2 hr_le_n⟩
        have hadj_t : (turanGraph n r).Adj u v := by
          rw [turanGraph_adj]
          change 0 % r ≠ 1 % r
          rw [Nat.zero_mod, Nat.mod_eq_of_lt hr2]
          exact zero_ne_one
        refine ⟨⟨s(iso.symm u, iso.symm v), ?_⟩⟩
        rw [mem_edgeSet]
        exact iso.symm.map_rel_iff.mpr hadj_t

/-- **Bradač–Malec–Tompkins theorem**: edge-based localization of
Turán's theorem together with its sharp equality characterization. -/
theorem bradac_malec_tompkins_theorem {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset,
        (edgeCliqueWeight G e : ℝ) / ((edgeCliqueWeight G e : ℝ) - 1)) ≤
      (Fintype.card V : ℝ) ^ 2 / 2 ∧
    ((∑ e ∈ G.edgeFinset,
        (edgeCliqueWeight G e : ℝ) / ((edgeCliqueWeight G e : ℝ) - 1)) =
      (Fintype.card V : ℝ) ^ 2 / 2 ↔
      IsRegularTuranGraph G ∧ (Fintype.card V = 0 ∨ ¬ IsEmpty G.edgeSet)) :=
  ⟨bradac_malec_tompkins_le G, bradac_malec_tompkins_eq_iff G⟩

/-- Boundary counterexample on `(⊥ : SimpleGraph (Fin 2))` (`r = 1 ∣ 2`, `n = 2`): `G` is a
regular Turán graph, whereas the edge-localized sum equals `0 ≠ 2 = n^2 / 2`. -/
theorem bradac_malec_tompkins_counterexample_fin2 :
    IsRegularTuranGraph (⊥ : SimpleGraph (Fin 2)) ∧
      (∑ e ∈ (⊥ : SimpleGraph (Fin 2)).edgeFinset,
        (edgeCliqueWeight (⊥ : SimpleGraph (Fin 2)) e : ℝ) /
          ((edgeCliqueWeight (⊥ : SimpleGraph (Fin 2)) e : ℝ) - 1)) ≠
        (Fintype.card (Fin 2) : ℝ) ^ 2 / 2 := by
  refine ⟨isRegularTuranGraph_bot, ?_⟩
  simp only [edgeFinset_bot, Finset.sum_empty, Fintype.card_fin, Nat.cast_ofNat]
  norm_num

/-! ### 5. Recovering the Weak Turán Theorem (Remark 1.6) -/

/-- **Remark 1.6**: recovery of `weak_turan_theorem` (both the real-valued upper bound and the
equality characterization) directly from `bradac_malec_tompkins_theorem`. -/
theorem recover_weak_turan_from_edge_localization {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (hcf : G.CliqueFree (r + 1)) :
    (G.edgeFinset.card : ℝ) ≤
        ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) ∧
      ((G.edgeFinset.card : ℝ) =
          ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧ r ∣ Fintype.card V) := by
  set n := Fintype.card V
  by_cases hr2 : 2 ≤ r
  · have hk_le : ∀ e ∈ G.edgeFinset, edgeCliqueWeight G e ≤ r := by
      intro e he
      by_contra hgt
      have hge : r + 1 ≤ edgeCliqueWeight G e := by omega
      have hw_pos : 0 < edgeCliqueWeight G e := lt_of_lt_of_le (Nat.succ_pos r) hge
      obtain ⟨s, -, hs⟩ := exists_isNClique_edgeCliqueWeight hw_pos
      have hsub_le : r + 1 ≤ #s := hs.card_eq.symm ▸ hge
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hsub_le
      exact hcf t ⟨hs.isClique.subset ht_sub, ht_card⟩
    have hsum_le :
        (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) ≤
          ∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e) := by
      calc
        (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1))
          = ∑ _e ∈ G.edgeFinset, edgeLocalWeight r := by simp [edgeLocalWeight]
        _ ≤ ∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e) :=
          Finset.sum_le_sum fun e he ↦
            edgeLocalWeight_anti (two_le_edgeCliqueWeight_of_mem_edgeFinset he) (hk_le e he)
    obtain ⟨hloc_le, hloc_eq⟩ := bradac_malec_tompkins_theorem G
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have hfactor_pos : (0 : ℝ) < ((r : ℝ) - 1) / (r : ℝ) := div_pos hr_sub_pos hr_pos
    have hbound :
        (G.edgeFinset.card : ℝ) ≤ ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by
      have hmul := (hsum_le.trans hloc_le)
      calc
        (G.edgeFinset.card : ℝ)
          = ((G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1))) *
              (((r : ℝ) - 1) / (r : ℝ)) := by
            field_simp [hr_pos.ne', hr_sub_pos.ne']
        _ ≤ ((n : ℝ) ^ 2 / 2) * (((r : ℝ) - 1) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hmul hfactor_pos.le
        _ = ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by ring
    refine ⟨hbound, ?_⟩
    constructor
    · intro heq
      have hmul_eq :
          (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) = (n : ℝ) ^ 2 / 2 := by
        rw [heq]
        field_simp [hr_pos.ne', hr_sub_pos.ne']
      have hsum_eq :
          (∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e)) = (n : ℝ) ^ 2 / 2 :=
        le_antisymm hloc_le (hmul_eq ▸ hsum_le)
      obtain ⟨⟨r', hr'_pos, hdvd', ⟨iso'⟩⟩, hn0 | hedge⟩ := hloc_eq.mp hsum_eq
      · have hemptyV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
        have hn0' : n = 0 := hn0
        have hfin0 : Fintype.card (Fin n) = 0 := by
          rw [Fintype.card_fin]
          exact hn0'
        have hemptyFin : IsEmpty (Fin n) := Fintype.card_eq_zero_iff.mp hfin0
        refine ⟨⟨⟨Equiv.equivOfIsEmpty V (Fin n), fun {x} ↦ isEmptyElim x⟩⟩, ?_⟩
        rw [hn0']
        exact dvd_zero r
      · have hconst_eq :
            (∑ _e ∈ G.edgeFinset, edgeLocalWeight r) =
              ∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact hmul_eq.trans hsum_eq.symm
        have hpoint := (Finset.sum_eq_sum_iff_of_le (fun e he ↦
          edgeLocalWeight_anti (two_le_edgeCliqueWeight_of_mem_edgeFinset he)
            (hk_le e he))).mp hconst_eq
        rw [not_isEmpty_iff] at hedge
        obtain ⟨⟨e₀, he₀⟩⟩ := hedge
        have he₀_fin : e₀ ∈ G.edgeFinset := mem_edgeFinset.mpr he₀
        have hw_r : edgeCliqueWeight G e₀ = r :=
          ((edgeLocalWeight_eq_iff hr2 (two_le_edgeCliqueWeight_of_mem_edgeFinset he₀_fin)).mp
            (hpoint e₀ he₀_fin)).symm
        have hr'_le_n : r' ≤ n := by
          have hn_pos : 0 < n := by
            induction e₀ using Sym2.ind with
            | _ a _ => exact Fintype.card_pos_iff.mpr ⟨a⟩
          exact Nat.le_of_dvd hn_pos hdvd'
        have hr'_ge2 : 2 ≤ r' := by
          by_contra hr'1
          have hr'eq1 : r' = 1 := by omega
          subst hr'eq1
          induction e₀ using Sym2.ind with
          | _ a b =>
            rw [mem_edgeSet] at he₀
            have hadj_t := iso'.map_rel_iff.mpr he₀
            simp only [turanGraph_one, bot_adj] at hadj_t
        have hmap : e₀.map iso' ∈ (turanGraph n r').edgeFinset := by
          induction e₀ using Sym2.ind with
          | _ a b =>
            rw [mem_edgeSet] at he₀
            change s(iso' a, iso' b) ∈ (turanGraph n r').edgeFinset
            rw [mem_edgeFinset, mem_edgeSet]
            exact iso'.map_rel_iff.mpr he₀
        have hr_eq_r' : r = r' := by
          rw [← hw_r, edgeCliqueWeight_congr iso' e₀,
            edgeCliqueWeight_turanGraph hr'_ge2 hr'_le_n hmap]
        subst hr_eq_r'
        exact ⟨⟨iso'⟩, hdvd'⟩
    · rintro ⟨⟨iso⟩, hdvd⟩
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
        have hE : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦ by
          induction e using Sym2.ind with
          | _ a _ => exact isEmptyElim a
        simp [hE, n]
      · have hr_le_n : r ≤ n := Nat.le_of_dvd hn_pos hdvd
        have hedge : ¬ IsEmpty G.edgeSet := by
          rw [not_isEmpty_iff]
          let u : Fin n := ⟨0, hn_pos⟩
          let v : Fin n := ⟨1, lt_of_lt_of_le hr2 hr_le_n⟩
          have hadj_t : (turanGraph n r).Adj u v := by
            rw [turanGraph_adj]
            change 0 % r ≠ 1 % r
            rw [Nat.zero_mod, Nat.mod_eq_of_lt hr2]
            exact zero_ne_one
          refine ⟨⟨s(iso.symm u, iso.symm v), ?_⟩⟩
          rw [mem_edgeSet]
          exact iso.symm.map_rel_iff.mpr hadj_t
        have hsum_eq :
            (∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e)) = (n : ℝ) ^ 2 / 2 :=
          hloc_eq.mpr ⟨⟨r, hr, hdvd, ⟨iso⟩⟩, Or.inr hedge⟩
        have hsum_const :
            (∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e)) =
              (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) := by
          have hcongr :
              (∑ e ∈ G.edgeFinset, edgeLocalWeight (edgeCliqueWeight G e)) =
                ∑ _e ∈ G.edgeFinset, edgeLocalWeight r := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            rw [edgeCliqueWeight_congr iso e]
            have hmap : e.map iso ∈ (turanGraph n r).edgeFinset := by
              induction e using Sym2.ind with
              | _ a b =>
                rw [mem_edgeFinset, mem_edgeSet] at he
                change s(iso a, iso b) ∈ (turanGraph n r).edgeFinset
                rw [mem_edgeFinset, mem_edgeSet]
                exact iso.map_rel_iff.mpr he
            rw [edgeCliqueWeight_turanGraph hr2 hr_le_n hmap]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          rfl
        have hmul_eq :
            (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) = (n : ℝ) ^ 2 / 2 :=
          hsum_const.symm.trans hsum_eq
        calc
          (G.edgeFinset.card : ℝ)
            = ((G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1))) *
                (((r : ℝ) - 1) / (r : ℝ)) := by
              field_simp [hr_pos.ne', hr_sub_pos.ne']
          _ = ((n : ℝ) ^ 2 / 2) * (((r : ℝ) - 1) / (r : ℝ)) := by rw [hmul_eq]
          _ = ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by ring
  · classical
    have hr1 : r = 1 := by omega
    subst hr1
    have hE : G.edgeFinset = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        refine hcf {a, b} ⟨?_, Finset.card_pair he.ne⟩
        rw [SimpleGraph.isClique_iff]
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact he
        · exact he.symm
        · exact (hxy rfl).elim
    simp only [hE, Finset.card_empty, CharP.cast_eq_zero, Nat.cast_one, sub_self, mul_zero,
      zero_div, le_refl, one_dvd, and_true, true_iff, true_and]
    refine ⟨⟨Fintype.equivFin V, ?_⟩⟩
    intro u v
    rw [turanGraph_one, bot_adj]
    constructor
    · exact False.elim
    · intro hadj
      have hmem : s(u, v) ∈ G.edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet]
        exact hadj
      rw [hE] at hmem
      exact (Finset.notMem_empty _ hmem).elim

end Papers.arxiv_2504_02806
