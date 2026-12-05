module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, Yibo Ren, Hehui Wu,
   "Decomposition of Cliques into $k$-Star-Forests", arXiv:2509.18567,
   https://arxiv.org/abs/2509.18567. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18567.RootHypergraph
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic.Linarith

/-!
# Lower Bounds, Broken Double Star Uniqueness, and $2$- and $3$-Star-Forest Bounds

This module formalizes (under standard Lean axioms) the star-forest and $k$-star-forest lower
bounds, the broken double star construction and component-count uniqueness theorem, the exact
formula for $F_2(n)$, and the $3$-star-forest lower bound and extremal edge inequality from
`main.tex` (Section 1 and Subsection 2.1).

## Main declarations

- **Akiyama–Kano lower bound**: `Papers.arxiv_2509_18567.akiyama_kano_lower_bound`,
  `Papers.arxiv_2509_18567.akiyama_kano_lower_bound_ceil`,
  `Papers.arxiv_2509_18567.completeStarForestNumber_eq_of_ge_four`.
- **Broken double star construction and uniqueness**:
  `Papers.arxiv_2509_18567.brokenDoubleStar`,
  `Papers.arxiv_2509_18567.brokenDoubleStar_def`,
  `Papers.arxiv_2509_18567.brokenDoubleStar_castSucc`,
  `Papers.arxiv_2509_18567.brokenDoubleStar_last`,
  `Papers.arxiv_2509_18567.brokenDoubleStar_isKStarForest_two`,
  `Papers.arxiv_2509_18567.brokenDoubleStar_isKStarForest_last`,
  `Papers.arxiv_2509_18567.brokenDoubleStar_iSup_eq_top`,
  `Papers.arxiv_2509_18567.brokenDoubleStar_pairwise_disjoint`,
  `Papers.arxiv_2509_18567.brokenDoubleStar_componentCounts_of_even`,
  `Papers.arxiv_2509_18567.completeKStarForestNumber_ge_half_add_two`.
- **Exact $2$-star-forest number**:
  `Papers.arxiv_2509_18567.completeKStarForestNumber_two_ge`,
  `Papers.arxiv_2509_18567.completeKStarForestNumber_two_le`,
  `Papers.arxiv_2509_18567.thm_2_forest`,
  `Papers.arxiv_2509_18567.completeKStarForestNumber_two_three_eq_two`.
- **$3$-star-forest lower bound and extremal edge bound**:
  `Papers.arxiv_2509_18567.threeStar_five_mul_add_two_r_le`,
  `Papers.arxiv_2509_18567.completeKStarForestNumber_three_ge`,
  `Papers.arxiv_2509_18567.completeKStarForestNumber_three_ge_ceil`,
  `Papers.arxiv_2509_18567.threeStar_extremal_edge_bound`.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 64–95; Subsection 2.1,
lines 118–178; and line 181):
- Line 64 (Akiyama–Kano bound): `akiyama_kano_lower_bound`, `akiyama_kano_lower_bound_ceil`,
  `completeStarForestNumber_eq_of_ge_four`.
- `\label{thm:2-forest}` (lines 68–70, repaired to `n ≥ 4`): `completeKStarForestNumber_two_ge`,
  `completeKStarForestNumber_two_le`, `thm_2_forest`, `completeKStarForestNumber_two_three_eq_two`.
- Lines 72–77 and line 94: `brokenDoubleStar`,
  `brokenDoubleStar_isKStarForest_two`, `brokenDoubleStar_isKStarForest_last`,
  `brokenDoubleStar_iSup_eq_top`, `brokenDoubleStar_pairwise_disjoint`,
  `brokenDoubleStar_componentCounts_of_even`, `completeKStarForestNumber_ge_half_add_two`.
- `\label{subsec:3-star-lowerbound}` (lines 118–178) and line 181:
  `threeStar_five_mul_add_two_r_le`, `completeKStarForestNumber_three_ge`,
  `completeKStarForestNumber_three_ge_ceil`, `threeStar_extremal_edge_bound`.

## Formalization Notes

- In `main.tex` (Section 1, lines 68–70),
  the statement asserts `F_2(n) = \lceil 3n/4 \rceil` for all `n ≥ 3`. At `n = 3`, however, `K_3`
  decomposes into two `1`-star-forests (hence two `2`-star-forests), giving `F_2(3) = 2 < 3 =
  \lceil 9/4 \rceil` (`completeKStarForestNumber_two_three_eq_two`). The equality `F_2(n) = \lceil
  3n/4 \rceil` holds sharply for all `n ≥ 4` (`thm_2_forest`).
- In `\label{thm:broken double star}` (lines 74–77), uniqueness up to isomorphism fails at `n = 4`
  (`t = 2`), where `F_0 = K_{1,3}`, `F_1 = K_{1,2}`, `F_2 = K_2` has component counts `(1, 1, 1)`
  rather than `(2, 2, 2)`, and also fails at `n = 8` (`t = 4`, via flipping the orientation on one
  vertex pair). Under `t ≥ 3` (`n ≥ 6`), every `(t + 1)`-star-forest cover of `K_{2t}` uniquely
  realizes component counts `(t, 2, ..., 2)` (`brokenDoubleStar_componentCounts_of_even`); at
  `t = 1` (`n = 2`), `brokenDoubleStar 1` has counts `(0, 1)`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_18567

/-! ### 1. Private Helpers: Edge Counting, Center Deletion, and Ceilings -/

private lemma ncard_edgeSet_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n * (n - 1) / 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]

private lemma two_mul_ncard_edgeSet_top_fin (n : ℕ) :
    2 * (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n * (n - 1) := by
  rw [ncard_edgeSet_top_fin, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma ncard_edgeSet_top_le_sum_ncard {V : Type*} [Finite V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSup : ⨆ i, F i = ⊤) :
    (⊤ : SimpleGraph V).edgeSet.ncard ≤ ∑ i : Fin m, (F i).edgeSet.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hsub : (⊤ : SimpleGraph V).edgeFinset ⊆ Finset.univ.biUnion fun i ↦ (F i).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (⊤ : SimpleGraph V).Adj u v := he
      rw [← hSup, SimpleGraph.iSup_adj] at hadj
      obtain ⟨i, hi⟩ := hadj
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, SimpleGraph.mem_edgeFinset.mpr hi⟩
  have hcard : #(⊤ : SimpleGraph V).edgeFinset ≤ ∑ i : Fin m, #(F i).edgeFinset :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simpa only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hcard

private lemma ncard_edgeSet_top_eq_sum_ncard_of_pairwise {V : Type*} [Finite V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSup : ⨆ i, F i = ⊤)
    (hDisj : Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)) :
    (⊤ : SimpleGraph V).edgeSet.ncard = ∑ i : Fin m, (F i).edgeSet.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have heq : (⊤ : SimpleGraph V).edgeFinset = Finset.univ.biUnion fun i ↦ (F i).edgeFinset := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_biUnion]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [← hSup, SimpleGraph.iSup_adj]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  have hdisjF : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fun i ↦ (F i).edgeFinset := by
    intro i _ j _ hij
    rw [Function.onFun, ← Finset.disjoint_coe]
    simpa only [SimpleGraph.coe_edgeFinset] using hDisj hij
  have hcard : #(⊤ : SimpleGraph V).edgeFinset = ∑ i : Fin m, #(F i).edgeFinset := by
    rw [heq, Finset.card_biUnion hdisjF]
  simpa only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hcard

private lemma eq_bot_of_ncard_nontrivialComponents_eq_zero {V : Type*} [Finite V]
    {H : SimpleGraph V} (h : H.nontrivialComponents.ncard = 0) : H = ⊥ := by
  have hempty : H.nontrivialComponents = ∅ :=
    (Set.ncard_eq_zero (s := H.nontrivialComponents)).mp h
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have hmem : H.connectedComponentMk u ∈ H.nontrivialComponents :=
    SimpleGraph.mem_nontrivialComponents_iff_exists_adj.mpr ⟨u, v, huv, rfl⟩
  rw [hempty] at hmem
  exact hmem

private lemma exists_cover_pred_of_card_inc_le_one {n m : ℕ}
    (F : Fin m → SimpleGraph (Fin (n + 1))) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) {i₀ : Fin m}
    (hinc : #((SimpleGraph.starForestRootHypergraph F hSF).inc i₀) ≤ 1) :
    ∃ (c : Fin (n + 1)) (idx : Fin (m - 1) → Fin m),
      let ι := Fin.succAbove c
      let F' : Fin (m - 1) → SimpleGraph (Fin n) := fun j ↦
        { Adj := fun u v ↦ (F (idx j)).Adj (ι u) (ι v)
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun _ h ↦ (F (idx j)).loopless.irrefl _ h⟩ }
      (∀ j, Nonempty (F' j ≃g (F (idx j)).induce (Set.range ι))) ∧
        (∀ j, F' j ≤ ⊤) ∧ ⨆ j, F' j = ⊤ := by
  let B := SimpleGraph.starForestRootHypergraph F hSF
  have hcenter : ∃ c : Fin (n + 1), ∀ x ∈ B.inc i₀, x = c := by
    by_cases hne : (B.inc i₀).Nonempty
    · obtain ⟨c, hc⟩ := hne
      exact ⟨c, fun x hx ↦ Finset.card_le_one.mp hinc x hx c hc⟩
    · exact ⟨0, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨c, hc⟩ := hcenter
  let ι := Fin.succAbove c
  let idx : Fin (m - 1) → Fin m := fun j ↦
    if j.val < i₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  refine ⟨c, idx, fun j ↦ ⟨?iso⟩, fun _ ↦ le_top, ?cov⟩
  case iso =>
    exact
      { toEquiv := Equiv.ofBijective (fun u ↦ ⟨ι u, u, rfl⟩)
          ⟨fun _ _ hu ↦ Fin.succAbove_right_injective (congrArg Subtype.val hu),
           fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
        map_rel_iff' := Iff.rfl }
  case cov =>
    ext u v
    rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨j, hj⟩
      exact fun heq ↦ (F (idx j)).ne_of_adj hj (congrArg ι heq)
    · intro huv
      have huv' : (⊤ : SimpleGraph (Fin (n + 1))).Adj (ι u) (ι v) :=
        Fin.succAbove_right_injective.ne huv
      rw [← hSup, SimpleGraph.iSup_adj] at huv'
      obtain ⟨i, hi⟩ := huv'
      have hii₀ : i ≠ i₀ := by
        rintro rfl
        rcases SimpleGraph.starForestRootHypergraph_adj_mem F hSF hi with ⟨hu, _⟩ | ⟨hv, _⟩
        · exact Fin.succAbove_ne c u (hc (ι u) hu)
        · exact Fin.succAbove_ne c v (hc (ι v) hv)
      have hexj : ∃ j : Fin (m - 1), idx j = i := by
        by_cases hlt : i.val < i₀.val
        · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩
          dsimp only [idx]
          split_ifs
          rfl
        · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
          dsimp only [idx]
          have hne_val : i.val ≠ i₀.val := fun h ↦ hii₀ (Fin.ext h)
          split_ifs <;> dsimp only at * <;> omega
      obtain ⟨j, rfl⟩ := hexj
      exact ⟨j, hi⟩

private lemma completeStarForestNumber_pred_le_sub_one_of_card_inc_le_one {n m : ℕ}
    (F : Fin m → SimpleGraph (Fin (n + 1))) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) {i₀ : Fin m}
    (hinc : #((SimpleGraph.starForestRootHypergraph F hSF).inc i₀) ≤ 1) :
    SimpleGraph.completeStarForestNumber n ≤ m - 1 := by
  obtain ⟨c, idx, hiso, hle, hcov⟩ := exists_cover_pred_of_card_inc_le_one F hSF hSup hinc
  rw [SimpleGraph.completeStarForestNumber_def]
  exact SimpleGraph.starForestNumber_le_of_cover _
    (fun j ↦ (hiso j).some.isStarForest_iff.mpr ((hSF (idx j)).induce _)) hle hcov

private lemma completeStarForestNumber_sub_one_le_of_card_inc_le_one {n m : ℕ} (hn : 1 ≤ n)
    (F : Fin m → SimpleGraph (Fin n)) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) {i₀ : Fin m}
    (hinc : #((SimpleGraph.starForestRootHypergraph F hSF).inc i₀) ≤ 1) :
    SimpleGraph.completeStarForestNumber (n - 1) ≤ m - 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using
    completeStarForestNumber_pred_le_sub_one_of_card_inc_le_one F hSF hSup hinc

private lemma completeKStarForestNumber_pred_le_sub_one_of_card_inc_le_one {k n m : ℕ} (hk : 1 ≤ k)
    (F : Fin m → SimpleGraph (Fin (n + 1))) (hSF : ∀ i, (F i).IsKStarForest k)
    (hSup : ⨆ i, F i = ⊤) {i₀ : Fin m}
    (hinc : #((SimpleGraph.starForestRootHypergraph F
      (fun j ↦ (hSF j).isStarForest)).inc i₀) ≤ 1) :
    SimpleGraph.completeKStarForestNumber k n ≤ m - 1 := by
  obtain ⟨c, idx, hiso, hle, hcov⟩ :=
    exists_cover_pred_of_card_inc_le_one F (fun j ↦ (hSF j).isStarForest) hSup hinc
  rw [SimpleGraph.completeKStarForestNumber_def]
  exact SimpleGraph.kStarForestNumber_le_of_cover hk _
    (fun j ↦ ((hiso j).some.isKStarForest_iff k).mpr ((hSF (idx j)).induce _)) hle hcov

private lemma two_le_completeStarForestNumber_three :
    2 ≤ SimpleGraph.completeStarForestNumber 3 := by
  by_contra hlt
  have hle : SimpleGraph.completeStarForestNumber 3 ≤ 1 := by omega
  rw [SimpleGraph.completeStarForestNumber_def, SimpleGraph.starForestNumber_le_iff] at hle
  obtain ⟨F, hSF, hLe, hSup, _⟩ := hle
  have htop : F 0 = (⊤ : SimpleGraph (Fin 3)) := by
    ext u v
    refine ⟨fun h ↦ hLe 0 h, fun h ↦ ?_⟩
    rw [← hSup, SimpleGraph.iSup_adj] at h
    obtain ⟨i, hi⟩ := h
    rwa [Fin.eq_zero i] at hi
  exact SimpleGraph.not_isStarForest_completeGraph_three (htop ▸ hSF 0)

private lemma two_le_completeKStarForestNumber_three {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ SimpleGraph.completeKStarForestNumber k 3 := by
  by_contra hlt
  have hle : SimpleGraph.completeKStarForestNumber k 3 ≤ 1 := by omega
  rw [SimpleGraph.completeKStarForestNumber_def, SimpleGraph.kStarForestNumber_le_iff hk] at hle
  obtain ⟨F, hSF, hLe, hSup, _⟩ := hle
  have htop : F 0 = (⊤ : SimpleGraph (Fin 3)) := by
    ext u v
    refine ⟨fun h ↦ hLe 0 h, fun h ↦ ?_⟩
    rw [← hSup, SimpleGraph.iSup_adj] at h
    obtain ⟨i, hi⟩ := h
    rwa [Fin.eq_zero i] at hi
  exact SimpleGraph.not_isStarForest_completeGraph_three (htop ▸ (hSF 0).isStarForest)

private lemma three_mul_card_degGeVerts_three_le_sum {V E : Type*} (B : MultiHypergraph V E) :
    3 * #(degGeVerts B 3) ≤ ∑ v ∈ degGeVerts B 3, B.degree v := by
  calc
    3 * #(degGeVerts B 3) = ∑ _v ∈ degGeVerts B 3, 3 := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ v ∈ degGeVerts B 3, B.degree v :=
      Finset.sum_le_sum fun v hv ↦ (mem_degGeVerts_iff.mp hv).2

private lemma sum_ge_eq_mul_card_iff {α : Type*} {s : Finset α} {f : α → ℕ} {c : ℕ}
    (hge : ∀ x ∈ s, c ≤ f x) (hsum : ∑ x ∈ s, f x = c * #s) :
    ∀ x ∈ s, f x = c := by
  classical
  intro x hx
  have hrest : c * (#s - 1) ≤ ∑ y ∈ s.erase x, f y := by
    calc
      c * (#s - 1) = c * #(s.erase x) := by rw [Finset.card_erase_of_mem hx]
      _ = ∑ _y ∈ s.erase x, c := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ y ∈ s.erase x, f y := Finset.sum_le_sum fun y hy ↦ hge y (Finset.erase_subset x s hy)
  have hsplit : f x + ∑ y ∈ s.erase x, f y = c * #s := by
    rw [Finset.add_sum_erase s f hx, hsum]
  have hcpos : 1 ≤ #s := Finset.card_pos.mpr ⟨x, hx⟩
  have hxle : f x ≤ c := by
    have hmul : c * #s = c + c * (#s - 1) := by
      calc
        c * #s = c * (1 + (#s - 1)) := by rw [Nat.add_sub_cancel' hcpos]
        _ = c + c * (#s - 1) := by rw [Nat.mul_add, Nat.mul_one]
    omega
  exact le_antisymm hxle (hge x hx)

private lemma nat_ceil_div_two_eq (n : ℕ) : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by omega : n ≤ (n + 1) / 2 * 2)
    · by_contra hlt
      have hle : Nat.ceil ((n : ℝ) / 2) ≤ (n + 1) / 2 - 1 := by omega
      have hreal : (n : ℝ) / 2 ≤ (((n + 1) / 2 - 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
      rw [div_le_iff₀ (by positivity)] at hreal
      have hnat : n ≤ ((n + 1) / 2 - 1) * 2 := by exact_mod_cast hreal
      omega

private lemma nat_ceil_three_mul_div_four_eq (n : ℕ) :
    Nat.ceil ((3 * (n : ℝ)) / 4) = (3 * n + 3) / 4 := by
  by_cases hn : n = 0
  · subst hn; simp
  · refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by omega : 3 * n ≤ (3 * n + 3) / 4 * 4)
    · by_contra hlt
      have hle : Nat.ceil ((3 * (n : ℝ)) / 4) ≤ (3 * n + 3) / 4 - 1 := by omega
      have hreal : (3 * (n : ℝ)) / 4 ≤ (((3 * n + 3) / 4 - 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
      rw [div_le_iff₀ (by positivity)] at hreal
      have hnat : 3 * n ≤ ((3 * n + 3) / 4 - 1) * 4 := by exact_mod_cast hreal
      omega

/-! ### 2. Akiyama–Kano Lower Bound -/

/-- **Akiyama–Kano lower bound**: decomposing the complete graph `K_n` (`n ≥ 4`) into star forests
requires at least `(n + 1) / 2 + 1` star forests. -/
theorem akiyama_kano_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    (n + 1) / 2 + 1 ≤ SimpleGraph.completeStarForestNumber n := by
  induction n, hn using Nat.le_induction with
  | base =>
    by_contra hlt
    have hm : SimpleGraph.completeStarForestNumber 4 ≤ 2 := by omega
    rw [SimpleGraph.completeStarForestNumber_def, SimpleGraph.starForestNumber_le_iff] at hm
    obtain ⟨F, hSF, _, hSup, hDisj⟩ := hm
    have hsum_e : (F 0).edgeSet.ncard + (F 1).edgeSet.ncard = 6 := by
      have htot := ncard_edgeSet_top_eq_sum_ncard_of_pairwise F hSup hDisj
      rw [ncard_edgeSet_top_fin 4, Fin.sum_univ_two] at htot
      exact htot.symm
    have h0 := (hSF 0).ncard_edgeSet_add_ncard_nontrivialComponents_le_card
    have h1 := (hSF 1).ncard_edgeSet_add_ncard_nontrivialComponents_le_card
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h0 h1
    have hr0_ne : (F 0).nontrivialComponents.ncard ≠ 0 := by
      intro hr0
      have hbot : F 0 = ⊥ := eq_bot_of_ncard_nontrivialComponents_eq_zero hr0
      have he0 : (F 0).edgeSet.ncard = 0 := by rw [hbot, SimpleGraph.edgeSet_bot, Set.ncard_empty]
      omega
    have hr1_ne : (F 1).nontrivialComponents.ncard ≠ 0 := by
      intro hr1
      have hbot : F 1 = ⊥ := eq_bot_of_ncard_nontrivialComponents_eq_zero hr1
      have he1 : (F 1).edgeSet.ncard = 0 := by rw [hbot, SimpleGraph.edgeSet_bot, Set.ncard_empty]
      omega
    have hr0_eq : (F 0).nontrivialComponents.ncard = 1 := by omega
    have hinc0 : #((SimpleGraph.starForestRootHypergraph F hSF).inc 0) ≤ 1 := by
      rw [SimpleGraph.starForestRootHypergraph_card_inc, hr0_eq]
    have hpred := completeStarForestNumber_pred_le_sub_one_of_card_inc_le_one F hSF hSup hinc0
    have h2 := two_le_completeStarForestNumber_three
    omega
  | succ n hn ih =>
    by_contra hlt
    let m := SimpleGraph.completeStarForestNumber (n + 1)
    have hm : m ≤ (n + 2) / 2 := by change SimpleGraph.completeStarForestNumber (n + 1) ≤ _; omega
    obtain ⟨F, hSF, _, hSup, hDisj⟩ :
        ∃ F : Fin m → SimpleGraph (Fin (n + 1)),
          (∀ i, (F i).IsStarForest) ∧ (∀ i, F i ≤ ⊤) ∧ (⨆ i, F i = ⊤) ∧
            Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
      rw [← SimpleGraph.starForestNumber_le_iff, ← SimpleGraph.completeStarForestNumber_def]
    let B := SimpleGraph.starForestRootHypergraph F hSF
    by_cases hsmall : ∃ i₀ : Fin m, #(B.inc i₀) ≤ 1
    · obtain ⟨i₀, hi₀⟩ := hsmall
      have hm_pos : 1 ≤ m := Fin.pos i₀
      have hpred := completeStarForestNumber_pred_le_sub_one_of_card_inc_le_one F hSF hSup hi₀
      omega
    · push Not at hsmall
      have hedge_le : ∀ i : Fin m, (F i).edgeSet.ncard ≤ n - 1 := fun i ↦ by
        have hcomp : 2 ≤ (F i).nontrivialComponents.ncard := by
          rw [← SimpleGraph.starForestRootHypergraph_card_inc F hSF i]
          exact hsmall i
        have hle := (hSF i).ncard_edgeSet_add_ncard_nontrivialComponents_le_card
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
        omega
      have hsum : ∑ i : Fin m, (F i).edgeSet.ncard ≤ m * (n - 1) := by
        calc
          ∑ i : Fin m, (F i).edgeSet.ncard ≤ ∑ _i : Fin m, (n - 1) :=
            Finset.sum_le_sum fun i _ ↦ hedge_le i
          _ = m * (n - 1) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have htop : (⊤ : SimpleGraph (Fin (n + 1))).edgeSet.ncard =
          ∑ i : Fin m, (F i).edgeSet.ncard :=
        ncard_edgeSet_top_eq_sum_ncard_of_pairwise F hSup hDisj
      have hmul : (n + 1) * n ≤ 2 * m * (n - 1) := by
        have h2 := two_mul_ncard_edgeSet_top_fin (n + 1)
        simp only [Nat.add_sub_cancel] at h2
        calc
          (n + 1) * n = 2 * (⊤ : SimpleGraph (Fin (n + 1))).edgeSet.ncard := h2.symm
          _ = 2 * ∑ i : Fin m, (F i).edgeSet.ncard := by rw [htop]
          _ ≤ 2 * (m * (n - 1)) := Nat.mul_le_mul_left 2 hsum
          _ = 2 * m * (n - 1) := (Nat.mul_assoc 2 m _).symm
      have h2m : 2 * m ≤ n + 2 := by omega
      have hbound : 2 * m * (n - 1) ≤ (n + 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) h2m
      have hgap : (n + 2) * (n - 1) + 2 = (n + 1) * n := by
        zify [show 1 ≤ n by omega]
        ring
      omega

/-- Ceiling form of the Akiyama–Kano lower bound (`Nat.ceil (n / 2) + 1 ≤ F(n)` for `n ≥ 4`). -/
theorem akiyama_kano_lower_bound_ceil {n : ℕ} (hn : 4 ≤ n) :
    Nat.ceil ((n : ℝ) / 2) + 1 ≤ SimpleGraph.completeStarForestNumber n := by
  rw [nat_ceil_div_two_eq]
  exact akiyama_kano_lower_bound hn

/-! ### 3. Broken Double Star Construction and `thm:broken double star` -/

/-- The **broken double star** family on `2 * t` vertices:
- For `i : Fin t`, the `2`-star-forest on centers `{i, i + t}` whose center `i` takes leaves
  `i + 1, ..., i + t - 1` modulo `2 * t` and whose center `i + t` takes the remaining `t - 1`
  leaves;
- For `Fin.last t`, the `t`-edge matching pairing `j` (`j < t`) with `j + t`. -/
def brokenDoubleStar (t : ℕ) : Fin (t + 1) → SimpleGraph (Fin (2 * t)) :=
  fun i ↦
    if h : i.val < t then
      SimpleGraph.starForestOfMap
        ({⟨i.val, by omega⟩, ⟨i.val + t, by omega⟩} : Finset (Fin (2 * t)))
        (fun x ↦ if (x.val + 2 * t - i.val) % (2 * t) < t
          then ⟨i.val, by omega⟩ else ⟨i.val + t, by omega⟩)
    else
      SimpleGraph.starForestOfMap
        (Finset.univ.image fun j : Fin t ↦ ⟨j.val, by omega⟩)
        (fun x ↦ if t ≤ x.val then ⟨x.val - t, by omega⟩ else x)

/-- Definitional expansion of `brokenDoubleStar`. -/
lemma brokenDoubleStar_def (t : ℕ) (i : Fin (t + 1)) :
    brokenDoubleStar t i =
      if h : i.val < t then
        SimpleGraph.starForestOfMap
          ({⟨i.val, by omega⟩, ⟨i.val + t, by omega⟩} : Finset (Fin (2 * t)))
          (fun x ↦ if (x.val + 2 * t - i.val) % (2 * t) < t
            then ⟨i.val, by omega⟩ else ⟨i.val + t, by omega⟩)
      else
        SimpleGraph.starForestOfMap
          (Finset.univ.image fun j : Fin t ↦ ⟨j.val, by omega⟩)
          (fun x ↦ if t ≤ x.val then ⟨x.val - t, by omega⟩ else x) := by rfl

/-- Formula for `brokenDoubleStar t` at index `i.castSucc` (`i : Fin t`). -/
lemma brokenDoubleStar_castSucc (t : ℕ) (i : Fin t) :
    brokenDoubleStar t i.castSucc =
      SimpleGraph.starForestOfMap
        ({⟨i.val, by omega⟩, ⟨i.val + t, by omega⟩} : Finset (Fin (2 * t)))
        (fun x ↦ if (x.val + 2 * t - i.val) % (2 * t) < t
          then ⟨i.val, by omega⟩ else ⟨i.val + t, by omega⟩) := by
  dsimp only [brokenDoubleStar]
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

/-- Formula for `brokenDoubleStar t` at the matching index `Fin.last t`. -/
lemma brokenDoubleStar_last (t : ℕ) :
    brokenDoubleStar t (Fin.last t) =
      SimpleGraph.starForestOfMap
        (Finset.univ.image fun j : Fin t ↦ ⟨j.val, by omega⟩)
        (fun x ↦ if t ≤ x.val then ⟨x.val - t, by omega⟩ else x) := by
  dsimp only [brokenDoubleStar]
  split_ifs with h
  · simp only [Fin.val_last, lt_self_iff_false] at h
  · rfl

/-- Each of the first `t` graphs in `brokenDoubleStar t` is a `2`-star-forest. -/
theorem brokenDoubleStar_isKStarForest_two (t : ℕ) (i : Fin t) :
    (brokenDoubleStar t i.castSucc).IsKStarForest 2 := by
  rw [brokenDoubleStar_castSucc]
  exact SimpleGraph.isKStarForest_starForestOfMap_of_le _ _ Finset.card_le_two

/-- The final graph `brokenDoubleStar t (Fin.last t)` is a `t`-star-forest. -/
theorem brokenDoubleStar_isKStarForest_last (t : ℕ) :
    (brokenDoubleStar t (Fin.last t)).IsKStarForest t := by
  rw [brokenDoubleStar_last]
  refine SimpleGraph.isKStarForest_starForestOfMap_of_le _ _ ?_
  exact Finset.card_image_le.trans (by simp)

private lemma brokenDoubleStar_isStarForest (t : ℕ) (i : Fin (t + 1)) :
    (brokenDoubleStar t i).IsStarForest := by
  by_cases h : i.val < t
  · have heq : i = (⟨i.val, h⟩ : Fin t).castSucc := Fin.ext rfl
    rw [heq]
    exact (brokenDoubleStar_isKStarForest_two t ⟨i.val, h⟩).isStarForest
  · have heq : i = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega)
    rw [heq]
    exact (brokenDoubleStar_isKStarForest_last t).isStarForest

private lemma mod_sub_lt_t_iff {t : ℕ} {i : Fin t} {x : Fin (2 * t)} :
    (x.val + 2 * t - i.val) % (2 * t) < t ↔ i.val ≤ x.val ∧ x.val < i.val + t := by
  by_cases hix : i.val ≤ x.val
  · have heq : x.val + 2 * t - i.val = (x.val - i.val) + 2 * t := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma brokenDoubleStar_castSucc_adj_of_lt {t : ℕ} {i : Fin t} {u v : Fin (2 * t)}
    (huv : u.val < v.val) :
    (brokenDoubleStar t i.castSucc).Adj u v ↔
      (u.val = i.val ∧ v.val < i.val + t) ∨ u.val = i.val + t ∨
        (v.val = i.val + t ∧ u.val < i.val) := by
  rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hne : u ≠ v := Fin.ne_of_lt huv
  have ht : 1 ≤ t := Fin.pos i
  constructor
  · rintro ⟨_, ⟨hu, hv, hπ⟩ | ⟨hv, hu, hπ⟩⟩
    · rcases hu with hui | huit
      · have hu_val : u.val = i.val := by rw [hui]
        left
        refine ⟨hu_val, ?_⟩
        by_cases hlt : (v.val + 2 * t - i.val) % (2 * t) < t
        · exact (mod_sub_lt_t_iff.mp hlt).2
        · exfalso
          split_ifs at hπ
          have hπv := congrArg Fin.val hπ
          dsimp only at hπv
          omega
      · exact Or.inr (Or.inl (by rw [huit]))
    · rcases hv with hvi | hvit
      · exfalso
        have hv_val : v.val = i.val := by rw [hvi]
        have hlt : ¬ (u.val + 2 * t - i.val) % (2 * t) < t := by
          rw [mod_sub_lt_t_iff]
          omega
        split_ifs at hπ
        have hπv := congrArg Fin.val hπ
        dsimp only at hπv
        omega
      · have hv_val : v.val = i.val + t := by rw [hvit]
        right; right
        refine ⟨hv_val, ?_⟩
        by_contra hge
        have hlt : (u.val + 2 * t - i.val) % (2 * t) < t := by
          rw [mod_sub_lt_t_iff]
          omega
        split_ifs at hπ
        have hπv := congrArg Fin.val hπ
        dsimp only at hπv
        omega
  · rintro (⟨hui, hvt⟩ | huit | ⟨hvit, hui⟩)
    · have hlt : (v.val + 2 * t - i.val) % (2 * t) < t := by
        rw [mod_sub_lt_t_iff]
        omega
      have hπ : (if (v.val + 2 * t - i.val) % (2 * t) < t
          then (⟨i.val, by omega⟩ : Fin (2 * t)) else ⟨i.val + t, by omega⟩) = u := by
        split_ifs
        exact Fin.ext (by dsimp only; omega)
      refine ⟨hne, Or.inl ⟨Or.inl (Fin.ext hui), not_or.mpr ?_, hπ⟩⟩
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · have hlt : ¬ (v.val + 2 * t - i.val) % (2 * t) < t := by
        rw [mod_sub_lt_t_iff]
        omega
      have hπ : (if (v.val + 2 * t - i.val) % (2 * t) < t
          then (⟨i.val, by omega⟩ : Fin (2 * t)) else ⟨i.val + t, by omega⟩) = u := by
        split_ifs
        exact Fin.ext (by dsimp only; omega)
      refine ⟨hne, Or.inl ⟨Or.inr (Fin.ext huit), not_or.mpr ?_, hπ⟩⟩
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · have hlt : ¬ (u.val + 2 * t - i.val) % (2 * t) < t := by
        rw [mod_sub_lt_t_iff]
        omega
      have hπ : (if (u.val + 2 * t - i.val) % (2 * t) < t
          then (⟨i.val, by omega⟩ : Fin (2 * t)) else ⟨i.val + t, by omega⟩) = v := by
        split_ifs
        exact Fin.ext (by dsimp only; omega)
      refine ⟨hne, Or.inr ⟨Or.inr (Fin.ext hvit), not_or.mpr ?_, hπ⟩⟩
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩

private lemma brokenDoubleStar_last_adj_of_lt {t : ℕ} {u v : Fin (2 * t)} (huv : u.val < v.val) :
    (brokenDoubleStar t (Fin.last t)).Adj u v ↔ v.val = u.val + t := by
  rw [brokenDoubleStar_last, SimpleGraph.starForestOfMap_adj]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hne : u ≠ v := Fin.ne_of_lt huv
  constructor
  · rintro ⟨_, ⟨⟨j, hju⟩, hnv, hπ⟩ | ⟨⟨j, hjv⟩, hnu, _⟩⟩
    · have hu_val : u.val = j.val := by have := congrArg Fin.val hju; dsimp only at this; omega
      have hge : t ≤ v.val := by
        by_contra hlt
        exact hnv ⟨⟨v.val, by omega⟩, Fin.ext rfl⟩
      split_ifs at hπ
      have hπv := congrArg Fin.val hπ
      dsimp only at hπv
      omega
    · have hv_val : v.val = j.val := by have := congrArg Fin.val hjv; dsimp only at this; omega
      exfalso
      exact hnu ⟨⟨u.val, by omega⟩, Fin.ext rfl⟩
  · intro hvut
    have hge : t ≤ v.val := by omega
    have hπ : (if t ≤ v.val then (⟨v.val - t, by omega⟩ : Fin (2 * t)) else v) = u := by
      split_ifs
      exact Fin.ext (by dsimp only; omega)
    refine ⟨hne, Or.inl ⟨⟨⟨u.val, by omega⟩, rfl⟩, ?_, hπ⟩⟩
    rintro ⟨j, hju⟩
    have := congrArg Fin.val hju
    dsimp only at this
    omega

private lemma brokenDoubleStar_unique_lt {t : ℕ} {u v : Fin (2 * t)} (huv : u.val < v.val)
    {i j : Fin (t + 1)} (hi : (brokenDoubleStar t i).Adj u v)
    (hj : (brokenDoubleStar t j).Adj u v) : i = j := by
  by_cases hit : i.val < t <;> by_cases hjt : j.val < t
  · have hi' : i = (⟨i.val, hit⟩ : Fin t).castSucc := Fin.ext rfl
    have hj' : j = (⟨j.val, hjt⟩ : Fin t).castSucc := Fin.ext rfl
    rw [hi', brokenDoubleStar_castSucc_adj_of_lt huv] at hi
    rw [hj', brokenDoubleStar_castSucc_adj_of_lt huv] at hj
    dsimp only at hi hj
    rcases hi with ⟨hi1, hi2⟩ | hi3 | ⟨hi4, hi5⟩ <;>
      rcases hj with ⟨hj1, hj2⟩ | hj3 | ⟨hj4, hj5⟩ <;>
      exact Fin.ext (by omega)
  · have hi' : i = (⟨i.val, hit⟩ : Fin t).castSucc := Fin.ext rfl
    have hj' : j = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hi', brokenDoubleStar_castSucc_adj_of_lt huv] at hi
    rw [hj', brokenDoubleStar_last_adj_of_lt huv] at hj
    dsimp only at hi
    rcases hi with ⟨hi1, hi2⟩ | hi3 | ⟨hi4, hi5⟩ <;> omega
  · have hi' : i = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega)
    have hj' : j = (⟨j.val, hjt⟩ : Fin t).castSucc := Fin.ext rfl
    rw [hi', brokenDoubleStar_last_adj_of_lt huv] at hi
    rw [hj', brokenDoubleStar_castSucc_adj_of_lt huv] at hj
    dsimp only at hj
    rcases hj with ⟨hj1, hj2⟩ | hj3 | ⟨hj4, hj5⟩ <;> omega
  · exact Fin.ext (by omega)

/-- The `t + 1` star forests of `brokenDoubleStar t` cover `K_{2t}` for every `t : ℕ`. -/
theorem brokenDoubleStar_iSup_eq_top (t : ℕ) :
    ⨆ i : Fin (t + 1), brokenDoubleStar t i = ⊤ := by
  ext u v
  rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
  refine ⟨fun ⟨i, hi⟩ ↦ (brokenDoubleStar t i).ne_of_adj hi, fun huv ↦ ?_⟩
  have hlt_cover : ∀ a b : Fin (2 * t), a.val < b.val →
      ∃ i : Fin (t + 1), (brokenDoubleStar t i).Adj a b := by
    intro a b hab
    by_cases heq : b.val = a.val + t
    · exact ⟨Fin.last t, (brokenDoubleStar_last_adj_of_lt hab).mpr heq⟩
    · by_cases hsmall : b.val - a.val < t
      · by_cases ha : a.val < t
        · refine ⟨(⟨a.val, ha⟩ : Fin t).castSucc,
            (brokenDoubleStar_castSucc_adj_of_lt hab).mpr ?_⟩
          exact Or.inl ⟨rfl, by dsimp only; omega⟩
        · refine ⟨(⟨a.val - t, by omega⟩ : Fin t).castSucc,
            (brokenDoubleStar_castSucc_adj_of_lt hab).mpr ?_⟩
          exact Or.inr (Or.inl (by dsimp only; omega))
      · refine ⟨(⟨b.val - t, by omega⟩ : Fin t).castSucc,
          (brokenDoubleStar_castSucc_adj_of_lt hab).mpr ?_⟩
        exact Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
  · exact hlt_cover u v h
  · obtain ⟨i, hi⟩ := hlt_cover v u h
    exact ⟨i, hi.symm⟩

/-- The `t + 1` star forests of `brokenDoubleStar t` are pairwise edge-disjoint for `t : ℕ`. -/
theorem brokenDoubleStar_pairwise_disjoint (t : ℕ) :
    Pairwise (fun i j ↦
      Disjoint (brokenDoubleStar t i).edgeSet (brokenDoubleStar t j).edgeSet) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro e hei hej
  induction e using Sym2.ind with
  | _ u v =>
    have hadj_i : (brokenDoubleStar t i).Adj u v := hei
    have hadj_j : (brokenDoubleStar t j).Adj u v := hej
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ((brokenDoubleStar t i).ne_of_adj hadj_i)) with
        h | h
    · exact hij (brokenDoubleStar_unique_lt h hadj_i hadj_j)
    · exact hij (brokenDoubleStar_unique_lt h hadj_i.symm hadj_j.symm)

/-- Exact star-forest number of `K_n` for all `n ≥ 4`: `F(n) = (n + 1) / 2 + 1`. -/
theorem completeStarForestNumber_eq_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.completeStarForestNumber n = (n + 1) / 2 + 1 := by
  refine le_antisymm ?_ (akiyama_kano_lower_bound hn)
  let t := (n + 1) / 2
  have ht : 1 ≤ t := by omega
  have hle : n ≤ 2 * t := by omega
  refine (SimpleGraph.completeStarForestNumber_mono hle).trans ?_
  rw [SimpleGraph.completeStarForestNumber_def]
  exact SimpleGraph.starForestNumber_le_of_cover (brokenDoubleStar t)
    (brokenDoubleStar_isStarForest t) (fun _ ↦ le_top) (brokenDoubleStar_iSup_eq_top t)

/-- **Component-count uniqueness for `t + 1` star-forest covers of `K_{2t}` (`t ≥ 3`)**: in any
cover of `K_{2t}` by `t + 1` star forests, a unique forest has `t` nontrivial components and all
remaining `t` forests have `2` nontrivial components each. -/
theorem brokenDoubleStar_componentCounts_of_even {t : ℕ} (ht : 3 ≤ t)
    (F : Fin (t + 1) → SimpleGraph (Fin (2 * t))) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) :
    ∃! i₀ : Fin (t + 1),
      (F i₀).nontrivialComponents.ncard = t ∧
        ∀ i : Fin (t + 1), i ≠ i₀ → (F i).nontrivialComponents.ncard = 2 := by
  let B := SimpleGraph.starForestRootHypergraph F hSF
  have hinc_ge2 : ∀ i : Fin (t + 1), 2 ≤ #(B.inc i) := by
    intro i₀
    by_contra hlt
    have hle1 : #((SimpleGraph.starForestRootHypergraph F hSF).inc i₀) ≤ 1 := by
      change #(B.inc i₀) ≤ 1
      omega
    have hpred :=
      completeStarForestNumber_sub_one_le_of_card_inc_le_one (by omega : 1 ≤ 2 * t) F hSF hSup hle1
    have hlow := akiyama_kano_lower_bound (n := 2 * t - 1) (by omega)
    have heq : 2 * t - 1 + 1 = 2 * t := by omega
    rw [heq] at hlow
    omega
  have hmin : ∀ v : Fin (2 * t), 1 ≤ B.degree v :=
    prop_no_isolated_vertex_fin F hSF hSup (by omega)
  have hedge_top : t * (2 * t - 1) ≤ ∑ i : Fin (t + 1), (F i).edgeSet.ncard := by
    have hle := ncard_edgeSet_top_le_sum_ncard F hSup
    rw [ncard_edgeSet_top_fin (2 * t)] at hle
    have hdiv : 2 * t * (2 * t - 1) / 2 = t * (2 * t - 1) := by
      rw [Nat.mul_assoc 2 t (2 * t - 1), Nat.mul_div_right _ (by decide)]
    rwa [hdiv] at hle
  have hsum_add : ∑ i : Fin (t + 1), ((F i).edgeSet.ncard + #(B.inc i)) ≤ (t + 1) * (2 * t) := by
    calc
      ∑ i : Fin (t + 1), ((F i).edgeSet.ncard + #(B.inc i))
        ≤ ∑ _i : Fin (t + 1), (2 * t) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [SimpleGraph.starForestRootHypergraph_card_inc]
          have hle := (hSF i).ncard_edgeSet_add_ncard_nontrivialComponents_le_card
          rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
      _ = (t + 1) * (2 * t) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hsum_inc_le : ∑ i : Fin (t + 1), #(B.inc i) ≤ 3 * t := by
    rw [Finset.sum_add_distrib] at hsum_add
    have hmul1 : t * (2 * t - 1) + t = 2 * (t * t) := by
      calc
        t * (2 * t - 1) + t = t * ((2 * t - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = t * (2 * t) := by rw [Nat.sub_add_cancel (by omega)]
        _ = 2 * (t * t) := by ring
    have hmul2 : (t + 1) * (2 * t) = 2 * (t * t) + 2 * t := by ring
    omega
  have hsum_deg_le : ∑ v : Fin (2 * t), B.degree v ≤ 3 * t := by
    rw [sum_degree_eq_sum_card_inc_starForest]
    exact hsum_inc_le
  have hcard_part := card_verts_eq_degOne_add_degTwo_add_degGeThree_starForest F hSF hmin
  rw [Fintype.card_fin] at hcard_part
  have hdeg_part := sum_degree_starForest_eq_degOne_add_two_degTwo_add_sum_degGeThree F hSF hmin
  have hge3 := three_mul_card_degGeVerts_three_le_sum B
  dsimp only [B] at hsum_deg_le hge3
  have hp2_ne : (degVerts B 2).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hp2_zero : #(degVerts B 2) = 0 := by rw [hempty, Finset.card_empty]
    have hp1_le : #(degVerts B 1) ≤ t + 1 := by
      rw [← card_degOneEdges_eq F hSF hSup]
      simpa [Finset.card_fin] using Finset.card_le_univ (degOneEdges B)
    dsimp only [B] at hp2_zero hp1_le
    omega
  have hp1_le : #(degVerts B 1) + 1 ≤ t + 1 :=
    degOne_card_le_edges_sub_of_degTwo_nonempty F hSF hSup hp2_ne
  dsimp only [B] at hp1_le
  have hp1_eq : #(degVerts B 1) = t := by dsimp only [B]; omega
  have hp2_eq : #(degVerts B 2) = t := by dsimp only [B]; omega
  have hp3_eq : #(degGeVerts B 3) = 0 := by dsimp only [B]; omega
  have hS3_eq : ∑ v ∈ degGeVerts B 3, B.degree v = 0 := by dsimp only [B]; omega
  have hsum_inc_eq : ∑ i : Fin (t + 1), #(B.inc i) = 3 * t := by
    rw [← sum_degree_eq_sum_card_inc_starForest]
    omega
  have hdeg1_edges_card : #(degOneEdges B) = t := by
    rw [card_degOneEdges_eq F hSF hSup, hp1_eq]
  have hex_i₀ : ∃ i₀ : Fin (t + 1), i₀ ∉ degOneEdges B := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (t + 1))) ⊆ degOneEdges B := fun i _ ↦ hall i
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_fin, hdeg1_edges_card] at hcard_le
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hcompl_eq : degOneEdges B = Finset.univ.erase i₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hi₀ (heq ▸ hi), Finset.mem_univ i⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, hdeg1_edges_card]
      omega
  have hdeg2_sub : degVerts B 2 ⊆ B.inc i₀ := by
    intro v hv
    have hdv : B.degree v = 2 := (mem_degVerts_iff.mp hv).2
    have hcard2 : #(B.incEdges v) = 2 := by rwa [← MultiHypergraph.degree_def]
    obtain ⟨j₁, j₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hvj₁ : v ∈ B.inc j₁ :=
      (MultiHypergraph.mem_incEdges_iff.mp (hpair ▸ Finset.mem_insert_self j₁ {j₂})).2
    have hvj₂ : v ∈ B.inc j₂ :=
      (MultiHypergraph.mem_incEdges_iff.mp
        (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))).2
    by_cases hj₁ : j₁ = i₀
    · exact hj₁ ▸ hvj₁
    · by_cases hj₂ : j₂ = i₀
      · exact hj₂ ▸ hvj₂
      · exfalso
        have hm₁ : j₁ ∈ degOneEdges B := by
          rw [hcompl_eq]
          exact Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ _⟩
        have hm₂ : j₂ ∈ degOneEdges B := by
          rw [hcompl_eq]
          exact Finset.mem_erase.mpr ⟨hj₂, Finset.mem_univ _⟩
        obtain ⟨_, q₁, hq₁, hq₁i⟩ := mem_degOneEdges_iff.mp hm₁
        obtain ⟨_, q₂, hq₂, hq₂i⟩ := mem_degOneEdges_iff.mp hm₂
        exact not_degTwo_adjacent_two_degOne F hSF hSup hdv.le hne hvj₁ hvj₂ hq₁i hq₂i
          (mem_degVerts_iff.mp hq₁).2 (mem_degVerts_iff.mp hq₂).2
  have hi₀_ge : t ≤ #(B.inc i₀) := by
    calc
      t = #(degVerts B 2) := hp2_eq.symm
      _ ≤ #(B.inc i₀) := Finset.card_le_card hdeg2_sub
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ #(B.inc i)) (Finset.mem_univ i₀)
  rw [hsum_inc_eq] at hsplit
  have hrest_ge : 2 * t ≤ ∑ i ∈ Finset.univ.erase i₀, #(B.inc i) := by
    calc
      2 * t = 2 * #(Finset.univ.erase i₀ : Finset (Fin (t + 1))) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        simp
      _ = ∑ _i ∈ Finset.univ.erase i₀, 2 := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, #(B.inc i) :=
        Finset.sum_le_sum fun i _ ↦ hinc_ge2 i
  have hi₀_eq : #(B.inc i₀) = t := by omega
  have hrest_eq : ∑ i ∈ Finset.univ.erase i₀, #(B.inc i) =
      2 * #(Finset.univ.erase i₀ : Finset (Fin (t + 1))) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    omega
  have hother_eq : ∀ i : Fin (t + 1), i ≠ i₀ → #(B.inc i) = 2 := fun i hi ↦
    sum_ge_eq_mul_card_iff (fun j _ ↦ hinc_ge2 j) hrest_eq i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  refine ⟨i₀, ⟨?_, fun i hi ↦ ?_⟩, fun i₁ ⟨hi₁t, _⟩ ↦ ?_⟩
  · rw [← SimpleGraph.starForestRootHypergraph_card_inc F hSF i₀]
    exact hi₀_eq
  · rw [← SimpleGraph.starForestRootHypergraph_card_inc F hSF i]
    exact hother_eq i hi
  · by_contra hne
    have hi₁2 : (F i₁).nontrivialComponents.ncard = 2 := by
      rw [← SimpleGraph.starForestRootHypergraph_card_inc F hSF i₁]
      exact hother_eq i₁ hne
    omega

/-- For `k ≥ 2` and even `n > 2k`, decomposing `K_n` into `k`-star-forests requires at least
`n / 2 + 2` forests. -/
theorem completeKStarForestNumber_ge_half_add_two {k n : ℕ} (hk : 2 ≤ k) (heven : 2 ∣ n)
    (hkn : 2 * k < n) :
    n / 2 + 2 ≤ SimpleGraph.completeKStarForestNumber k n := by
  obtain ⟨t, rfl⟩ := heven
  have ht3 : 3 ≤ t := by omega
  have hk_lt : k < t := by omega
  have hdiv : 2 * t / 2 = t := Nat.mul_div_right t (by decide)
  rw [hdiv]
  by_contra hlt
  have hm : SimpleGraph.completeKStarForestNumber k (2 * t) ≤ t + 1 := by omega
  rw [SimpleGraph.completeKStarForestNumber_def,
    SimpleGraph.kStarForestNumber_le_iff (by omega : 1 ≤ k)] at hm
  obtain ⟨F, hSF, _, hSup, _⟩ := hm
  obtain ⟨i₀, ⟨hi₀t, _⟩, _⟩ :=
    brokenDoubleStar_componentCounts_of_even ht3 F (fun i ↦ (hSF i).isStarForest) hSup
  have hle_k : (F i₀).nontrivialComponents.ncard ≤ k := by
    have henc := (hSF i₀).encard_nontrivialComponents_le
    have hfin := Set.finite_of_encard_le_coe henc
    rw [← hfin.cast_ncard_eq] at henc
    exact Nat.cast_le.mp henc
  omega

/-! ### 4. Exact $2$-Star-Forest Number (`thm:2-forest`, `n ≥ 4`) -/

/-- Lower bound `3 * n ≤ 4 * F_2(n)` for all `n ≥ 4`. -/
theorem completeKStarForestNumber_two_ge {n : ℕ} (hn : 4 ≤ n) :
    3 * n ≤ 4 * SimpleGraph.completeKStarForestNumber 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn4 : n = 4
    · subst hn4
      have h1 := akiyama_kano_lower_bound (by decide : 4 ≤ 4)
      have h2 :=
        (⊤ : SimpleGraph (Fin 4)).starForestNumber_le_kStarForestNumber (k := 2) (by decide)
      rw [← SimpleGraph.completeStarForestNumber_def,
        ← SimpleGraph.completeKStarForestNumber_def] at h2
      omega
    · have hn5 : 5 ≤ n := by omega
      let m := SimpleGraph.completeKStarForestNumber 2 n
      by_contra hlt
      have hm_lt : 4 * m < 3 * n := by
        dsimp only [m]
        omega
      have hm_n : m + 1 < n := by omega
      obtain ⟨F, hSF, _, hSup, _⟩ :
          ∃ F : Fin m → SimpleGraph (Fin n),
            (∀ i, (F i).IsKStarForest 2) ∧ (∀ i, F i ≤ ⊤) ∧ (⨆ i, F i = ⊤) ∧
              Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
        rw [← SimpleGraph.kStarForestNumber_le_iff (by decide : 1 ≤ 2),
          ← SimpleGraph.completeKStarForestNumber_def]
      let hSF' : ∀ i, (F i).IsStarForest := fun i ↦ (hSF i).isStarForest
      let B := SimpleGraph.starForestRootHypergraph F hSF'
      by_cases hsmall : ∃ i₀ : Fin m, #(B.inc i₀) ≤ 1
      · obtain ⟨i₀, hi₀⟩ := hsmall
        have hm_pos : 1 ≤ m := Fin.pos i₀
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hpred :=
          completeKStarForestNumber_pred_le_sub_one_of_card_inc_le_one
            (by decide : 1 ≤ 2) F hSF hSup hi₀
        have hih := ih n' (by omega) (by omega)
        omega
      · push Not at hsmall
        have hinc_eq : ∀ i : Fin m, #(B.inc i) = 2 := fun i ↦
          le_antisymm (SimpleGraph.starForestRootHypergraph_card_inc_le F hSF i) (hsmall i)
        have hmin : ∀ v : Fin n, 1 ≤ B.degree v :=
          prop_no_isolated_vertex_fin F hSF' hSup hm_n
        have hcard_part :=
          card_verts_eq_degOne_add_degTwo_add_degGeThree_starForest F hSF' hmin
        rw [Fintype.card_fin] at hcard_part
        have hdeg_part :=
          sum_degree_starForest_eq_degOne_add_two_degTwo_add_sum_degGeThree F hSF' hmin
        have hdeg_sum : ∑ v : Fin n, B.degree v = 2 * m := by
          rw [sum_degree_eq_sum_card_inc_starForest]
          calc
            ∑ i : Fin m, #(B.inc i) = ∑ _i : Fin m, 2 := Finset.sum_congr rfl fun i _ ↦ hinc_eq i
            _ = 2 * m := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]
        have hbound := degOne_le_two_deg_bound_of_eq_two F hSF' hSup hinc_eq
        have hge3 := three_mul_card_degGeVerts_three_le_sum B
        dsimp only [B] at hdeg_sum hge3
        omega

private noncomputable def twoStarMatchingPiece (t : ℕ) (j : Fin ((t + 1) / 2)) :
    SimpleGraph (Fin (2 * t)) :=
  SimpleGraph.starForestOfMap
    ({⟨2 * j.val, by omega⟩,
      if h : 2 * j.val + 1 < t then ⟨2 * j.val + 1, by omega⟩
      else ⟨2 * j.val, by omega⟩} : Finset (Fin (2 * t)))
    (fun x ↦ if t ≤ x.val then ⟨x.val - t, by omega⟩ else x)

private lemma completeKStarForestNumber_two_even_le (t : ℕ) :
    SimpleGraph.completeKStarForestNumber 2 (2 * t) ≤ t + (t + 1) / 2 := by
  let F : Fin (t + (t + 1) / 2) → SimpleGraph (Fin (2 * t)) := fun idx ↦
    if h : idx.val < t then brokenDoubleStar t (⟨idx.val, h⟩ : Fin t).castSucc
    else twoStarMatchingPiece t ⟨idx.val - t, by omega⟩
  rw [SimpleGraph.completeKStarForestNumber_def]
  refine SimpleGraph.kStarForestNumber_le_of_cover (by decide : 1 ≤ 2) F (fun idx ↦ ?_)
    (fun _ ↦ le_top) ?_
  · dsimp only [F]
    split_ifs with h
    · exact brokenDoubleStar_isKStarForest_two t ⟨idx.val, h⟩
    · exact SimpleGraph.isKStarForest_starForestOfMap_of_le _ _ Finset.card_le_two
  · ext u v
    rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    refine ⟨fun ⟨idx, hidx⟩ ↦ (F idx).ne_of_adj hidx, fun huv ↦ ?_⟩
    have hcov : (⨆ i : Fin (t + 1), brokenDoubleStar t i).Adj u v := by
      have htop := brokenDoubleStar_iSup_eq_top t
      rw [htop]
      exact huv
    rw [SimpleGraph.iSup_adj] at hcov
    obtain ⟨i, hi⟩ := hcov
    by_cases hit : i.val < t
    · let i' : Fin t := ⟨i.val, hit⟩
      have hieq : i = i'.castSucc := Fin.ext rfl
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      dsimp only [F]
      split_ifs
      change (brokenDoubleStar t i'.castSucc).Adj u v
      rwa [← hieq]
    · have hieq : i = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hieq] at hi
      have hlast : ∀ a b : Fin (2 * t), a.val < b.val →
          (brokenDoubleStar t (Fin.last t)).Adj a b →
          ∃ j : Fin ((t + 1) / 2), (twoStarMatchingPiece t j).Adj a b := by
        intro a b hab hadj
        have hba : b.val = a.val + t := (brokenDoubleStar_last_adj_of_lt hab).mp hadj
        let j : Fin ((t + 1) / 2) := ⟨a.val / 2, by omega⟩
        refine ⟨j, ?_⟩
        rw [twoStarMatchingPiece, SimpleGraph.starForestOfMap_adj]
        refine ⟨Fin.ne_of_lt hab, Or.inl ⟨?_, ?_, ?_⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hev : a.val % 2 = 0
          · left; exact Fin.ext (by dsimp only [j]; omega)
          · right
            split_ifs with h1
            · exact Fin.ext (by dsimp only [j]; omega)
            · exact absurd (by dsimp only [j]; omega : 2 * j.val + 1 < t) h1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          rintro (h1 | h2)
          · dsimp only [j] at h1; omega
          · split_ifs at h2 with hlt
            · dsimp only [j] at h2; omega
            · dsimp only [j] at h2; omega
        · split_ifs with htb
          · exact Fin.ext (by dsimp only; omega)
          · omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
      · obtain ⟨j, hj⟩ := hlast u v h hi
        refine ⟨⟨t + j.val, by omega⟩, ?_⟩
        dsimp only [F]
        split_ifs with hlt
        · omega
        · have hj' : (⟨(⟨t + j.val, by omega⟩ : Fin (t + (t + 1) / 2)).val - t, by omega⟩ :
              Fin ((t + 1) / 2)) = j := Fin.ext (by dsimp only; omega)
          rwa [hj']
      · obtain ⟨j, hj⟩ := hlast v u h hi.symm
        refine ⟨⟨t + j.val, by omega⟩, ?_⟩
        dsimp only [F]
        split_ifs with hlt
        · omega
        · have hj' : (⟨(⟨t + j.val, by omega⟩ : Fin (t + (t + 1) / 2)).val - t, by omega⟩ :
              Fin ((t + 1) / 2)) = j := Fin.ext (by dsimp only; omega)
          rw [hj']
          exact hj.symm

private def liftGraphSucc {n : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph (Fin (n + 1)) where
  Adj u v := ∃ u' v' : Fin n, u = u'.castSucc ∧ v = v'.castSucc ∧ H.Adj u' v'
  symm := ⟨fun _ _ ⟨u', v', hu, hv, hadj⟩ ↦ ⟨v', u', hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hu, hv, hadj⟩ ↦
    hadj.ne (Fin.castSucc_injective n (hu.symm.trans hv))⟩

private lemma isKStarForest_liftGraphSucc {k n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H.IsKStarForest k) : (liftGraphSucc H).IsKStarForest k := by
  classical
  rw [SimpleGraph.isKStarForest_iff_exists_finset_centers] at hH ⊢
  obtain ⟨R, hRc, hR⟩ := hH
  refine ⟨R.image Fin.castSucc, Finset.card_image_le.trans hRc, fun u v huv ↦ ?_⟩
  obtain ⟨u', v', rfl, rfl, hadj⟩ := huv
  rcases hR u' v' hadj with ⟨huR, hu_uniq⟩ | ⟨hvR, hv_uniq⟩
  · left
    refine ⟨Finset.mem_image.mpr ⟨u', huR, rfl⟩, fun w hvw ↦ ?_⟩
    obtain ⟨v'', w', hv'', rfl, hadj'⟩ := hvw
    have hv_eq : v'' = v' := Fin.castSucc_injective n hv''.symm
    rw [hu_uniq w' (hv_eq ▸ hadj')]
  · right
    refine ⟨Finset.mem_image.mpr ⟨v', hvR, rfl⟩, fun w huw ↦ ?_⟩
    obtain ⟨u'', w', hu'', rfl, hadj'⟩ := huw
    have hu_eq : u'' = u' := Fin.castSucc_injective n hu''.symm
    rw [hv_uniq w' (hu_eq ▸ hadj')]

/-- Upper bound `F_2(n) ≤ (3 * n + 3) / 4` for all `n ≥ 1`. -/
theorem completeKStarForestNumber_two_le {n : ℕ} (hn : 1 ≤ n) :
    SimpleGraph.completeKStarForestNumber 2 n ≤ (3 * n + 3) / 4 := by
  let q := n / 4
  have hmod : n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hle := completeKStarForestNumber_two_even_le (2 * q)
    have heq : 2 * (2 * q) = n := by omega
    rw [heq] at hle
    omega
  · by_cases hq : q = 0
    · have hn1 : n = 1 := by omega
      subst hn1
      have h0 : SimpleGraph.completeKStarForestNumber 2 1 ≤ 0 := by
        rw [SimpleGraph.completeKStarForestNumber_def]
        refine SimpleGraph.kStarForestNumber_le_of_cover (by decide : 1 ≤ 2)
          (Fin.elim0 : Fin 0 → SimpleGraph (Fin 1)) (fun i ↦ Fin.elim0 i)
          (fun i ↦ Fin.elim0 i) ?_
        ext u v
        simp [Fin.eq_zero u, Fin.eq_zero v]
      omega
    · have hq1 : 1 ≤ q := by omega
      have h4q : SimpleGraph.completeKStarForestNumber 2 (4 * q) ≤ 3 * q := by
        have hle := completeKStarForestNumber_two_even_le (2 * q)
        have heq : 2 * (2 * q) = 4 * q := by ring
        rw [heq] at hle
        omega
      rw [SimpleGraph.completeKStarForestNumber_def,
        SimpleGraph.kStarForestNumber_le_iff (by decide : 1 ≤ 2)] at h4q
      obtain ⟨F, hSF, _, hSup, _⟩ := h4q
      let F' : Fin (3 * q + 1) → SimpleGraph (Fin (4 * q + 1)) := fun i ↦
        if h : i.val < 3 * q then liftGraphSucc (F ⟨i.val, h⟩)
        else SimpleGraph.starGraph (Fin.last (4 * q))
      have hSF' : ∀ i, (F' i).IsKStarForest 2 := fun i ↦ by
        dsimp only [F']
        split_ifs with h
        · exact isKStarForest_liftGraphSucc (hSF ⟨i.val, h⟩)
        · exact (SimpleGraph.IsKStarForest.of_isStar le_rfl
            (SimpleGraph.isStar_iff_exists_center_adj_iff.mpr
              ⟨Fin.last (4 * q), fun _ _ ↦ SimpleGraph.starGraph_adj⟩)).mono (by decide)
      have hcov' : ⨆ i, F' i = ⊤ := by
        ext u v
        rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
        refine ⟨fun ⟨i, hi⟩ ↦ (F' i).ne_of_adj hi, fun huv ↦ ?_⟩
        by_cases hu : u = Fin.last (4 * q)
        · refine ⟨Fin.last (3 * q), ?_⟩
          dsimp only [F']
          split_ifs with h
          · simp only [Fin.val_last, lt_self_iff_false] at h
          · rw [SimpleGraph.starGraph_adj]
            exact ⟨huv, Or.inl hu⟩
        · by_cases hv : v = Fin.last (4 * q)
          · refine ⟨Fin.last (3 * q), ?_⟩
            dsimp only [F']
            split_ifs with h
            · simp only [Fin.val_last, lt_self_iff_false] at h
            · rw [SimpleGraph.starGraph_adj]
              exact ⟨huv, Or.inr hv⟩
          · let u' : Fin (4 * q) := ⟨u.val, by
              have hne : u.val ≠ 4 * q := fun h ↦ hu (Fin.ext h)
              omega⟩
            let v' : Fin (4 * q) := ⟨v.val, by
              have hne : v.val ≠ 4 * q := fun h ↦ hv (Fin.ext h)
              omega⟩
            have huv' : (⊤ : SimpleGraph (Fin (4 * q))).Adj u' v' := fun heq ↦
              huv (Fin.ext (by simpa [u', v'] using congrArg Fin.val heq))
            rw [← hSup, SimpleGraph.iSup_adj] at huv'
            obtain ⟨i, hi⟩ := huv'
            refine ⟨i.castSucc, ?_⟩
            dsimp only [F']
            split_ifs with h
            · exact ⟨u', v', Fin.ext rfl, Fin.ext rfl, hi⟩
            · exact absurd i.isLt h
      have hres : SimpleGraph.completeKStarForestNumber 2 (4 * q + 1) ≤ 3 * q + 1 := by
        rw [SimpleGraph.completeKStarForestNumber_def]
        exact SimpleGraph.kStarForestNumber_le_of_cover (by decide : 1 ≤ 2) F' hSF'
          (fun _ ↦ le_top) hcov'
      rw [h1]
      omega
  · have hle := completeKStarForestNumber_two_even_le (2 * q + 1)
    have heq : 2 * (2 * q + 1) = n := by omega
    rw [heq] at hle
    omega
  · have hmono :=
      SimpleGraph.completeKStarForestNumber_mono_n (k := 2) (by decide : 1 ≤ 2)
        (by omega : n ≤ 4 * (q + 1))
    have h4q : SimpleGraph.completeKStarForestNumber 2 (4 * (q + 1)) ≤ 3 * (q + 1) := by
      have hle := completeKStarForestNumber_two_even_le (2 * (q + 1))
      have heq : 2 * (2 * (q + 1)) = 4 * (q + 1) := by ring
      rw [heq] at hle
      omega
    omega

/-- **Exact $2$-star-forest number**: `F_2(n) = ⌈3n / 4⌉` for every `n ≥ 4`. -/
theorem thm_2_forest {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.completeKStarForestNumber 2 n = Nat.ceil ((3 * (n : ℝ)) / 4) := by
  rw [nat_ceil_three_mul_div_four_eq]
  have hge := completeKStarForestNumber_two_ge hn
  have hle := completeKStarForestNumber_two_le (by omega : 1 ≤ n)
  omega

/-- Witness showing `F_2(3) = 2 < 3 = ⌈3 * 3 / 4⌉`, establishing sharpness of `n ≥ 4` in
`thm_2_forest`. -/
theorem completeKStarForestNumber_two_three_eq_two :
    SimpleGraph.completeKStarForestNumber 2 3 = 2 := by
  refine le_antisymm ?_ (two_le_completeKStarForestNumber_three (by decide))
  let F : Fin 2 → SimpleGraph (Fin 3) := fun
    | 0 => SimpleGraph.starForestOfMap {0} (fun _ ↦ 0)
    | 1 => SimpleGraph.starForestOfMap {1} (fun _ ↦ 1)
  have hSF : ∀ i, (F i).IsKStarForest 2 := fun i ↦ by
    fin_cases i <;>
      exact SimpleGraph.isKStarForest_starForestOfMap_of_le _ _ (by decide)
  have hcov : ⨆ i, F i = ⊤ := by
    ext u v
    rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact (F i).ne_of_adj hi
    · intro huv
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact ⟨0, by simp [F]⟩
      · exact ⟨0, by simp [F]⟩
      · exact ⟨0, by simp [F]⟩
      · exact absurd rfl huv
      · exact ⟨1, by simp [F]⟩
      · exact ⟨0, by simp [F]⟩
      · exact ⟨1, by simp [F]⟩
      · exact absurd rfl huv
  rw [SimpleGraph.completeKStarForestNumber_def]
  exact SimpleGraph.kStarForestNumber_le_of_cover (by decide : 1 ≤ 2) F hSF
    (fun _ ↦ le_top) hcov

/-! ### 5. Subsection `subsec:3-star-lowerbound` and Extremal Edge Bound -/

/-- Bipartite double-counting inequality for `3`-star-forest covers with `m + 1 < |V|` and
hyperedge sizes in `{2, 3}`: `5 * |V| + 2 * r ≤ 9 * m`, where `r` is the number of size-`2`
hyperedges in the root hypergraph. -/
theorem threeStar_five_mul_add_two_r_le {V : Type*} [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest)
    (hSup : ⨆ i, F i = ⊤) (hm : m + 1 < Fintype.card V)
    (hinc : ∀ i : Fin m,
      2 ≤ #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ∧
        #((SimpleGraph.starForestRootHypergraph F hSF).inc i) ≤ 3) :
    5 * Fintype.card V +
        2 * #(Finset.univ.filter fun i : Fin m ↦
          #((SimpleGraph.starForestRootHypergraph F hSF).inc i) = 2) ≤
      9 * m := by
  let B := SimpleGraph.starForestRootHypergraph F hSF
  have hmin : ∀ v : V, 1 ≤ B.degree v := prop_no_isolated_vertex F hSF hSup hm
  have hV := card_verts_eq_degOne_add_degTwo_add_degGeThree_starForest F hSF hmin
  have hdeg := sum_degree_starForest_eq_degOne_add_two_degTwo_add_sum_degGeThree F hSF hmin
  obtain ⟨hbi, hr_le, hsum_eq⟩ := bipartite_double_counting_starForest F hSF hSup hinc
  have hge3 := three_mul_card_degGeVerts_three_le_sum B
  dsimp only [B] at hdeg hge3
  omega

/-- Lower bound `5 * n ≤ 9 * F_3(n)` for all `n ≥ 3`. -/
theorem completeKStarForestNumber_three_ge {n : ℕ} (hn : 3 ≤ n) :
    5 * n ≤ 9 * SimpleGraph.completeKStarForestNumber 3 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3
      have h2 := two_le_completeKStarForestNumber_three (k := 3) (by decide)
      omega
    · have hn4 : 4 ≤ n := by omega
      let m := SimpleGraph.completeKStarForestNumber 3 n
      by_contra hlt
      have hm_lt : 9 * m < 5 * n := by
        dsimp only [m]
        omega
      have hm_n : m + 1 < n := by omega
      obtain ⟨F, hSF, _, hSup, _⟩ :
          ∃ F : Fin m → SimpleGraph (Fin n),
            (∀ i, (F i).IsKStarForest 3) ∧ (∀ i, F i ≤ ⊤) ∧ (⨆ i, F i = ⊤) ∧
              Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
        rw [← SimpleGraph.kStarForestNumber_le_iff (by decide : 1 ≤ 3),
          ← SimpleGraph.completeKStarForestNumber_def]
      let hSF' : ∀ i, (F i).IsStarForest := fun i ↦ (hSF i).isStarForest
      let B := SimpleGraph.starForestRootHypergraph F hSF'
      by_cases hsmall : ∃ i₀ : Fin m, #(B.inc i₀) ≤ 1
      · obtain ⟨i₀, hi₀⟩ := hsmall
        have hm_pos : 1 ≤ m := Fin.pos i₀
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hpred :=
          completeKStarForestNumber_pred_le_sub_one_of_card_inc_le_one
            (by decide : 1 ≤ 3) F hSF hSup hi₀
        have hih := ih n' (by omega) (by omega)
        omega
      · push Not at hsmall
        have hinc : ∀ i : Fin m, 2 ≤ #(B.inc i) ∧ #(B.inc i) ≤ 3 := fun i ↦
          ⟨hsmall i, SimpleGraph.starForestRootHypergraph_card_inc_le F hSF i⟩
        have hmain := threeStar_five_mul_add_two_r_le F hSF' hSup (by simpa using hm_n) hinc
        rw [Fintype.card_fin] at hmain
        omega

/-- Ceiling form of the `3`-star-forest lower bound (`Nat.ceil (5n / 9) ≤ F_3(n)` for `n ≥ 3`). -/
theorem completeKStarForestNumber_three_ge_ceil {n : ℕ} (hn : 3 ≤ n) :
    Nat.ceil ((5 * (n : ℝ)) / 9) ≤ SimpleGraph.completeKStarForestNumber 3 n := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity),
    mul_comm ((SimpleGraph.completeKStarForestNumber 3 n : ℕ) : ℝ) 9]
  exact_mod_cast completeKStarForestNumber_three_ge hn

/-- Extremal edge bound at equality `9 * m = 5 * n` (`n ≥ 4`): every `3`-star-forest cover of
`K_n` using `m` forests satisfies `n * (n - 1) ≤ 2 * m * (n - 3)` (ruling out `n = 9, 18`). -/
theorem threeStar_extremal_edge_bound {n m : ℕ} (hn : 4 ≤ n) (hm : 9 * m = 5 * n)
    (F : Fin m → SimpleGraph (Fin n)) (hSF : ∀ i, (F i).IsKStarForest 3)
    (hSup : ⨆ i, F i = ⊤) :
    n * (n - 1) ≤ 2 * m * (n - 3) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hm_n : m + 1 < n' + 1 := by omega
  let hSF' : ∀ i, (F i).IsStarForest := fun i ↦ (hSF i).isStarForest
  let B := SimpleGraph.starForestRootHypergraph F hSF'
  have hge2 : ∀ i : Fin m, 2 ≤ #(B.inc i) := by
    intro i₀
    by_contra hlt
    have hi₀ : #(B.inc i₀) ≤ 1 := by omega
    have hm_pos : 1 ≤ m := Fin.pos i₀
    have hpred :=
      completeKStarForestNumber_pred_le_sub_one_of_card_inc_le_one
        (by decide : 1 ≤ 3) F hSF hSup hi₀
    have hlow := completeKStarForestNumber_three_ge (by omega : 3 ≤ n')
    omega
  have hinc : ∀ i : Fin m, 2 ≤ #(B.inc i) ∧ #(B.inc i) ≤ 3 := fun i ↦
    ⟨hge2 i, SimpleGraph.starForestRootHypergraph_card_inc_le F hSF i⟩
  have hmain := threeStar_five_mul_add_two_r_le F hSF' hSup (by simpa using hm_n) hinc
  rw [Fintype.card_fin] at hmain
  have hr0 :
      #(Finset.univ.filter fun i : Fin m ↦ #(B.inc i) = 2) = 0 := by
    dsimp only [B]
    omega
  have heq3 : ∀ i : Fin m, #(B.inc i) = 3 := fun i ↦ by
    have hne2 : #(B.inc i) ≠ 2 := by
      intro h2
      have hmem : i ∈ Finset.univ.filter fun j : Fin m ↦ #(B.inc j) = 2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩
      rw [Finset.card_eq_zero.mp hr0] at hmem
      exact Finset.notMem_empty i hmem
    obtain ⟨h2, h3⟩ := hinc i
    omega
  have hedge_le : ∀ i : Fin m, (F i).edgeSet.ncard ≤ (n' + 1) - 3 := fun i ↦ by
    have hle := (hSF' i).ncard_edgeSet_le_card_sub_ncard_nontrivialComponents
    rw [Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.starForestRootHypergraph_card_inc F hSF' i, heq3 i] at hle
    exact hle
  have hsum : (⊤ : SimpleGraph (Fin (n' + 1))).edgeSet.ncard ≤ m * ((n' + 1) - 3) := by
    calc
      (⊤ : SimpleGraph (Fin (n' + 1))).edgeSet.ncard
        ≤ ∑ i : Fin m, (F i).edgeSet.ncard := ncard_edgeSet_top_le_sum_ncard F hSup
      _ ≤ ∑ _i : Fin m, ((n' + 1) - 3) := Finset.sum_le_sum fun i _ ↦ hedge_le i
      _ = m * ((n' + 1) - 3) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have h2 := two_mul_ncard_edgeSet_top_fin (n' + 1)
  calc
    (n' + 1) * ((n' + 1) - 1) = 2 * (⊤ : SimpleGraph (Fin (n' + 1))).edgeSet.ncard := h2.symm
    _ ≤ 2 * (m * ((n' + 1) - 3)) := Nat.mul_le_mul_left 2 hsum
    _ = 2 * m * ((n' + 1) - 3) := (Nat.mul_assoc 2 m _).symm

end Papers.arxiv_2509_18567
