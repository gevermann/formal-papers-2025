module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MultiStar
public import Papers.arxiv_2505_08020.LinearDiameter

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear Recolouring Diameter Bound via Voronoi Decomposition

Formalizes Stages 2 and 3 and Lemma `lem:degreeplus_linearbound` of `arXiv:2505.08020`
(lines 499-528):
- `unfreeze_max_ten_separated` (Stage 2): simultaneously unfreezing a maximal `10`-separated
  vertex set `X` containing a `+2`-list vertex `x₀` in at most `7 * |V|` steps.
- Stage 3 (Voronoi decomposition & quotient tree peeling): partitioning `V` into shortest-path
  Voronoi cells around `X`, peeling non-root cells in BFS-decreasing order along a connected
  quotient ordering while preserving unfrozenness of remaining centers via
  `fixVertex_keep_unfrozen`, and finishing the root cell via `fixLeaf`.
- `exists_seq_linear_of_three_le_minDegree`, `diam_le_add_half_avgDeg_of_three_le_minDegree`,
  `diam_le_linear_of_three_le_minDegree` (Lemma `lem:degreeplus_linearbound` and remark).

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{lem:degreeplus_linearbound}`, Stages 2-3 (lines 513-524):
  `unfreeze_max_ten_separated`, `exists_seq_linear_of_three_le_minDegree`.
- Lemma `\label{lem:degreeplus_linearbound}` statement & remark (lines 501-506, 524):
  `diam_le_add_half_avgDeg_of_three_le_minDegree`, `diam_le_linear_of_three_le_minDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section Helpers

variable {V α : Type*}

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ := List.length_pos_of_ne_nil h₁
  have hp₂ := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

private lemma isVertexUnfrozen_of_agree_nbr {G : SimpleGraph V} {L : V → Finset α}
    {a b : G.Coloring α} {v : V} (hv : IsVertexUnfrozen G L a v)
    (heq : ∀ u : V, (u = v ∨ G.Adj v u) → b u = a u) :
    IsVertexUnfrozen G L b v := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hv
  exact ⟨col, hcolL, by rw [heq v (Or.inl rfl)]; exact hcolne,
    fun u hvu ↦ by rw [heq u (Or.inr hvu)]; exact hcolnbr u hvu⟩

private lemma dist_le_one_of_eq_or_adj {G : SimpleGraph V} {v z : V}
    (hz : z = v ∨ G.Adj v z) : G.dist v z ≤ 1 := by
  rcases hz with rfl | hadj
  · simp
  · rw [dist_eq_one_iff_adj.mpr hadj]

private lemma walk_dist_split {G : SimpleGraph V} {v w z : V}
    (P : G.Walk v w) (hP : P.length = G.dist v w) (hz : z ∈ P.support) :
    G.dist v z + G.dist z w = G.dist v w := by
  classical
  have h1 : G.dist v z ≤ (P.takeUntil z hz).length := SimpleGraph.dist_le _
  have h2 : G.dist z w ≤ (P.dropUntil z hz).length := SimpleGraph.dist_le _
  have h3 : (P.takeUntil z hz).length + (P.dropUntil z hz).length = P.length := by
    rw [← Walk.length_append, P.take_spec hz]
  have h4 := (P.takeUntil z hz).reachable.dist_triangle_left w
  omega

private lemma split_walk_four' {G : SimpleGraph V} {v w : V}
    (P : G.Walk v w) (hP : P.length = G.dist v w) (h4 : 4 ≤ P.length) :
    ∃ (v₄ : V) (P₄ : G.Walk v v₄) (P_tail : G.Walk v₄ w),
      P₄.length = G.dist v v₄ ∧ P₄.length = 4 ∧
      P_tail.length = G.dist v₄ w ∧ P_tail.length + 4 = P.length ∧
      (∀ z ∈ P₄.support, G.dist v z ≤ 4) ∧
      (∀ z ∈ P_tail.support, 4 ≤ G.dist v z ∧ G.dist v z + G.dist z w = G.dist v w) := by
  classical
  cases P with
  | nil => simp at h4
  | cons h01 p1 => cases p1 with
    | nil => simp [Walk.length_cons] at h4
    | cons h12 p2 => cases p2 with
      | nil => simp [Walk.length_cons] at h4
      | cons h23 p3 => cases p3 with
        | nil => simp [Walk.length_cons] at h4
        | cons h34 P_tail =>
          rename_i v₁ v₂ v₃ v₄
          let P₄ : G.Walk v v₄ :=
            Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 .nil)))
          have hcat : P₄.append P_tail =
              Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 P_tail))) := rfl
          have hlen4 : P₄.length = 4 := rfl
          have hlen_sum : P_tail.length + 4 =
              (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 P_tail)))).length := by
            simp [Walk.length_cons]
          refine ⟨v₄, P₄, P_tail,
            SimpleGraph.length_eq_dist_of_subwalk hP ⟨.nil, P_tail, rfl⟩,
            hlen4, SimpleGraph.length_eq_dist_of_subwalk hP ⟨P₄, .nil, by simp [P₄]⟩,
            hlen_sum, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
          · have hzP := (hcat ▸ Walk.mem_support_append_iff _ _).mpr (Or.inl hz)
            have hsp := walk_dist_split _ hP hzP
            have hle := SimpleGraph.dist_le (P₄.takeUntil z hz)
            have hlen := Walk.length_takeUntil_le_length P₄ hz
            omega
          · have hzP := (hcat ▸ Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
            have hsp := walk_dist_split _ hP hzP
            have hzw : G.dist z w ≤ (P_tail.dropUntil z hz).length := SimpleGraph.dist_le _
            have hdrop := Walk.length_dropUntil_le_length P_tail hz
            exact ⟨by omega, hsp⟩

private noncomputable def edgesOn [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S

private lemma edgesOn_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgesOn G Finset.univ = G.edgeFinset := by
  classical
  ext e
  simp [edgesOn]

private lemma card_edgesOn_eq_erase_add_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {w : V} (hw : w ∈ S)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (edgesOn G S).card =
      (edgesOn G (S.erase w)).card + (G.induce (S : Set V)).degree ⟨w, hw⟩ := by
  classical
  let inc : Finset (Sym2 V) := ((G.neighborFinset w).filter (· ∈ S)).image fun u ↦ s(w, u)
  have hdisj : Disjoint (edgesOn G (S.erase w)) inc := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he2
    simp only [edgesOn, Finset.mem_filter] at he1
    exact (Finset.mem_erase.mp (he1.2 w (Sym2.mem_mk_left w u))).1 rfl
  have hunion : edgesOn G (S.erase w) ∪ inc = edgesOn G S := by
    ext e
    rcases e with ⟨u, v⟩
    simp only [edgesOn, inc, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      mem_edgeFinset, mem_neighborFinset, Sym2.mem_iff]
    constructor
    · rintro (⟨huv, hsub⟩ | ⟨z, ⟨hwz, hzS⟩, heq⟩)
      · exact ⟨huv, fun x hx ↦ Finset.erase_subset w S (hsub x hx)⟩
      · rcases Sym2.eq_iff.mp heq with ⟨hwu, hzv⟩ | ⟨hwv, hzu⟩
        · exact ⟨hwu ▸ hzv ▸ hwz,
            fun x hx ↦ hx.elim (fun h ↦ h ▸ hwu ▸ hw) (fun h ↦ h ▸ hzv ▸ hzS)⟩
        · exact ⟨(hwv ▸ hzu ▸ hwz).symm,
            fun x hx ↦ hx.elim (fun h ↦ h ▸ hzu ▸ hzS) (fun h ↦ h ▸ hwv ▸ hw)⟩
    · rintro ⟨huv, hsub⟩
      by_cases hwu : w = u
      · subst hwu; exact Or.inr ⟨v, ⟨huv, hsub v (Or.inr rfl)⟩, rfl⟩
      · by_cases hwv : w = v
        · subst hwv; exact Or.inr ⟨u, ⟨huv.symm, hsub u (Or.inl rfl)⟩, Sym2.eq_swap⟩
        · refine Or.inl ⟨huv, fun x hx ↦ Finset.mem_erase.mpr ⟨?_, hsub x hx⟩⟩
          rcases hx with rfl | rfl <;> exact Ne.symm ‹_›
  have hinc_card : inc.card = (G.induce (S : Set V)).degree ⟨w, hw⟩ := by
    rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree]
    have himg : inc.card = ((G.neighborFinset w).filter (· ∈ S)).card := by
      refine Finset.card_image_of_injOn fun x hx y hy heq ↦ ?_
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (Finset.mem_filter.mp hx).1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hxy⟩ | ⟨_, hxw_eq⟩
      · exact hxy
      · exact absurd hxw_eq.symm hwx.ne
    rw [himg]
    let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map emb]
    congr 1
    ext z
    simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_filter, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hwz, hzS⟩ ↦ ⟨⟨z, hzS⟩, hwz, rfl⟩, fun ⟨⟨a, haS⟩, hwa, h⟩ ↦ h ▸ ⟨hwa, haS⟩⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hinc_card]

private lemma degree_induce_eq_of_neighbors_subset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S)
    (hnbr : ∀ z : V, G.Adj v z → z ∈ S)
    [Fintype (S : Set V)] [DecidableRel (G.induce (S : Set V)).Adj] :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ = G.degree v := by
  classical
  rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map emb]
  congr 1
  ext z
  simp only [Finset.mem_map, mem_neighborFinset, emb, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨a, _⟩, hva, ha⟩ ↦ ha ▸ hva, fun hvz ↦ ⟨⟨z, hnbr z hvz⟩, hvz, rfl⟩⟩

private lemma exists_erase_connected [DecidableEq V] (G : SimpleGraph V)
    {T : Finset V} (hT : (G.induce (T : Set V)).Connected) {r : V} (hr : r ∈ T)
    (hcard : 2 ≤ T.card) :
    ∃ x ∈ T, x ≠ r ∧ (G.induce ((T.erase x) : Set V)).Connected := by
  classical
  let H := G.induce (T : Set V)
  have hnt : Nontrivial (T : Set V) := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
  obtain ⟨Tsp, hle, htree⟩ := hT.exists_isTree_le
  obtain ⟨u, v, huv, hdu, hdv⟩ := htree.exists_ne_and_degree_eq_one
  have hleaf : ∃ l : T, l.1 ≠ r ∧ Tsp.degree l = 1 := by
    by_cases hur : u.1 = r
    · exact ⟨v, fun hvr ↦ huv (Subtype.ext (hur.trans hvr.symm)), hdv⟩
    · exact ⟨u, hur, hdu⟩
  obtain ⟨l, hlr, hdl⟩ := hleaf
  have hTsp_conn := htree.connected.induce_compl_singleton_of_degree_eq_one hdl
  have hle' : Tsp.induce ({l}ᶜ : Set T) ≤ H.induce ({l}ᶜ : Set T) :=
    fun x y hxy ↦ hle hxy
  have hH'_pre : (H.induce ({l}ᶜ : Set T)).Preconnected := hTsp_conn.preconnected.mono hle'
  have hr_ne : r ∈ T.erase l.1 := Finset.mem_erase.mpr ⟨hlr.symm, hr⟩
  have : Nonempty ((T.erase l.1 : Finset V)) := ⟨⟨r, hr_ne⟩⟩
  let e : G.induce ((T.erase l.1) : Set V) ≃g H.induce ({l}ᶜ : Set T) :=
    { toFun := fun x ↦ ⟨⟨x.1, Finset.erase_subset _ _ x.2⟩,
        fun h ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
      invFun := fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨l.1, l.2, hlr, ⟨(e.preconnected_iff).mpr hH'_pre⟩⟩

private def transferInduceWalk {G : SimpleGraph V} {A B : Set V} :
    ∀ {a b : A} (P : (G.induce A).Walk a b) (hB : ∀ z ∈ P.support, z.1 ∈ B),
      (G.induce B).Walk ⟨a.1, hB a P.start_mem_support⟩ ⟨b.1, hB b P.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := u) hadj p, hB =>
    let q := transferInduceWalk p fun z hz ↦ hB z (List.mem_cons_of_mem _ hz)
    .cons (induce_adj.mpr (show G.Adj _ u.1 from (induce_adj (s := A)).mp hadj)) q

private lemma transferInduceWalk_length {G : SimpleGraph V} {A B : Set V}
    {a b : A} (P : (G.induce A).Walk a b) (hB : ∀ z ∈ P.support, z.1 ∈ B) :
    (transferInduceWalk P hB).length = P.length := by
  induction P with
  | nil => rfl
  | cons _ _ ih => simp [transferInduceWalk, ih]

private lemma walk_induce_transfer {G : SimpleGraph V} {A B : Set V}
    {u v : V} (huA : u ∈ A) (hvA : v ∈ A) (P : (G.induce A).Walk ⟨u, huA⟩ ⟨v, hvA⟩)
    (hB : ∀ z ∈ P.support, z.1 ∈ B) :
    ∃ (huB : u ∈ B) (hvB : v ∈ B) (P' : (G.induce B).Walk ⟨u, huB⟩ ⟨v, hvB⟩),
      P'.length = P.length :=
  ⟨hB ⟨u, huA⟩ P.start_mem_support, hB ⟨v, hvA⟩ P.end_mem_support,
    transferInduceWalk P hB, transferInduceWalk_length P hB⟩

private lemma walk_drop_avoid_max {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {S : Finset V} {r w : V} (hr : r ∈ S) (hw : w ∈ S)
    (hwmax : ∀ u (hu : u ∈ S),
      (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨u, hu⟩ ≤
      (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨w, hw⟩)
    {u : V} (hu : u ∈ S.erase w) (hreach : (G.induce (S : Set V)).Reachable ⟨r, hr⟩
      ⟨u, Finset.erase_subset w S hu⟩) :
    ∃ (hr' : r ∈ S.erase w),
      (G.induce ((S.erase w) : Set V)).Reachable ⟨r, hr'⟩ ⟨u, hu⟩ ∧
      (G.induce ((S.erase w) : Set V)).dist ⟨r, hr'⟩ ⟨u, hu⟩ ≤
        (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨u, Finset.erase_subset w S hu⟩ := by
  have huS := Finset.erase_subset w S hu
  have huw : u ≠ w := (Finset.mem_erase.mp hu).1
  obtain ⟨P, hP⟩ := hreach.exists_walk_length_eq_dist
  have hw_not_P : (⟨w, hw⟩ : S) ∉ P.support := by
    intro hmem
    have hne : (⟨w, hw⟩ : S) ≠ ⟨u, huS⟩ := fun h ↦ huw (congrArg Subtype.val h).symm
    have hlt := Walk.length_takeUntil_lt_length hmem hne
    have hle := SimpleGraph.dist_le (P.takeUntil ⟨w, hw⟩ hmem)
    have hm := hwmax u huS
    omega
  obtain ⟨hr', hu', P', hlen⟩ := walk_induce_transfer hr huS P fun z hz ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hw_not_P (by
      rw [show z = ⟨w, hw⟩ from Subtype.ext h] at hz
      exact hz), z.2⟩
  exact ⟨hr', P'.reachable, (SimpleGraph.dist_le P').trans (by omega)⟩

end Helpers

section Stage2

variable {V α : Type*}

private lemma extend_ten_separated [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∀ (m : ℕ) (S : Finset V), S.Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 10 ≤ G.dist x y) →
      (Finset.univ \ S).card = m →
      ∃ X : Finset V, S ⊆ X ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y) ∧
        ∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9
  | m, S, hSne, hsep, hcard => by
    by_cases hcov : ∀ z : V, ∃ x ∈ S, G.dist x z ≤ 9
    · exact ⟨S, Subset.rfl, hsep, hcov⟩
    · push Not at hcov
      obtain ⟨z, hz⟩ := hcov
      have hzS : z ∉ S := fun h ↦ by have := hz z h; simp at this
      have hcard_pos : 0 < (Finset.univ \ S).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩⟩
      rcases m with _ | m'
      · omega
      · have hS'_card : (Finset.univ \ insert z S).card = m' := by
          have hsub : Finset.univ \ insert z S = (Finset.univ \ S).erase z := by
            ext y; simp [Finset.mem_sdiff, Finset.mem_erase]
          rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩)]
          omega
        have hsep' : ∀ x ∈ insert z S, ∀ y ∈ insert z S, x ≠ y → 10 ≤ G.dist x y := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxS <;>
            rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact absurd rfl hxy
          · rw [G.dist_comm]; exact hz y hyS
          · exact hz x hxS
          · exact hsep x hxS y hyS hxy
        obtain ⟨X, hSX, hXsep, hXcov⟩ := extend_ten_separated G m' (insert z S)
          (Finset.insert_nonempty z S) hsep' hS'_card
        exact ⟨X, (Finset.subset_insert z S).trans hSX, hXsep, hXcov⟩

private lemma exists_max_ten_separated [Finite V] (G : SimpleGraph V) (x₀ : V) :
    ∃ X : Finset V, x₀ ∈ X ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y) ∧
      ∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨X, hsub, hsep, hcov⟩ := extend_ten_separated G (Finset.univ \ {x₀}).card {x₀}
    (Finset.singleton_nonempty x₀) (fun x hx y hy hxy ↦ by
      rw [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy) rfl
  exact ⟨X, hsub (Finset.mem_singleton_self x₀), hsep, hcov⟩

private lemma four_mul_card_le_of_three_le_degree_of_sep [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : ∀ v : V, 3 ≤ G.degree v) {X : Finset V}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y) :
    4 * X.card ≤ Fintype.card V := by
  classical
  let B : V → Finset V := fun x ↦ insert x (G.neighborFinset x)
  have hdisj : (X : Set V).PairwiseDisjoint B := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have hdx : G.dist x z ≤ 1 := by
      rcases Finset.mem_insert.mp hzx with rfl | hzx'
      · simp
      · rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x z).mp hzx')]
    have hdy : G.dist z y ≤ 1 := by
      rcases Finset.mem_insert.mp hzy with rfl | hzy'
      · simp
      · rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset y z).mp hzy').symm]
    have hr1 : G.Reachable x z := by
      rcases Finset.mem_insert.mp hzx with rfl | hzx'
      · exact Reachable.refl z
      · exact ((G.mem_neighborFinset x z).mp hzx').reachable
    have hle := hr1.dist_triangle_left y
    have h10 := hsep x hx y hy hxy
    omega
  have hsum_ge : 4 * X.card ≤ ∑ x ∈ X, (B x).card := by
    calc 4 * X.card = ∑ _ ∈ X, 4 := by simp [mul_comm]
      _ ≤ ∑ x ∈ X, (B x).card := Finset.sum_le_sum fun x _ ↦ by
        have hnot : x ∉ G.neighborFinset x := G.notMem_neighborFinset_self x
        rw [Finset.card_insert_of_notMem hnot, G.card_neighborFinset_eq_degree]
        have := hmin x; omega
  have hsum_le : ∑ x ∈ X, (B x).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  omega

private lemma unfreeze_subset_step [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmin : ∀ v : V, 3 ≤ G.degree v)
    {L : V → Finset α} (hplus : IsPlusList G L 1) {X U : Finset V} (hUX : U ⊆ X)
    (hUne : U.Nonempty) (hrem : (X \ U).Nonempty)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y)
    (hcov : ∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9) {a : G.Coloring α} (ha : a.RespectsList L)
    (hU : ∀ y ∈ U, IsVertexUnfrozen G L a y) :
    ∃ (u : V) (c : G.Coloring α) (seq : List (G.Coloring α)),
      u ∈ X \ U ∧ IsListRecoloringSeqFrom L a c seq ∧
      (∀ y ∈ insert u U, IsVertexUnfrozen G L c y) ∧ seq.length - 1 ≤ 25 := by
  classical
  let pairs := U ×ˢ (X \ U)
  have hne : pairs.Nonempty := hUne.product hrem
  obtain ⟨⟨y, u⟩, hyu_mem, hyu_min⟩ :=
    Finset.exists_min_image pairs (fun p ↦ G.dist p.1 p.2) hne
  have hyU : y ∈ U := (Finset.mem_product.mp hyu_mem).1
  have huXU : u ∈ X \ U := (Finset.mem_product.mp hyu_mem).2
  have huX : u ∈ X := (Finset.mem_sdiff.mp huXU).1
  have huU : u ∉ U := (Finset.mem_sdiff.mp huXU).2
  have hyX : y ∈ X := hUX hyU
  have hyu_ne : y ≠ u := fun h ↦ huU (h ▸ hyU)
  have hd_ge10 : 10 ≤ G.dist y u := hsep y hyX u huX hyu_ne
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist y u
  have hd_le19 : G.dist y u ≤ 19 := by
    by_contra hgt
    have h20 : 20 ≤ P.length := by omega
    let m := P.getVert 10
    have hdm1 : G.dist y m ≤ 10 :=
      (SimpleGraph.dist_le (P.take 10)).trans (by rw [Walk.take_length]; omega)
    have hdm2 : G.dist m u ≤ P.length - 10 :=
      (SimpleGraph.dist_le (P.drop 10)).trans (by rw [Walk.drop_length])
    obtain ⟨x, hxX, hxm⟩ := hcov m
    by_cases hxU : x ∈ U
    · have hmin' := hyu_min (x, u) (Finset.mem_product.mpr ⟨hxU, huXU⟩)
      have htri := hconn.dist_triangle (u := x) (v := m) (w := u)
      dsimp only at hmin'
      omega
    · have hxXU : x ∈ X \ U := Finset.mem_sdiff.mpr ⟨hxX, hxU⟩
      have hmin' := hyu_min (y, x) (Finset.mem_product.mpr ⟨hyU, hxXU⟩)
      have htri := hconn.dist_triangle (u := y) (v := m) (w := x)
      rw [G.dist_comm (u := m) (v := x)] at htri
      dsimp only at hmin'
      omega
  obtain ⟨v₄, P₄, P_tail, hP₄_dist, hP₄_len, hPtail_dist, hlen_sum, hP₄_supp, hPtail_supp⟩ :=
    split_walk_four' P hP (by omega)
  obtain ⟨c₁, seq₁, hseq₁, hc₁y, hc₁v₄, hsupp₁, hlen₁⟩ :=
    unfreeze_v_and_v4 hplus ha (hU y hyU) (hmin y) P₄ hP₄_dist hP₄_len
  have hc₁L : c₁.RespectsList L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
  have hc₁_others : ∀ y' ∈ U, y' ≠ y → IsVertexUnfrozen G L c₁ y' := fun y' hy'U hy'y ↦ by
    refine isVertexUnfrozen_of_agree_nbr (hU y' hy'U) fun z hz ↦ ?_
    refine hsupp₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) z ?_ ?_
    · intro hz4
      have h1 := hP₄_supp z hz4
      have h2 := dist_le_one_of_eq_or_adj hz
      have htri := hconn.dist_triangle (u := y) (v := z) (w := y')
      rw [G.dist_comm (u := z) (v := y')] at htri
      have h10 := hsep y hyX y' (hUX hy'U) hy'y.symm
      omega
    · intro hyz
      have h1 : G.dist y z = 1 := dist_eq_one_iff_adj.mpr hyz
      have h2 := dist_le_one_of_eq_or_adj hz
      have htri := hconn.dist_triangle (u := y) (v := z) (w := y')
      rw [G.dist_comm (u := z) (v := y')] at htri
      have h10 := hsep y hyX y' (hUX hy'U) hy'y.symm
      omega
  obtain ⟨c₂, seq₂, hseq₂, hc₂u, hsupp₂, hlen₂⟩ :=
    unfreeze_along_path hplus hc₁L P_tail hPtail_dist hc₁v₄
  have hc₂y : IsVertexUnfrozen G L c₂ y := by
    refine isVertexUnfrozen_of_agree_nbr hc₁y fun z hz ↦ ?_
    refine hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl fun hzp ↦ ?_)
    have h4 := (hPtail_supp z hzp).1
    have h1 := dist_le_one_of_eq_or_adj hz
    omega
  have hc₂_others : ∀ y' ∈ U, y' ≠ y → IsVertexUnfrozen G L c₂ y' := fun y' hy'U hy'y ↦ by
    refine isVertexUnfrozen_of_agree_nbr (hc₁_others y' hy'U hy'y) fun z hz ↦ ?_
    refine hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (Or.inl fun hzp ↦ ?_)
    have hsp := hPtail_supp z hzp
    have h1 := dist_le_one_of_eq_or_adj hz
    have htri := hconn.dist_triangle (u := y') (v := z) (w := u)
    have hmin' := hyu_min (y', u) (Finset.mem_product.mpr ⟨hy'U, huXU⟩)
    dsimp only at hmin'
    omega
  refine ⟨u, c₂, seq₁ ++ seq₂.tail, huXU, hseq₁.append hseq₂, fun y' hy' ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hy' with rfl | hy'U
    · exact hc₂u
    · by_cases hy'y : y' = y
      · exact hy'y ▸ hc₂y
      · exact hc₂_others y' hy'U hy'y
  · rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
    omega

private lemma unfreeze_max_ten_separated_ind [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : ∀ v : V, 3 ≤ G.degree v) {L : V → Finset α} (hplus : IsPlusList G L 1) {X : Finset V}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y)
    (hcov : ∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9) :
    ∀ (k : ℕ) (U : Finset V), U ⊆ X → U.Nonempty → (X \ U).card = k →
      ∀ {a : G.Coloring α}, a.RespectsList L → (∀ y ∈ U, IsVertexUnfrozen G L a y) →
        ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
          IsListRecoloringSeqFrom L a c seq ∧
          (∀ x ∈ X, IsVertexUnfrozen G L c x) ∧ seq.length - 1 ≤ 25 * k
  | 0, U, hUX, _, hcard, a, ha, hU => by
    have heq : X = U := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact Finset.Subset.antisymm hcard hUX
    exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, fun x hx ↦ hU x (heq ▸ hx), by simp⟩
  | m + 1, U, hUX, hUne, hcard, a, ha, hU => by
    have hrem : (X \ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, c₁, seq₁, huXU, hseq₁, hc₁U, hlen₁⟩ :=
      unfreeze_subset_step hconn hmin hplus hUX hUne hrem hsep hcov ha hU
    have huX : u ∈ X := (Finset.mem_sdiff.mp huXU).1
    let U' := insert u U
    have hU'card : (X \ U').card = m := by
      have hsub : X \ insert u U = (X \ U).erase u := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      rw [hsub, Finset.card_erase_of_mem huXU, hcard]; omega
    have hc₁L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
    obtain ⟨c₂, seq₂, hseq₂, hc₂X, hlen₂⟩ := unfreeze_max_ten_separated_ind hconn hmin hplus
      hsep hcov m U' (Finset.insert_subset huX hUX) (Finset.insert_nonempty u U)
      hU'card hc₁L hc₁U
    refine ⟨c₂, seq₁ ++ seq₂.tail, hseq₁.append hseq₂, hc₂X, ?_⟩
    rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
    omega

/-- Stage 2 (`unfreeze_max_ten_separated`): constructs a maximal `10`-separated vertex set `X`
containing `x₀` covering `V` within distance `9`, and simultaneously unfreezes all vertices of
`X` in at most `7 * |V|` recolouring steps. -/
theorem unfreeze_max_ten_separated [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 3 ≤ G.degree v) {L : V → Finset α}
    (hplus : IsPlusList G L 1) {x₀ : V} (hx₀ : IsPlusListAt G L 2 x₀)
    {a : G.Coloring α} (ha : a.RespectsList L) :
    ∃ (X : Finset V) (c : G.Coloring α) (seq : List (G.Coloring α)),
      x₀ ∈ X ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y) ∧
      (∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9) ∧
      IsListRecoloringSeqFrom L a c seq ∧
      (∀ x ∈ X, IsVertexUnfrozen G L c x) ∧
      seq.length - 1 ≤ 7 * Fintype.card V := by
  classical
  obtain ⟨X, hx₀X, hsep, hcov⟩ := exists_max_ten_separated G x₀
  obtain ⟨c, seq, hseq, hcX, hlen⟩ := unfreeze_max_ten_separated_ind hconn hmin hplus hsep hcov
    (X \ {x₀}).card {x₀} (Finset.singleton_subset_iff.mpr hx₀X) (Finset.singleton_nonempty x₀)
    rfl ha (fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ isVertexUnfrozen_of_plusTwo a hx₀)
  have h4X := four_mul_card_le_of_three_le_degree_of_sep hmin hsep
  have hle_X : (X \ {x₀}).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
  refine ⟨X, c, seq, hx₀X, hsep, hcov, hseq, hcX, ?_⟩
  omega

end Stage2

section Stage3Voronoi

variable {V α : Type*}

private lemma nat_mul_add_eq_elim {a b c d N : ℕ} (hb : b < N) (hd : d < N)
    (h : a * N + b = c * N + d) : b = d := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · have : (a + 1) * N ≤ c * N := Nat.mul_le_mul_right N hlt
    nlinarith
  · omega
  · have : (c + 1) * N ≤ a * N := Nat.mul_le_mul_right N hgt
    nlinarith

private noncomputable def voronoiScore [Fintype V] (G : SimpleGraph V) (z x : V) : ℕ :=
  G.dist x z * (Fintype.card V + 1) + ((Fintype.equivFin V) x).val

private noncomputable def voronoiCenter [Fintype V] (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) (z : V) : V := by
  classical
  exact Classical.choose (Finset.exists_min_image X (voronoiScore G z) hX)

private lemma voronoiCenter_mem [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (hX : X.Nonempty) (z : V) : voronoiCenter G X hX z ∈ X := by
  classical
  exact (Classical.choose_spec (Finset.exists_min_image X (voronoiScore G z) hX)).1

private lemma voronoiCenter_min [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (hX : X.Nonempty) (z : V) {y : V} (hy : y ∈ X) :
    voronoiScore G z (voronoiCenter G X hX z) ≤ voronoiScore G z y := by
  classical
  exact (Classical.choose_spec (Finset.exists_min_image X (voronoiScore G z) hX)).2 y hy

private lemma voronoiCenter_dist_le [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (hX : X.Nonempty) (z : V) {y : V} (hy : y ∈ X) :
    G.dist (voronoiCenter G X hX z) z ≤ G.dist y z := by
  have h := voronoiCenter_min G hX z hy
  dsimp only [voronoiScore] at h
  have h1 := ((Fintype.equivFin V) (voronoiCenter G X hX z)).isLt
  have h2 := ((Fintype.equivFin V) y).isLt
  nlinarith

private lemma voronoiCenter_dist_le_nine [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (hX : X.Nonempty) (hcov : ∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9) (z : V) :
    G.dist (voronoiCenter G X hX z) z ≤ 9 := by
  obtain ⟨y, hyX, hyz⟩ := hcov z
  exact (voronoiCenter_dist_le G hX z hyX).trans hyz

private lemma voronoiCenter_self [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {X : Finset V} (hX : X.Nonempty) {x : V} (hx : x ∈ X) :
    voronoiCenter G X hX x = x := by
  have hle := voronoiCenter_dist_le G hX x hx
  simp only [dist_self, Nat.le_zero] at hle
  exact hconn.dist_eq_zero_iff.mp hle

private lemma voronoiCenter_eq_of_dist_le_four [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {X : Finset V} (hX : X.Nonempty)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y) {x z : V} (hx : x ∈ X)
    (hxz : G.dist x z ≤ 4) : voronoiCenter G X hX z = x := by
  by_contra hne
  have hyz := (voronoiCenter_dist_le G hX z hx).trans hxz
  have h10 := hsep (voronoiCenter G X hX z) (voronoiCenter_mem G hX z) x hx hne
  have htri := hconn.dist_triangle (u := voronoiCenter G X hX z) (v := z) (w := x)
  rw [G.dist_comm (u := z) (v := x)] at htri
  omega

private lemma dist_ge_five_of_voronoiCenter_ne [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {X : Finset V} (hX : X.Nonempty)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y) {x y w : V}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (hw : voronoiCenter G X hX w = x) :
    5 ≤ G.dist y w := by
  have hle := voronoiCenter_dist_le G hX w hy
  rw [hw] at hle
  have h10 := hsep x hx y hy hxy
  have htri := hconn.dist_triangle (u := x) (v := w) (w := y)
  rw [G.dist_comm (u := w) (v := y)] at htri
  omega

private lemma voronoiCenter_eq_of_mem_support [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {X : Finset V} (hX : X.Nonempty) {z u : V}
    (P : G.Walk (voronoiCenter G X hX z) z)
    (hP : P.length = G.dist (voronoiCenter G X hX z) z) (hu : u ∈ P.support) :
    voronoiCenter G X hX u = voronoiCenter G X hX z := by
  let x := voronoiCenter G X hX z
  let y := voronoiCenter G X hX u
  let N := Fintype.card V + 1
  have hsp : G.dist x u + G.dist u z = G.dist x z := walk_dist_split P hP hu
  have hyu := voronoiCenter_min G hX u (voronoiCenter_mem G hX z)
  have hxz := voronoiCenter_min G hX z (voronoiCenter_mem G hX u)
  have htri := hconn.dist_triangle (u := y) (v := u) (w := z)
  dsimp only [voronoiScore] at hyu hxz
  change G.dist y u * N + ((Fintype.equivFin V) y).val ≤
    G.dist x u * N + ((Fintype.equivFin V) x).val at hyu
  change G.dist x z * N + ((Fintype.equivFin V) x).val ≤
    G.dist y z * N + ((Fintype.equivFin V) y).val at hxz
  have hmul : G.dist y z * N ≤ G.dist y u * N + G.dist u z * N :=
    (Nat.mul_le_mul_right N htri).trans_eq (Nat.add_mul _ _ _)
  have hspN : G.dist x z * N = G.dist x u * N + G.dist u z * N := by
    rw [← hsp, Nat.add_mul]
  have heqN : G.dist y u * N + ((Fintype.equivFin V) y).val =
      G.dist x u * N + ((Fintype.equivFin V) x).val := by omega
  have h1 : ((Fintype.equivFin V) y).val < N :=
    Nat.lt_succ_of_lt ((Fintype.equivFin V) y).isLt
  have h2 : ((Fintype.equivFin V) x).val < N :=
    Nat.lt_succ_of_lt ((Fintype.equivFin V) x).isLt
  exact (Fintype.equivFin V).injective (Fin.ext (nat_mul_add_eq_elim h1 h2 heqN))

private noncomputable def voronoiCell [Fintype V] (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ voronoiCenter G X hX z = x

private lemma mem_voronoiCell_iff [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {hX : X.Nonempty} {x z : V} :
    z ∈ voronoiCell G X hX x ↔ voronoiCenter G X hX z = x := by
  classical
  simp [voronoiCell]

private lemma voronoiCell_reachable_and_dist [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {X : Finset V} (hX : X.Nonempty)
    (hcov : ∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9) {x : V} (hx : x ∈ X) {w : V}
    (hw : w ∈ voronoiCell G X hX x) :
    ∃ (hxC : x ∈ voronoiCell G X hX x),
      (G.induce (voronoiCell G X hX x : Set V)).Reachable ⟨x, hxC⟩ ⟨w, hw⟩ ∧
      (G.induce (voronoiCell G X hX x : Set V)).dist ⟨x, hxC⟩ ⟨w, hw⟩ ≤ 9 := by
  have hxC : x ∈ voronoiCell G X hX x :=
    mem_voronoiCell_iff.mpr (voronoiCenter_self hconn hX hx)
  have hcw : voronoiCenter G X hX w = x := mem_voronoiCell_iff.mp hw
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist x w
  have hP_in : ∀ u ∈ P.support, u ∈ voronoiCell G X hX x := fun u hu ↦ by
    rw [mem_voronoiCell_iff, ← hcw]
    let P' : G.Walk (voronoiCenter G X hX w) w := P.copy hcw.symm rfl
    have hP'_len : P'.length = G.dist (voronoiCenter G X hX w) w := by
      simp [P', hcw, hP]
    exact voronoiCenter_eq_of_mem_support hconn hX P' hP'_len (by simpa [P'] using hu)
  let PS := P.induce (voronoiCell G X hX x : Set V) hP_in
  have hPS_len : PS.length = P.length := by
    have h := congrArg Walk.length (Walk.map_induce P hP_in)
    rw [Walk.length_map] at h
    exact h
  have hd9 : G.dist x w ≤ 9 := hcw ▸ voronoiCenter_dist_le_nine G hX hcov w
  exact ⟨hxC, PS.reachable, (SimpleGraph.dist_le PS).trans (by omega)⟩

private noncomputable def voronoiQuot [Fintype V] (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ a ∈ voronoiCell G X hX x.1, ∃ b ∈ voronoiCell G X hX y.1, G.Adj a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨a, ha, b, hb, hab⟩ := h.2; ⟨b, hb, a, ha, hab.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma voronoiQuot_connected [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {X : Finset V} (hX : X.Nonempty) : (voronoiQuot G X hX).Connected := by
  have : Nonempty X := ⟨⟨hX.choose, hX.choose_spec⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨P⟩ := hconn x.1 y.1
  have hwalk : ∀ {u v : V} (q : G.Walk u v), (voronoiQuot G X hX).Reachable
      ⟨voronoiCenter G X hX u, voronoiCenter_mem G hX u⟩
      ⟨voronoiCenter G X hX v, voronoiCenter_mem G hX v⟩ := by
    intro u v q
    induction q with
    | nil => exact Reachable.refl _
    | @cons u w v huw q' ih =>
      by_cases hpi : voronoiCenter G X hX u = voronoiCenter G X hX w
      · have heq : (⟨voronoiCenter G X hX u, voronoiCenter_mem G hX u⟩ : X) =
            ⟨voronoiCenter G X hX w, voronoiCenter_mem G hX w⟩ := Subtype.ext hpi
        exact heq ▸ ih
      · have hadj : (voronoiQuot G X hX).Adj
            ⟨voronoiCenter G X hX u, voronoiCenter_mem G hX u⟩
            ⟨voronoiCenter G X hX w, voronoiCenter_mem G hX w⟩ :=
          ⟨fun h ↦ hpi (congrArg Subtype.val h), u, mem_voronoiCell_iff.mpr rfl,
            w, mem_voronoiCell_iff.mpr rfl, huw⟩
        exact hadj.reachable.trans ih
  have h1 := hwalk P
  have hx : (⟨voronoiCenter G X hX x.1, voronoiCenter_mem G hX x.1⟩ : X) = x :=
    Subtype.ext (voronoiCenter_self hconn hX x.2)
  have hy : (⟨voronoiCenter G X hX y.1, voronoiCenter_mem G hX y.1⟩ : X) = y :=
    Subtype.ext (voronoiCenter_self hconn hX y.2)
  rw [hx, hy] at h1
  exact h1

private noncomputable def baseSet [Fintype V] (G : SimpleGraph V) (X : Finset V)
    (hX : X.Nonempty) (T : Finset X) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ ∃ y ∈ T, voronoiCenter G X hX z = y.1

private lemma mem_baseSet_iff [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {hX : X.Nonempty} {T : Finset X} {z : V} :
    z ∈ baseSet G X hX T ↔ ∃ y ∈ T, voronoiCenter G X hX z = y.1 := by
  classical
  simp [baseSet]

private lemma voronoiCell_subset_baseSet [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (hX : X.Nonempty) {T : Finset X} {y : X} (hy : y ∈ T) :
    voronoiCell G X hX y.1 ⊆ baseSet G X hX T := fun _ hz ↦
  mem_baseSet_iff.mpr ⟨y, hy, mem_voronoiCell_iff.mp hz⟩

private lemma baseSet_univ [Fintype V] (G : SimpleGraph V) {X : Finset V} (hX : X.Nonempty) :
    baseSet G X hX Finset.univ = Finset.univ := by
  ext z
  simp only [mem_baseSet_iff, Finset.mem_univ, true_and, iff_true]
  exact ⟨⟨voronoiCenter G X hX z, voronoiCenter_mem G hX z⟩, rfl⟩

private lemma peel_final_cell [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {x₀ : V} (hx₀ : IsPlusListAt G L 2 x₀)
    {b : G.Coloring α} (hb : b.RespectsList L) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      (∀ u (hu : u ∈ S), ∃ hx₀S : x₀ ∈ S,
        (G.induce (S : Set V)).Reachable ⟨x₀, hx₀S⟩ ⟨u, hu⟩ ∧
        (G.induce (S : Set V)).dist ⟨x₀, hx₀S⟩ ⟨u, hu⟩ ≤ 9) →
      ∀ (c : G.Coloring α), c.RespectsList L → (∀ z ∉ S, c z = b z) →
        ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L c b seq ∧
          seq.length - 1 ≤ (edgesOn G S).card + 20 * S.card
  | 0, S, hcard, _, c, hc, hagree => by
    rw [Finset.card_eq_zero] at hcard; subst hcard
    have hcb : c = b := by ext z; exact hagree z (by simp)
    subst hcb
    exact ⟨[c], IsListRecoloringSeqFrom.refl hc, by simp⟩
  | m + 1, S, hcard, hreach, c, hc, hagree => by
    classical
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨hx₀S, _⟩ := hreach u₀ hu₀
    obtain ⟨w, _, hwmax⟩ := Finset.exists_max_image S.attach
      (fun u ↦ (G.induce (S : Set V)).dist ⟨x₀, hx₀S⟩ u)
      (Finset.attach_nonempty_iff.mpr ⟨u₀, hu₀⟩)
    obtain ⟨_, hRw, hdw⟩ := hreach w.1 w.2
    have hdw' : (G.induce (S : Set V)).dist ⟨x₀, hx₀S⟩ w ≤ 9 := hdw
    obtain ⟨PS, hPS⟩ := hRw.exists_walk_length_eq_dist
    have hPS_len : PS.length = (G.induce (S : Set V)).dist ⟨x₀, hx₀S⟩ w := hPS
    have hplus_S : IsPlusList (G.induce (S : Set V)) (listRestrict G L c (S : Set V)) 1 :=
      fun u ↦ isPlusListAt_listRestrict c (S : Set V) (hplus u.1)
    have hx₀_S : IsPlusListAt (G.induce (S : Set V)) (listRestrict G L c (S : Set V)) 2
        ⟨x₀, hx₀S⟩ := isPlusListAt_listRestrict c (S : Set V) hx₀
    have hc_S : (c.induce (S : Set V)).RespectsList (listRestrict G L c (S : Set V)) :=
      induce_respectsList_listRestrict hc (S : Set V)
    have hb_S : (b.induce (S : Set V)).RespectsList (listRestrict G L c (S : Set V)) := fun u ↦ by
      rw [mem_listRestrict_iff]
      exact ⟨hb u.1, fun z huz hzS ↦ (hagree z hzS).symm ▸ (b.valid huz).symm⟩
    obtain ⟨cS, seqS, hseqS, hcSw, _, _, hlenS⟩ := fixLeaf hplus_S hx₀_S hc_S hb_S PS hPS_len
    obtain ⟨hcS_L, seq₁, hseq₁, hlen₁, _⟩ := lift_listRecoloringSeq_of_induce hc hseqS
    let c' := overrideColoring c (S : Set V) cS hcS_L
    have hc'L : c'.RespectsList L := overrideColoring_respectsList hc cS hcS_L
    let S' := S.erase w.1
    have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem w.2, hcard]; omega
    have hc'_agree : ∀ z ∉ S', c' z = b z := fun z hz ↦ by
      by_cases hzw : z = w.1
      · rw [hzw]
        change overrideColoring c (S : Set V) cS hcS_L w.1 = b w.1
        rw [overrideColoring_apply_mem c cS hcS_L w.2, hcSw]; rfl
      · have hzS : z ∉ S := fun h ↦ hz (Finset.mem_erase.mpr ⟨hzw, h⟩)
        change overrideColoring c (S : Set V) cS hcS_L z = b z
        rw [overrideColoring_apply_notMem c cS hcS_L hzS]
        exact hagree z hzS
    have hreach' : ∀ u (hu : u ∈ S'), ∃ hx₀' : x₀ ∈ S',
        (G.induce (S' : Set V)).Reachable ⟨x₀, hx₀'⟩ ⟨u, hu⟩ ∧
        (G.induce (S' : Set V)).dist ⟨x₀, hx₀'⟩ ⟨u, hu⟩ ≤ 9 := fun u hu ↦ by
      have huS := Finset.erase_subset w.1 S hu
      obtain ⟨_, hRu, hdu⟩ := hreach u huS
      obtain ⟨hr', hR', hd'⟩ := walk_drop_avoid_max hx₀S w.2
        (fun z hz ↦ hwmax ⟨z, hz⟩ (Finset.mem_attach S ⟨z, hz⟩)) hu hRu
      exact ⟨hr', hR', hd'.trans hdu⟩
    obtain ⟨seq₂, hseq₂, hlen₂⟩ :=
      peel_final_cell hplus hx₀ hb m S' hS'_card hreach' c' hc'L hc'_agree
    have hcard_edges := card_edgesOn_eq_erase_add_degree G w.2
    refine ⟨seq₁ ++ seq₂.tail, hseq₁.append hseq₂, ?_⟩
    rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil, hlen₁, hcard_edges]
    dsimp only [S'] at hlen₂ hS'_card
    omega

private lemma peel_cell_subset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmin : ∀ v : V, 3 ≤ G.degree v)
    {L : V → Finset α} (hplus : IsPlusList G L 1) {X : Finset V} (hX : X.Nonempty)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y)
    (hcov : ∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9) {b : G.Coloring α} (hb : b.RespectsList L)
    (T' : Finset X) (hT'ne : T'.Nonempty)
    (hT'conn : ((voronoiQuot G X hX).induce (T' : Set X)).Connected)
    (x : X) (hxT' : x ∉ T') (p : X) (hpT' : p ∈ T') (u_p r_x : V)
    (hu_p : u_p ∈ voronoiCell G X hX p.1) (hr_x : r_x ∈ voronoiCell G X hX x.1)
    (hadj_pr : G.Adj u_p r_x) :
    ∀ (k : ℕ) (W_cur : Finset V), W_cur.card = k → W_cur ⊆ voronoiCell G X hX x.1 →
      (∀ u (hu : u ∈ W_cur), ∃ hr : r_x ∈ W_cur,
        (G.induce (W_cur : Set V)).Reachable ⟨r_x, hr⟩ ⟨u, hu⟩ ∧
        (G.induce (W_cur : Set V)).dist ⟨r_x, hr⟩ ⟨u, hu⟩ ≤ 18) →
      ∀ (c : G.Coloring α), c.RespectsList L →
        (∀ z ∉ (W_cur ∪ baseSet G X hX T'), c z = b z) →
        (∀ y ∈ T', IsVertexUnfrozen G L c y.1) →
        ∃ (c' : G.Coloring α) (seq : List (G.Coloring α)),
          IsListRecoloringSeqFrom L c c' seq ∧ c'.RespectsList L ∧
          (∀ z ∉ baseSet G X hX T', c' z = b z) ∧
          (∀ y ∈ T', IsVertexUnfrozen G L c' y.1) ∧
          (edgesOn G (baseSet G X hX T')).card + (seq.length - 1) ≤
            (edgesOn G (W_cur ∪ baseSet G X hX T')).card + 81 * W_cur.card
  | 0, W_cur, hcard, _, _, c, hc, hagree, hunf => by
    rw [Finset.card_eq_zero] at hcard; subst hcard
    simp only [Finset.empty_union, Finset.card_empty, Nat.mul_zero, Nat.add_zero] at hagree ⊢
    exact ⟨c, [c], IsListRecoloringSeqFrom.refl hc, hc, hagree, hunf, by simp⟩
  | m + 1, W_cur, hcard, hWsub, hWreach, c, hc, hagree, hunf => by
    classical
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < W_cur.card)
    obtain ⟨hrW, _⟩ := hWreach u₀ hu₀
    obtain ⟨w, _, hwmax⟩ := Finset.exists_max_image W_cur.attach
      (fun u ↦ (G.induce (W_cur : Set V)).dist ⟨r_x, hrW⟩ u)
      (Finset.attach_nonempty_iff.mpr ⟨u₀, hu₀⟩)
    let S := W_cur ∪ baseSet G X hX T'
    have hdisj : Disjoint W_cur (baseSet G X hX T') := by
      rw [Finset.disjoint_left]
      intro z hzW hzB
      have hzx := mem_voronoiCell_iff.mp (hWsub hzW)
      obtain ⟨y, hyT', hzy⟩ := mem_baseSet_iff.mp hzB
      exact hxT' ((Subtype.ext (hzx.symm.trans hzy)) ▸ hyT')
    have hwS : w.1 ∈ S := Finset.mem_union_left _ w.2
    have hbase_sub : baseSet G X hX T' ⊆ S := Finset.subset_union_right
    have hW_subS : W_cur ⊆ S := Finset.subset_union_left
    have hT'_subS : ∀ y ∈ T', y.1 ∈ S := fun y hy ↦
      hbase_sub (voronoiCell_subset_baseSet G hX hy
        (mem_voronoiCell_iff.mpr (voronoiCenter_self hconn hX y.2)))
    have hbase_reach : ∀ y₁ ∈ T', ∀ y₂ ∈ T', ∀ a ∈ voronoiCell G X hX y₁.1,
        ∀ d ∈ voronoiCell G X hX y₂.1,
        ∃ (haS : a ∈ S) (hdS : d ∈ S),
          (G.induce (S : Set V)).Reachable ⟨a, haS⟩ ⟨d, hdS⟩ := by
      intro y₁ hy₁ y₂ hy₂ a ha d hd
      have haS : a ∈ S := hbase_sub (voronoiCell_subset_baseSet G hX hy₁ ha)
      have hdS : d ∈ S := hbase_sub (voronoiCell_subset_baseSet G hX hy₂ hd)
      have hcell_reach : ∀ (y : X) (hy : y ∈ T') {u v : V}
          (hu : u ∈ voronoiCell G X hX y.1) (hv : v ∈ voronoiCell G X hX y.1),
          (G.induce (S : Set V)).Reachable
            ⟨u, hbase_sub (voronoiCell_subset_baseSet G hX hy hu)⟩
            ⟨v, hbase_sub (voronoiCell_subset_baseSet G hX hy hv)⟩ := by
        intro y hy u v hu hv
        obtain ⟨hyC, ⟨qu⟩, _⟩ := voronoiCell_reachable_and_dist hconn hX hcov y.2 hu
        obtain ⟨_, ⟨qv⟩, _⟩ := voronoiCell_reachable_and_dist hconn hX hcov y.2 hv
        obtain ⟨_, _, quS, _⟩ := walk_induce_transfer hyC hu qu fun z _ ↦
          hbase_sub (voronoiCell_subset_baseSet G hX hy z.2)
        obtain ⟨_, _, qvS, _⟩ := walk_induce_transfer hyC hv qv fun z _ ↦
          hbase_sub (voronoiCell_subset_baseSet G hX hy z.2)
        exact quS.reachable.symm.trans qvS.reachable
      obtain ⟨Qwalk⟩ := hT'conn ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      have hq_reach : ∀ {z₁ z₂ : (T' : Set X)}
          (q : ((voronoiQuot G X hX).induce (T' : Set X)).Walk z₁ z₂),
          (G.induce (S : Set V)).Reachable
            ⟨z₁.1.1, hT'_subS z₁.1 z₁.2⟩ ⟨z₂.1.1, hT'_subS z₂.1 z₂.2⟩ := by
        intro z₁ z₂ q
        induction q with
        | nil => exact Reachable.refl _
        | @cons z₁ z₃ z₂ h13 q' ih =>
          obtain ⟨_, a₁, ha₁, b₃, hb₃, hadj_ab⟩ := h13
          have h1 := hcell_reach z₁.1 z₁.2
            (mem_voronoiCell_iff.mpr (voronoiCenter_self hconn hX z₁.1.2)) ha₁
          have h2 : (G.induce (S : Set V)).Adj
              ⟨a₁, hbase_sub (voronoiCell_subset_baseSet G hX z₁.2 ha₁)⟩
              ⟨b₃, hbase_sub (voronoiCell_subset_baseSet G hX z₃.2 hb₃)⟩ := hadj_ab
          have h3 := hcell_reach z₃.1 z₃.2 hb₃
            (mem_voronoiCell_iff.mpr (voronoiCenter_self hconn hX z₃.1.2))
          exact (h1.trans h2.reachable).trans (h3.trans ih)
      have ha1 := hcell_reach y₁ hy₁ ha
        (mem_voronoiCell_iff.mpr (voronoiCenter_self hconn hX y₁.2))
      have hd2 := hcell_reach y₂ hy₂
        (mem_voronoiCell_iff.mpr (voronoiCenter_self hconn hX y₂.2)) hd
      exact ⟨haS, hdS, (ha1.trans (hq_reach Qwalk)).trans hd2⟩
    have hp_dist_w : ∃ (hpS : p.1 ∈ S),
        (G.induce (S : Set V)).Reachable ⟨p.1, hpS⟩ ⟨w.1, hwS⟩ ∧
        (G.induce (S : Set V)).dist ⟨p.1, hpS⟩ ⟨w.1, hwS⟩ ≤ 28 := by
      obtain ⟨hpC, hRp_up, hdp_up⟩ := voronoiCell_reachable_and_dist hconn hX hcov p.2 hu_p
      obtain ⟨Q1, hQ1⟩ := hRp_up.exists_walk_length_eq_dist
      obtain ⟨hpS, hu_pS, Q1S, hlen1⟩ := walk_induce_transfer hpC hu_p Q1 fun z _ ↦
        hbase_sub (voronoiCell_subset_baseSet G hX hpT' z.2)
      have hadj_S : (G.induce (S : Set V)).Adj ⟨u_p, hu_pS⟩ ⟨r_x, hW_subS hrW⟩ := hadj_pr
      obtain ⟨_, hRw_cur, hdw_cur⟩ := hWreach w.1 w.2
      obtain ⟨Q2, hQ2⟩ := hRw_cur.exists_walk_length_eq_dist
      obtain ⟨hr_xS, hwS', Q2S, hlen2⟩ := walk_induce_transfer hrW w.2 Q2 fun z _ ↦ hW_subS z.2
      let Qall := (Q1S.concat hadj_S).append Q2S
      exact ⟨hpS, Qall.reachable, (SimpleGraph.dist_le Qall).trans (by
        rw [Walk.length_append, Walk.length_concat]; omega)⟩
    obtain ⟨v_att, _, hv_min⟩ := Finset.exists_min_image T'.attach
      (fun y ↦ (G.induce (S : Set V)).dist ⟨y.1.1, hT'_subS y.1 y.2⟩ ⟨w.1, hwS⟩)
      (Finset.attach_nonempty_iff.mpr hT'ne)
    let v := v_att.1
    have hvT' : v ∈ T' := v_att.2
    have hvS := hT'_subS v hvT'
    obtain ⟨_, hp_reach_w, hp_dist_w⟩ := hp_dist_w
    have hv_dist_le28 : (G.induce (S : Set V)).dist ⟨v.1, hvS⟩ ⟨w.1, hwS⟩ ≤ 28 :=
      (hv_min ⟨p, hpT'⟩ (Finset.mem_attach T' ⟨p, hpT'⟩)).trans hp_dist_w
    have hv_reach_w : (G.induce (S : Set V)).Reachable ⟨v.1, hvS⟩ ⟨w.1, hwS⟩ :=
      (hbase_reach v hvT' p hpT' v.1
        (mem_voronoiCell_iff.mpr (voronoiCenter_self hconn hX v.2)) p.1
        (mem_voronoiCell_iff.mpr (voronoiCenter_self hconn hX p.2))).2.2.trans hp_reach_w
    obtain ⟨P, hP⟩ := hv_reach_w.exists_walk_length_eq_dist
    have hvw_G_ge5 : 5 ≤ G.dist v.1 w.1 := by
      have hne : v.1 ≠ x.1 := fun h ↦ hxT' (Subtype.ext h ▸ hvT')
      exact dist_ge_five_of_voronoiCenter_ne hconn hX hsep x.2 v.2 hne.symm
        (mem_voronoiCell_iff.mp (hWsub w.2))
    have hdist_mono : G.dist v.1 w.1 ≤ (G.induce (S : Set V)).dist ⟨v.1, hvS⟩ ⟨w.1, hwS⟩ :=
      (Embedding.induce (S : Set V)).toHom.dist_le hv_reach_w
    have hP5 : 5 ≤ P.length := by omega
    have hdeg_v : 3 ≤ (G.induce (S : Set V)).degree ⟨v.1, hvS⟩ := by
      rw [degree_induce_eq_of_neighbors_subset G hvS fun z hvz ↦ ?_]
      · exact hmin v.1
      · have hdz : G.dist v.1 z ≤ 4 := by rw [dist_eq_one_iff_adj.mpr hvz]; omega
        exact hbase_sub (voronoiCell_subset_baseSet G hX hvT'
          (mem_voronoiCell_iff.mpr (voronoiCenter_eq_of_dist_le_four hconn hX hsep v.2 hdz)))
    have hplus_S : IsPlusList (G.induce (S : Set V)) (listRestrict G L c (S : Set V)) 1 :=
      fun u ↦ isPlusListAt_listRestrict c (S : Set V) (hplus u.1)
    have hc_S : (c.induce (S : Set V)).RespectsList (listRestrict G L c (S : Set V)) :=
      induce_respectsList_listRestrict hc (S : Set V)
    have hb_S : (b.induce (S : Set V)).RespectsList (listRestrict G L c (S : Set V)) := fun u ↦ by
      rw [mem_listRestrict_iff]
      exact ⟨hb u.1, fun z huz hzS ↦ (hagree z hzS).symm ▸ (b.valid huz).symm⟩
    have hv_S : IsVertexUnfrozen (G.induce (S : Set V)) (listRestrict G L c (S : Set V))
        (c.induce (S : Set V)) ⟨v.1, hvS⟩ :=
      isVertexUnfrozen_induce_of_isVertexUnfrozen hvS (hunf v hvT')
    obtain ⟨cS, seqS, hseqS, hcSw, hcSv, hsuppS, hlenS⟩ :=
      fixVertex_keep_unfrozen hplus_S hc_S hb_S hv_S hdeg_v P hP hP5
    obtain ⟨hcS_L, seq₁, hseq₁, hlen₁, _⟩ := lift_listRecoloringSeq_of_induce hc hseqS
    let c₁ := overrideColoring c (S : Set V) cS hcS_L
    have hc₁L : c₁.RespectsList L := overrideColoring_respectsList hc cS hcS_L
    let W' := W_cur.erase w.1
    have hS_erase : S.erase w.1 = W' ∪ baseSet G X hX T' := by
      have hwB : w.1 ∉ baseSet G X hX T' := Finset.disjoint_left.mp hdisj w.2
      ext z
      simp only [S, W', Finset.mem_erase, Finset.mem_union]
      exact ⟨fun ⟨hzw, hz⟩ ↦ hz.elim (fun h ↦ Or.inl ⟨hzw, h⟩) Or.inr,
        fun hz ↦ hz.elim (fun ⟨hzw, h⟩ ↦ ⟨hzw, Or.inl h⟩)
          (fun h ↦ ⟨fun h' ↦ hwB (h' ▸ h), Or.inr h⟩)⟩
    have hc₁_agree : ∀ z ∉ (W' ∪ baseSet G X hX T'), c₁ z = b z := fun z hz ↦ by
      rw [← hS_erase] at hz
      by_cases hzw : z = w.1
      · rw [hzw]
        change overrideColoring c (S : Set V) cS hcS_L w.1 = b w.1
        rw [overrideColoring_apply_mem c cS hcS_L hwS, hcSw]; rfl
      · have hzS : z ∉ S := fun h ↦ hz (Finset.mem_erase.mpr ⟨hzw, h⟩)
        change overrideColoring c (S : Set V) cS hcS_L z = b z
        rw [overrideColoring_apply_notMem c cS hcS_L hzS]
        exact hagree z hzS
    have hc₁_unf : ∀ y ∈ T', IsVertexUnfrozen G L c₁ y.1 := fun y hyT' ↦ by
      by_cases hyv : y = v
      · rw [hyv]
        exact isVertexUnfrozen_overrideColoring_of_isVertexUnfrozen c hcS_L hvS hcSv
      · refine isVertexUnfrozen_of_agree_nbr (hunf y hyT') fun z hz ↦ ?_
        have hdz : G.dist y.1 z ≤ 1 := dist_le_one_of_eq_or_adj hz
        have hzS : z ∈ S :=
          hbase_sub (voronoiCell_subset_baseSet G hX hyT' (mem_voronoiCell_iff.mpr
            (voronoiCenter_eq_of_dist_le_four hconn hX hsep y.2 (by omega))))
        change overrideColoring c (S : Set V) cS hcS_L z = c z
        rw [overrideColoring_apply_mem c cS hcS_L hzS]
        let yS : S := ⟨y.1, hT'_subS y hyT'⟩
        let zS : S := ⟨z, hzS⟩
        have hyzS : zS = yS ∨ (G.induce (S : Set V)).Adj yS zS :=
          hz.imp Subtype.ext id
        have hd_yzS : (G.induce (S : Set V)).dist yS zS ≤ 1 := dist_le_one_of_eq_or_adj hyzS
        have hyS_reach_zS : (G.induce (S : Set V)).Reachable yS zS := by
          rcases hyzS with h_eq | hadj
          · exact h_eq ▸ Reachable.refl zS
          · exact hadj.reachable
        have hy_ne_v : y.1 ≠ v.1 := fun h ↦ hyv (Subtype.ext h)
        have h10_yv : 10 ≤ G.dist y.1 v.1 := hsep y.1 y.2 v.1 v.2 hy_ne_v
        refine hsuppS cS (List.mem_of_getLast? hseqS.1.2.2) zS ?_ ?_ ?_
        · intro hzP
          have hsp := walk_dist_split P hP hzP
          have hdvz : (G.induce (S : Set V)).dist ⟨v.1, hvS⟩ zS ≤ 2 ∨
              3 ≤ (G.induce (S : Set V)).dist ⟨v.1, hvS⟩ zS := by omega
          rcases hdvz with hle2 | hge3
          · have htri := hyS_reach_zS.dist_triangle_left ⟨v.1, hvS⟩
            have hmono : G.dist y.1 v.1 ≤ (G.induce (S : Set V)).dist yS ⟨v.1, hvS⟩ :=
              (Embedding.induce (S : Set V)).toHom.dist_le
                (hyS_reach_zS.trans (P.takeUntil zS hzP).reachable.symm)
            rw [SimpleGraph.dist_comm (u := zS) (v := ⟨v.1, hvS⟩)] at htri
            omega
          · have hzw_reach : (G.induce (S : Set V)).Reachable zS ⟨w.1, hwS⟩ :=
              (P.dropUntil zS hzP).reachable
            have htri := hzw_reach.dist_triangle_right yS
            have hmin_y := hv_min ⟨y, hyT'⟩ (Finset.mem_attach T' ⟨y, hyT'⟩)
            change (G.induce (S : Set V)).dist ⟨v.1, hvS⟩ ⟨w.1, hwS⟩ ≤
              (G.induce (S : Set V)).dist yS ⟨w.1, hwS⟩ at hmin_y
            omega
        · intro hvz
          have hdvz : (G.induce (S : Set V)).dist zS ⟨v.1, hvS⟩ = 1 :=
            dist_eq_one_iff_adj.mpr hvz.symm
          have htri := hyS_reach_zS.dist_triangle_left ⟨v.1, hvS⟩
          have hmono : G.dist y.1 v.1 ≤ (G.induce (S : Set V)).dist yS ⟨v.1, hvS⟩ :=
            (Embedding.induce (S : Set V)).toHom.dist_le
              (hyS_reach_zS.trans hvz.symm.reachable)
          omega
        · intro hwz
          have h5_yw : 5 ≤ G.dist y.1 w.1 := dist_ge_five_of_voronoiCenter_ne hconn hX hsep
            x.2 y.2 (fun h ↦ hxT' (Subtype.ext h.symm ▸ hyT'))
            (mem_voronoiCell_iff.mp (hWsub w.2))
          have htri := hconn.dist_triangle (u := y.1) (v := z) (w := w.1)
          have hwzG : G.dist z w.1 = 1 := dist_eq_one_iff_adj.mpr hwz.1.symm
          omega
    have hW'_card : W'.card = m := by rw [Finset.card_erase_of_mem w.2, hcard]; omega
    have hW'_sub : W' ⊆ voronoiCell G X hX x.1 := (Finset.erase_subset _ _).trans hWsub
    have hW'_reach : ∀ u (hu : u ∈ W'), ∃ hr : r_x ∈ W',
        (G.induce (W' : Set V)).Reachable ⟨r_x, hr⟩ ⟨u, hu⟩ ∧
        (G.induce (W' : Set V)).dist ⟨r_x, hr⟩ ⟨u, hu⟩ ≤ 18 := fun u hu ↦ by
      have huW := Finset.erase_subset w.1 W_cur hu
      obtain ⟨_, hRu, hdu⟩ := hWreach u huW
      obtain ⟨hr', hR', hd'⟩ := walk_drop_avoid_max hrW w.2
        (fun z hz ↦ hwmax ⟨z, hz⟩ (Finset.mem_attach W_cur ⟨z, hz⟩)) hu hRu
      exact ⟨hr', hR', hd'.trans hdu⟩
    obtain ⟨c₂, seq₂, hseq₂, hc₂L, hc₂_agree, hc₂_unf, hlen₂⟩ :=
      peel_cell_subset hconn hmin hplus hX hsep hcov hb T' hT'ne hT'conn x hxT'
        p hpT' u_p r_x hu_p hr_x hadj_pr m W' hW'_card hW'_sub hW'_reach c₁ hc₁L hc₁_agree hc₁_unf
    have hcard_edges := card_edgesOn_eq_erase_add_degree G hwS
    rw [hS_erase] at hcard_edges
    refine ⟨c₂, seq₁ ++ seq₂.tail, hseq₁.append hseq₂, hc₂L, hc₂_agree, hc₂_unf, ?_⟩
    have hlenS' : seq₁.length - 1 ≤ (G.induce (S : Set V)).degree ⟨w.1, hwS⟩ + 81 := by omega
    dsimp only [S, W'] at hcard_edges hlenS'
    rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
    change (edgesOn G (baseSet G X hX T')).card + (seq₂.length - 1) ≤
      (edgesOn G (W_cur.erase w.1 ∪ baseSet G X hX T')).card +
        81 * (W_cur.erase w.1).card at hlen₂
    have hWcard' : (W_cur.erase w.1).card + 1 = W_cur.card := by
      rw [Finset.card_erase_of_mem w.2, hcard]; omega
    omega

private lemma peel_quotient [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmin : ∀ v : V, 3 ≤ G.degree v)
    {L : V → Finset α} (hplus : IsPlusList G L 1) {X : Finset V} (hX : X.Nonempty)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 10 ≤ G.dist x y)
    (hcov : ∀ z : V, ∃ x ∈ X, G.dist x z ≤ 9) {x₀ : V} (hx₀X : x₀ ∈ X)
    (hx₀2 : IsPlusListAt G L 2 x₀) {b : G.Coloring α} (hb : b.RespectsList L) :
    ∀ (m : ℕ) (T : Finset X), T.card = m + 1 → (⟨x₀, hx₀X⟩ : X) ∈ T →
      ((voronoiQuot G X hX).induce (T : Set X)).Connected →
      ∀ (c : G.Coloring α), c.RespectsList L →
        (∀ z ∉ baseSet G X hX T, c z = b z) →
        (∀ y ∈ T, IsVertexUnfrozen G L c y.1) →
        ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L c b seq ∧
          seq.length - 1 ≤ (edgesOn G (baseSet G X hX T)).card + 81 * (baseSet G X hX T).card
  | 0, T, hcard, hx₀T, _, c, hc, hagree, _ => by
    have hT_eq : T = {⟨x₀, hx₀X⟩} := by
      have hsub : {⟨x₀, hx₀X⟩} ⊆ T := Finset.singleton_subset_iff.mpr hx₀T
      exact (Finset.eq_of_subset_of_card_le hsub (by simp [hcard])).symm
    subst hT_eq
    have hbase : baseSet G X hX {⟨x₀, hx₀X⟩} = voronoiCell G X hX x₀ := by
      ext z
      simp only [mem_baseSet_iff, Finset.mem_singleton, exists_eq_left, mem_voronoiCell_iff]
    rw [hbase] at hagree ⊢
    obtain ⟨seq, hseq, hlen⟩ := peel_final_cell hplus hx₀2 hb (voronoiCell G X hX x₀).card
      (voronoiCell G X hX x₀) rfl
      (fun u hu ↦ voronoiCell_reachable_and_dist hconn hX hcov hx₀X hu) c hc hagree
    exact ⟨seq, hseq, hlen.trans (by omega)⟩
  | m + 1, T, hcard, hx₀T, hTconn, c, hc, hagree, hunf => by
    classical
    obtain ⟨x, hxT, hxx₀, hT'conn⟩ :=
      exists_erase_connected (voronoiQuot G X hX) hTconn hx₀T (by omega)
    let T' := T.erase x
    have hxT' : x ∉ T' := Finset.notMem_erase x T
    have hx₀T' : (⟨x₀, hx₀X⟩ : X) ∈ T' := Finset.mem_erase.mpr ⟨hxx₀.symm, hx₀T⟩
    have hT'ne : T'.Nonempty := ⟨⟨x₀, hx₀X⟩, hx₀T'⟩
    have hT'card : T'.card = m + 1 := by rw [Finset.card_erase_of_mem hxT, hcard]; omega
    have hdeg_pos : 0 < ((voronoiQuot G X hX).induce (T : Set X)).degree ⟨x, hxT⟩ := by
      have hnt : Nontrivial (T : Set X) := ⟨⟨⟨x, hxT⟩, ⟨⟨x₀, hx₀X⟩, hx₀T⟩,
        fun h ↦ hxx₀ (congrArg Subtype.val h)⟩⟩
      exact hTconn.preconnected.degree_pos_of_nontrivial ⟨x, hxT⟩
    obtain ⟨pT, hp_mem⟩ := Finset.card_pos.mp (by
      rw [((voronoiQuot G X hX).induce (T : Set X)).card_neighborFinset_eq_degree]
      exact hdeg_pos)
    have hadj_xp : (voronoiQuot G X hX).Adj x pT.1 :=
      ((voronoiQuot G X hX).induce (T : Set X) |>.mem_neighborFinset ⟨x, hxT⟩ pT).mp hp_mem
    have hp_ne : pT.1 ≠ x := hadj_xp.1.symm
    have hpT' : pT.1 ∈ T' := Finset.mem_erase.mpr ⟨hp_ne, pT.2⟩
    obtain ⟨_, r_x, hr_x, u_p, hu_p, hadj_ru⟩ := hadj_xp
    have hdisj : Disjoint (voronoiCell G X hX x.1) (baseSet G X hX T') := by
      rw [Finset.disjoint_left]
      intro z hzx hzB
      obtain ⟨y, hyT', hzy⟩ := mem_baseSet_iff.mp hzB
      rw [mem_voronoiCell_iff] at hzx
      exact hxT' (Subtype.ext (hzx.symm.trans hzy) ▸ hyT')
    have hunion : voronoiCell G X hX x.1 ∪ baseSet G X hX T' = baseSet G X hX T := by
      ext z
      simp only [Finset.mem_union, mem_voronoiCell_iff, mem_baseSet_iff]
      constructor
      · rintro (hzx | ⟨y, hyT', hzy⟩)
        · exact ⟨x, hxT, hzx⟩
        · exact ⟨y, Finset.erase_subset _ _ hyT', hzy⟩
      · rintro ⟨y, hyT, hzy⟩
        by_cases hyx : y = x
        · exact Or.inl (hzy.trans (congrArg Subtype.val hyx))
        · exact Or.inr ⟨y, Finset.mem_erase.mpr ⟨hyx, hyT⟩, hzy⟩
    have hcell_reach : ∀ u (hu : u ∈ voronoiCell G X hX x.1),
        ∃ hr : r_x ∈ voronoiCell G X hX x.1,
          (G.induce (voronoiCell G X hX x.1 : Set V)).Reachable ⟨r_x, hr⟩ ⟨u, hu⟩ ∧
          (G.induce (voronoiCell G X hX x.1 : Set V)).dist ⟨r_x, hr⟩ ⟨u, hu⟩ ≤ 18 := by
      intro u hu
      obtain ⟨hxC, hRr, hdr⟩ := voronoiCell_reachable_and_dist hconn hX hcov x.2 hr_x
      obtain ⟨_, hRu, hdu⟩ := voronoiCell_reachable_and_dist hconn hX hcov x.2 hu
      have htri := hRr.symm.dist_triangle_left ⟨u, hu⟩
      nth_rw 2 [SimpleGraph.dist_comm] at htri
      exact ⟨hr_x, hRr.symm.trans hRu, by omega⟩
    have hagree' : ∀ z ∉ (voronoiCell G X hX x.1 ∪ baseSet G X hX T'), c z = b z := by
      rw [hunion]; exact hagree
    have hunf' : ∀ y ∈ T', IsVertexUnfrozen G L c y.1 := fun y hy ↦
      hunf y (Finset.erase_subset _ _ hy)
    obtain ⟨c₁, seq₁, hseq₁, hc₁L, hc₁_agree, hc₁_unf, hlen₁⟩ :=
      peel_cell_subset hconn hmin hplus hX hsep hcov hb T' hT'ne hT'conn x hxT' pT.1 hpT'
        u_p r_x hu_p hr_x hadj_ru.symm (voronoiCell G X hX x.1).card
        (voronoiCell G X hX x.1) rfl Subset.rfl hcell_reach c hc hagree' hunf'
    obtain ⟨seq₂, hseq₂, hlen₂⟩ := peel_quotient hconn hmin hplus hX hsep hcov hx₀X hx₀2 hb
      m T' hT'card hx₀T' hT'conn c₁ hc₁L hc₁_agree hc₁_unf
    have hcard_union : (voronoiCell G X hX x.1).card + (baseSet G X hX T').card =
        (baseSet G X hX T).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hunion] at hlen₁
    refine ⟨seq₁ ++ seq₂.tail, hseq₁.append hseq₂, ?_⟩
    rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
    omega

end Stage3Voronoi

section MainResults

universe u v

/-- Lemma `lem:degreeplus_linearbound` (explicit recolouring sequence form): if `G` is connected
with minimum degree at least `3` and `L` is a `+1`-list assignment with a `+2`-list at some
vertex, then any two `L`-colourings are joined by a recolouring sequence of length at most
`c * |V| + |E(G)|` for an absolute constant `c : ℕ` (`c = 88`). -/
theorem exists_seq_linear_of_three_le_minDegree :
    ∃ c : ℕ, ∀ {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {L : V → Finset α},
      G.Connected → (∀ v : V, 3 ≤ G.degree v) → IsPlusList G L 1 →
      (∃ x₀ : V, IsPlusListAt G L 2 x₀) →
      ∀ {a b : G.Coloring α}, a.RespectsList L → b.RespectsList L →
        ∃ seq : List (G.Coloring α),
          IsListRecoloringSeqFrom L a b seq ∧
          seq.length - 1 ≤ c * Fintype.card V + G.edgeFinset.card := by
  refine ⟨88, fun {V α} _ G _ L hconn hmin hplus ⟨x₀, hx₀⟩ {a b} ha hb ↦ ?_⟩
  classical
  obtain ⟨X, c, seq₁, hx₀X, hsep, hcov, hseq₁, hcX, hlen₁⟩ :=
    unfreeze_max_ten_separated hconn hmin hplus hx₀ ha
  have hcL : c.RespectsList L := hseq₁.2 c (List.mem_of_getLast? hseq₁.1.2.2)
  have hXne : X.Nonempty := ⟨x₀, hx₀X⟩
  let T : Finset X := Finset.univ
  have hTcard : T.card = (Fintype.card X - 1) + 1 := by
    have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨⟨x₀, hx₀X⟩⟩
    rw [Finset.card_univ]
    omega
  have hQconn : ((voronoiQuot G X hXne).induce (T : Set X)).Connected := by
    let e : voronoiQuot G X hXne ≃g (voronoiQuot G X hXne).induce (T : Set X) :=
      { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hpre := (e.preconnected_iff).mp (voronoiQuot_connected hconn hXne).preconnected
    have : Nonempty (T : Set X) := ⟨⟨⟨x₀, hx₀X⟩, Finset.mem_univ _⟩⟩
    exact ⟨hpre⟩
  obtain ⟨seq₂, hseq₂, hlen₂⟩ := peel_quotient hconn hmin hplus hXne hsep hcov hx₀X hx₀ hb
    (Fintype.card X - 1) T hTcard (Finset.mem_univ _) hQconn c hcL
    (fun z hz ↦ (hz ((baseSet_univ G hXne).symm ▸ Finset.mem_univ z)).elim)
    (fun y _ ↦ hcX y.1 y.2)
  rw [baseSet_univ, edgesOn_univ, Finset.card_univ] at hlen₂
  refine ⟨seq₁ ++ seq₂.tail, hseq₁.append hseq₂, ?_⟩
  rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
  omega

/-- Remark on Lemma `lem:degreeplus_linearbound` (`arXiv:2505.08020`, line 524): under the
hypotheses of `exists_seq_linear_of_three_le_minDegree`, `diam C(G, L) ≤ (c + d̄ / 2) |V(G)|`
for some constant `c > 0` (`c = 88`). -/
theorem diam_le_add_half_avgDeg_of_three_le_minDegree :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {L : V → Finset α},
      G.Connected → (∀ v : V, 3 ≤ G.degree v) → IsPlusList G L 1 →
      (∃ x₀ : V, IsPlusListAt G L 2 x₀) →
      ((listRecoloringGraph G L).diam : ℝ) ≤ (c + G.avgDegree / 2) * (Fintype.card V : ℝ) := by
  obtain ⟨c₀, hseq_all⟩ := exists_seq_linear_of_three_le_minDegree.{u, v}
  refine ⟨(c₀ : ℝ) + 1, by positivity, fun {V α} _ G _ L hconn hmin hplus hx₀ ↦ ?_⟩
  have hdiam_nat : (listRecoloringGraph G L).diam ≤ c₀ * Fintype.card V + G.edgeFinset.card := by
    refine ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_)
    obtain ⟨seq, hseq, hlen⟩ := hseq_all hconn hmin hplus hx₀ ha hb
    obtain ⟨_, _, w, hw⟩ := hseq.exists_walk
    exact (edist_le w).trans (Nat.cast_le.mpr (hw.trans hlen))
  have hdiam_real : ((listRecoloringGraph G L).diam : ℝ) ≤
      (c₀ : ℝ) * (Fintype.card V : ℝ) + (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hdiam_nat
  have : Nonempty V := hconn.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  have hedges : (G.edgeFinset.card : ℝ) = (G.avgDegree / 2) * (Fintype.card V : ℝ) := by
    rw [G.avgDegree_eq_two_mul_card_edgeFinset_div]
    field_simp [hcard_ne]
  rw [hedges] at hdiam_real
  nlinarith

/-- Lemma `lem:degreeplus_linearbound` (`arXiv:2505.08020`, lines 501-506): there exists an
absolute constant `C` such that for every connected finite simple graph `G` with minimum degree
at least `3` and every `+1`-list assignment `L` with a `+2`-list at some vertex,
`diam C(G, L) ≤ C * d̄(G) * |V(G)|`. -/
theorem diam_le_linear_of_three_le_minDegree :
    ∃ C : ℝ, ∀ {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {L : V → Finset α},
      G.Connected → (∀ v : V, 3 ≤ G.degree v) → IsPlusList G L 1 →
      (∃ x₀ : V, IsPlusListAt G L 2 x₀) →
      ((listRecoloringGraph G L).diam : ℝ) ≤ C * G.avgDegree * (Fintype.card V : ℝ) := by
  obtain ⟨c, hcpos, hdiam_all⟩ := diam_le_add_half_avgDeg_of_three_le_minDegree.{u, v}
  refine ⟨c / 3 + 1 / 2, fun {V α} _ G _ L hconn hmin hplus hx₀ ↦ ?_⟩
  have : Nonempty V := hconn.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 3 * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * G.avgDegree := by
    rw [G.card_mul_avgDegree]
    calc 3 * (Fintype.card V : ℝ) = ∑ _v : V, (3 : ℝ) := by
          simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v : V, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ by
          exact_mod_cast hmin v
  have hd3 : 3 ≤ G.avgDegree := by nlinarith
  have h1 := hdiam_all hconn hmin hplus hx₀
  nlinarith

end MainResults

end Papers.arxiv_2505_08020
