module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.CycleWalkSlicing
public import Papers.arxiv_2511_09732.CycleOverlapStitching

/-!
# Pairwise Cycle Overlap Structure in Minimum Cycle Bases

This module formalizes Theorem `Thm:MCB_Intersect` (Section 5.2 and Appendix B.2) of
Perrin E. Ruth and Maria K. Cameron, *Theory and algorithms for clusters of cycles in graphs for
material networks* (`arXiv:2511.09732v1`).

## Main declarations

* `mcb_intersect_format_strict`: sharp characterization of the intersection of any two distinct
  intersecting MCB cycles `C₁, C₂` (`cycleLength C₁ ≤ cycleLength C₂`), producing a cyclic
  `CycleIntersectionDecomp` where all separating path pairs `Q₁ i, Q₂ i` (`i < k - 1`) have equal
  length strictly less than `γ₁.length / 2` except in the antipodal two-vertex degenerate case
  (`k = 2`, `P 0 = nil`, `P 1 = nil`, `2 * |Q₁ 0| = 2 * |Q₂ 0| = |γ₁|`).
* `mcb_intersect_format`: weak-inequality formulation of `Thm:MCB_Intersect` (`≤ |C₁|/2` for all
  `i < k - 1`, with `|Q₂ (k-1)| = |Q₁ (k-1)| + |C₂| - |C₁|` and `|Q_j (k-1)| ≥ |C_j|/2`).

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* `\label{Thm:MCB_Intersect}` (`L3020–3040`) and Appendix B.2 proof (`L3922–4089`):
  `mcb_intersect_format_strict`, `mcb_intersect_format`.

## Formalization Notes

None for Theorem `Thm:MCB_Intersect` (`arXiv:2511.09732v1`).
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section CaseConstructions

variable {V : Type*} {G : SimpleGraph V}

private def StrictDecompProp (γ₁ γ₂ : SimpleCycle G) : Prop :=
  ∃ (d : CycleIntersectionDecomp G γ₁ γ₂),
    (∀ i : Fin d.k, i.val + 1 < d.k →
      (d.Q₁ i).length = (d.Q₂ i).length ∧ 2 * (d.Q₁ i).length ≤ γ₁.length) ∧
    (d.Q₂ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length =
      (d.Q₁ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length + γ₂.length - γ₁.length ∧
    γ₁.length ≤ 2 * (d.Q₁ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length ∧
    γ₂.length ≤ 2 * (d.Q₂ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length ∧
    ((∃ hk2 : d.k = 2, (d.P ⟨0, d.hk⟩).length = 0 ∧
      (d.P ⟨1, hk2.symm ▸ Nat.one_lt_two⟩).length = 0 ∧
      2 * (d.Q₁ ⟨0, d.hk⟩).length = γ₁.length ∧ 2 * (d.Q₂ ⟨0, d.hk⟩).length = γ₁.length) ∨
      ∀ i : Fin d.k, i.val + 1 < d.k → 2 * (d.Q₁ i).length < γ₁.length)

private lemma mcb_intersect_case1 [DecidableEq V] [Fintype V] [Fintype G.edgeSet]
    {γ₁ γ₂ : SimpleCycle G} (_hγ₁γ₂_len : γ₁.length ≤ γ₂.length)
    (hcard1 : (cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace).card = 1) :
    StrictDecompProp γ₁ γ₂ := by
  obtain ⟨u, huS⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨hu₁, hu₂⟩ := (mem_cycleVerts_inter_iff_edges u).mp (huS ▸ Finset.mem_singleton_self u)
  obtain ⟨w₁, hw₁, hγ₁w⟩ := exists_isCycle_of_mem_edges γ₁ hu₁
  obtain ⟨w₂, hw₂, hγ₂w⟩ := exists_isCycle_of_mem_edges γ₂ hu₂
  obtain ⟨hw₁', hγ₁'⟩ := nilStitch_of_cycle hw₁ hγ₁w
  obtain ⟨hw₂', hγ₂'⟩ := nilStitch_of_cycle hw₂ hγ₂w
  let d : CycleIntersectionDecomp G γ₁ γ₂ :=
    { k := 1, hk := Nat.zero_lt_one, a := fun _ ↦ u, b := fun _ ↦ u, P := fun _ ↦ Walk.nil
      Q₁ := fun _ ↦ w₁, Q₂ := fun _ ↦ w₂
      w₁ := stitchWalk Nat.zero_lt_one (fun _ ↦ Walk.nil) (fun _ ↦ w₁)
      w₂ := stitchWalk Nat.zero_lt_one (fun _ ↦ Walk.nil) (fun _ ↦ w₂)
      hw₁ := hw₁', hw₂ := hw₂', hγ₁ := hγ₁', hγ₂ := hγ₂', w₁_eq := rfl, w₂_eq := rfl
      P_isPath := fun _ ↦ Walk.IsPath.nil
      Q₁_pos := fun _ ↦ Walk.not_nil_iff_lt_length.mp hw₁.not_nil
      Q₂_pos := fun _ ↦ Walk.not_nil_iff_lt_length.mp hw₂.not_nil
      Q₁_isPath := fun h _ ↦ h.elim (fun _ ↦ by omega) (fun hne ↦ absurd rfl hne)
      Q₂_isPath := fun h _ ↦ h.elim (fun _ ↦ by omega) (fun hne ↦ absurd rfl hne)
      shared_vert := fun x hx1 hx2 ↦ by
        have hxS := (mem_cycleVerts_inter_iff_edges x).mpr
          ⟨(cycleWalk_mem_support_iff hw₁' hγ₁' x).mp hx1,
           (cycleWalk_mem_support_iff hw₂' hγ₂' x).mp hx2⟩
        rw [huS, Finset.mem_singleton] at hxS; subst hxS; exact ⟨0, Walk.start_mem_support _⟩
      shared_edge := fun e he1 he2 ↦ by
        have he1' : e ∈ γ₁.edges := by rwa [← hγ₁', SimpleCycle.mem_edges_ofWalk_iff]
        have he2' : e ∈ γ₂.edges := by rwa [← hγ₂', SimpleCycle.mem_edges_ofWalk_iff]
        induction e using Sym2.ind with | _ x y =>
          have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp (γ₁.not_isDiag_of_mem_edges he1')
          have hxS := (mem_cycleVerts_inter_iff_edges x).mpr
            ⟨⟨s(x, y), he1', Sym2.mem_mk_left _ _⟩, ⟨s(x, y), he2', Sym2.mem_mk_left _ _⟩⟩
          have hyS := (mem_cycleVerts_inter_iff_edges y).mpr
            ⟨⟨s(x, y), he1', Sym2.mem_mk_right _ _⟩, ⟨s(x, y), he2', Sym2.mem_mk_right _ _⟩⟩
          rw [huS, Finset.mem_singleton] at hxS hyS; exact absurd (hxS.trans hyS.symm) hxy }
  have hlen₁ : w₁.length = γ₁.length := by rw [← SimpleCycle.length_ofWalk w₁ hw₁, hγ₁w]
  have hlen₂ : w₂.length = γ₂.length := by rw [← SimpleCycle.length_ofWalk w₂ hw₂, hγ₂w]
  refine ⟨d, fun i hi ↦ by have := i.isLt; change i.val + 1 < 1 at hi; omega,
    by change w₂.length = w₁.length + γ₂.length - γ₁.length; omega,
    by change γ₁.length ≤ 2 * w₁.length; omega,
    by change γ₂.length ≤ 2 * w₂.length; omega,
    Or.inr (fun i hi ↦ by have := i.isLt; change i.val + 1 < 1 at hi; omega)⟩

private lemma mcb_intersect_case2 [DecidableEq V] [Fintype V] [Fintype G.edgeSet]
    {γ₁ γ₂ : SimpleCycle G} (hγ₁rel : γ₁.toCycleSpace ∈ RelevantCycles G)
    (hγ₂rel : γ₂.toCycleSpace ∈ RelevantCycles G) (_hγ₁γ₂_len : γ₁.length ≤ γ₂.length)
    (hcard2 : (cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace).card = 2)
    (hanti : ∀ u ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace,
      ∀ v ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace,
        u ≠ v → ¬ 2 * G.dist u v < γ₁.length) :
    StrictDecompProp γ₁ γ₂ := by
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp hcard2
  have huS : u ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace := by rw [hS]; simp
  have hvS : v ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace := by rw [hS]; simp
  obtain ⟨hu₁, hu₂⟩ := (mem_cycleVerts_inter_iff_edges u).mp huS
  obtain ⟨hv₁, hv₂⟩ := (mem_cycleVerts_inter_iff_edges v).mp hvS
  have hge_dist : γ₁.length ≤ 2 * G.dist u v := not_lt.mp (hanti u huS v hvS huv)
  have h2dist_le : 2 * G.dist u v ≤ γ₁.length := by
    obtain ⟨_, _, _, _, _⟩ := (dist_cycleSubgraph_eq_dist hγ₁rel hu₁ hv₁).2.2; omega
  have h2dist : 2 * G.dist u v = γ₁.length := le_antisymm h2dist_le hge_dist
  obtain ⟨w₁, hw₁, p₁, q₁, hγ₁w, hw₁_app, hp₁_path, hq₁_path, hp₁_len, hq₁_len⟩ :=
    cycle_split_u_v hγ₁rel huv hu₁ hv₁
  obtain ⟨w₂, hw₂, p₂, q₂, hγ₂w, hw₂_app, hp₂_path, hq₂_path, hp₂_len, hq₂_len⟩ :=
    cycle_split_u_v hγ₂rel huv hu₂ hv₂
  obtain ⟨hw₁', hγ₁', hQ₁_pos, hQ₁_path⟩ :=
    fin2Stitch_of_cycle hw₁ hγ₁w huv hw₁_app hp₁_path hq₁_path
  obtain ⟨hw₂', hγ₂', hQ₂_pos, hQ₂_path⟩ :=
    fin2Stitch_of_cycle hw₂ hγ₂w huv hw₂_app hp₂_path hq₂_path
  let d : CycleIntersectionDecomp G γ₁ γ₂ :=
    { k := 2, hk := Nat.zero_lt_two, a := ![u, v], b := ![u, v], P := fun _ ↦ Walk.nil
      Q₁ := fin2Walk p₁ q₁, Q₂ := fin2Walk p₂ q₂
      w₁ := stitchWalk Nat.zero_lt_two (fun _ ↦ Walk.nil) (fin2Walk p₁ q₁)
      w₂ := stitchWalk Nat.zero_lt_two (fun _ ↦ Walk.nil) (fin2Walk p₂ q₂)
      hw₁ := hw₁', hw₂ := hw₂', hγ₁ := hγ₁', hγ₂ := hγ₂', w₁_eq := rfl, w₂_eq := rfl
      P_isPath := fun _ ↦ Walk.IsPath.nil, Q₁_pos := hQ₁_pos, Q₂_pos := hQ₂_pos
      Q₁_isPath := fun _ ↦ hQ₁_path, Q₂_isPath := fun _ ↦ hQ₂_path
      shared_vert := fun x hx1 hx2 ↦ by
        have hxS := (mem_cycleVerts_inter_iff_edges x).mpr
          ⟨(cycleWalk_mem_support_iff hw₁' hγ₁' x).mp hx1,
           (cycleWalk_mem_support_iff hw₂' hγ₂' x).mp hx2⟩
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hxS
        exact hxS.elim (· ▸ ⟨0, Walk.start_mem_support _⟩) (· ▸ ⟨1, Walk.start_mem_support _⟩)
      shared_edge := fun e he1 he2 ↦ by
        have he1' : e ∈ γ₁.edges := by rwa [← hγ₁', SimpleCycle.mem_edges_ofWalk_iff]
        have he2' : e ∈ γ₂.edges := by rwa [← hγ₂', SimpleCycle.mem_edges_ofWalk_iff]
        induction e using Sym2.ind with | _ x y =>
          have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp (γ₁.not_isDiag_of_mem_edges he1')
          have hmem : ∀ z, z ∈ s(x, y) → z = u ∨ z = v := fun z hz ↦ by
            have hzS := (mem_cycleVerts_inter_iff_edges z).mpr ⟨⟨_, he1', hz⟩, ⟨_, he2', hz⟩⟩
            rwa [hS, Finset.mem_insert, Finset.mem_singleton] at hzS
          have hadj : G.Adj u v := by
            have hes := γ₁.edges_subset_edgeSet he1'
            rcases hmem x (Sym2.mem_mk_left _ _) with rfl | rfl <;>
              rcases hmem y (Sym2.mem_mk_right _ _) with rfl | rfl
            all_goals first | exact absurd rfl hxy | exact hes | exact hes.symm
          have := (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
          have := γ₁.three_le_length; omega }
  have hQ₁_0 : (d.Q₁ ⟨0, d.hk⟩).length = p₁.length := by
    dsimp only [d]; exact fin2Walk_length_zero p₁ q₁
  have hQ₁_1 : (d.Q₁ ⟨1, Nat.one_lt_two⟩).length = q₁.length := by
    dsimp only [d]; exact fin2Walk_length_one p₁ q₁
  have hQ₂_0 : (d.Q₂ ⟨0, d.hk⟩).length = p₂.length := by
    dsimp only [d]; exact fin2Walk_length_zero p₂ q₂
  have hQ₂_1 : (d.Q₂ ⟨1, Nat.one_lt_two⟩).length = q₂.length := by
    dsimp only [d]; exact fin2Walk_length_one p₂ q₂
  have hsub : (⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩ : Fin d.k) = ⟨1, Nat.one_lt_two⟩ := rfl
  refine ⟨d, fun i hi ↦ ?_, by rw [hsub, hQ₂_1, hQ₁_1]; omega,
    by rw [hsub, hQ₁_1]; omega, by rw [hsub, hQ₂_1]; omega,
    Or.inl ⟨rfl, rfl, rfl, by rw [hQ₁_0]; omega, by rw [hQ₂_0]; omega⟩⟩
  have hi0 : i = ⟨0, d.hk⟩ := Fin.ext (by change i.val + 1 < 2 at hi; change i.val = 0; omega)
  rw [hi0, hQ₁_0, hQ₂_0]; omega

private lemma mcb_intersect_case3_exists_pair [DecidableEq V] [Fintype V] [Fintype G.edgeSet]
    {γ₁ γ₂ : SimpleCycle G}
    (hne : (cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace).Nonempty)
    (hnot1 : (cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace).card ≠ 1)
    (hnot2 : ¬ ((cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace).card = 2 ∧
      ∀ u ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace,
        ∀ v ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace,
          u ≠ v → ¬ 2 * G.dist u v < γ₁.length)) :
    ∃ u ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace,
      ∃ v ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace,
        u ≠ v ∧ 2 * G.dist u v < γ₁.length := by
  set S := cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace
  by_cases h2 : S.card = 2
  · simp only [S] at h2; push Not at hnot2; exact hnot2 h2
  · have h3 : 3 ≤ S.card := by have := hne.card_pos; omega
    obtain ⟨u, huS⟩ := hne
    obtain ⟨w₁, hw₁, hγ₁w⟩ :=
      exists_isCycle_of_mem_edges γ₁ ((mem_cycleVerts_inter_iff_edges u).mp huS).1
    have hlen : w₁.length = γ₁.length := by rw [← SimpleCycle.length_ofWalk w₁ hw₁, hγ₁w]
    have hcard_er : 2 ≤ (S.erase u).card := by rw [Finset.card_erase_of_mem huS]; omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (S.erase u).card)
    have hx₁S := Finset.mem_of_mem_erase hx₁; have hx₂S := Finset.mem_of_mem_erase hx₂
    have hx₁u := (Finset.mem_erase.mp hx₁).1; have hx₂u := (Finset.mem_erase.mp hx₂).1
    obtain ⟨i₁, hi₁⟩ :=
      cycleWalk_exists_getVert hw₁ hγ₁w ((mem_cycleVerts_inter_iff_edges x₁).mp hx₁S).1
    obtain ⟨i₂, hi₂⟩ :=
      cycleWalk_exists_getVert hw₁ hγ₁w ((mem_cycleVerts_inter_iff_edges x₂).mp hx₂S).1
    have hi_pos : ∀ {x : V} {i : Fin γ₁.length}, x ≠ u → w₁.getVert i.val = x → 0 < i.val :=
      fun hxu hi ↦ Nat.pos_of_ne_zero fun h0 ↦ hxu (by simpa [h0] using hi.symm)
    have := hi_pos hx₁u hi₁; have := hi_pos hx₂u hi₂
    have hine : i₁.val ≠ i₂.val := fun heq ↦ hxne (by rw [← hi₁, ← hi₂, heq])
    have hdist_le : ∀ i : Fin γ₁.length,
        G.dist u (w₁.getVert i.val) ≤ min i.val (γ₁.length - i.val) := fun i ↦ le_min
      (by have h := G.dist_le (w₁.take i.val)
          rwa [Walk.take_length, hlen, min_eq_left i.isLt.le] at h)
      (by have h := G.dist_le (w₁.drop i.val).reverse
          rwa [Walk.length_reverse, Walk.drop_length, hlen] at h)
    rcases (by omega : 2 * i₁.val ≠ γ₁.length ∨ 2 * i₂.val ≠ γ₁.length) with h | h
    · exact ⟨u, huS, x₁, hx₁S, hx₁u.symm, by have := hdist_le i₁; rw [hi₁] at this; omega⟩
    · exact ⟨u, huS, x₂, hx₂S, hx₂u.symm, by have := hdist_le i₂; rw [hi₂] at this; omega⟩

private lemma mcb_intersect_case3_decomp [DecidableEq V] [Fintype V] [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) {C₁ C₂ : G.cycleSpace}
    (hC₁ : C₁ ∈ M) (hC₂ : C₂ ∈ M) (hCne : C₁ ≠ C₂)
    {γ₁ γ₂ : SimpleCycle G} (hγ₁ : γ₁.toCycleSpace = C₁) (hγ₂ : γ₂.toCycleSpace = C₂)
    (hγ₁γ₂_len : γ₁.length ≤ γ₂.length)
    {u v : V} (huS : u ∈ cycleVerts C₁ ∩ cycleVerts C₂)
    (hvS : v ∈ cycleVerts C₁ ∩ cycleVerts C₂) (huv : u ≠ v) (hd2 : 2 * G.dist u v < γ₁.length) :
    ∃ (d₀ : CycleIntersectionDecomp G γ₁ γ₂) (i₀ : Fin d₀.k),
      (∀ i : Fin d₀.k, i ≠ i₀ → (d₀.Q₁ i).length = (d₀.Q₂ i).length) ∧
      (d₀.Q₂ i₀).length = (d₀.Q₁ i₀).length + γ₂.length - γ₁.length ∧
      γ₁.length ≤ 2 * (d₀.Q₁ i₀).length ∧ γ₂.length ≤ 2 * (d₀.Q₂ i₀).length := by
  subst hγ₁ hγ₂
  have hγ₁rel : γ₁.toCycleSpace ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M, hM, hC₁⟩
  have hγ₂rel : γ₂.toCycleSpace ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M, hM, hC₂⟩
  obtain ⟨hu₁, hu₂⟩ := (mem_cycleVerts_inter_iff_edges u).mp huS
  obtain ⟨hv₁, hv₂⟩ := (mem_cycleVerts_inter_iff_edges v).mp hvS
  obtain ⟨w₁, hw₁, hγ₁w, hmono₁⟩ := simpleCycle_exists_strictMono_walk hγ₁rel hu₁ hv₁ huv hd2
  obtain ⟨w₂, hw₂, hγ₂w, hmono₂⟩ :=
    simpleCycle_exists_strictMono_walk hγ₂rel hu₂ hv₂ huv (by omega)
  set S := cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace
  let d := G.dist u v
  let key : V → ℤ ×ₗ ℤ := fun x ↦ rectOrderKey d (distanceEmbedding G u v x)
  have hkey_inj : Set.InjOn key (S : Set V) := fun x hx y hy hxy ↦ by
    obtain ⟨ix, rfl⟩ :=
      cycleWalk_exists_getVert hw₁ hγ₁w ((mem_cycleVerts_inter_iff_edges x).mp hx).1
    obtain ⟨iy, rfl⟩ :=
      cycleWalk_exists_getVert hw₁ hγ₁w ((mem_cycleVerts_inter_iff_edges y).mp hy).1
    rw [hmono₁.injective hxy]
  let m := S.card
  have hm2 : 2 ≤ m := (Finset.card_pair huv) ▸
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hvS⟩)
  have hm : 0 < m := by omega
  let K := S.image key
  have hKm : K.card = m := Finset.card_image_of_injOn hkey_inj
  let emb := K.orderEmbOfFin hKm
  have hs_ex : ∀ t : Fin m, ∃! x ∈ S, key x = emb t := fun t ↦ by
    obtain ⟨x, hxS, hxk⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem K hKm t)
    exact ⟨x, ⟨hxS, hxk⟩, fun y ⟨hyS, hyk⟩ ↦ hkey_inj hyS hxS (hyk.trans hxk.symm)⟩
  let s : Fin m → V := fun t ↦ Classical.choose (hs_ex t)
  have hs_mem : ∀ t : Fin m, s t ∈ S := fun t ↦ (Classical.choose_spec (hs_ex t)).1.1
  have hs_key : ∀ t : Fin m, key (s t) = emb t := fun t ↦ (Classical.choose_spec (hs_ex t)).1.2
  have hs_inj : Function.Injective s :=
    fun t₁ t₂ h ↦ emb.injective (by rw [← hs_key t₁, ← hs_key t₂, h])
  have hs_surj : ∀ x ∈ S, ∃ t : Fin m, s t = x := fun x hxS ↦ by
    obtain ⟨t, ht⟩ : key x ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem key hxS
    exact ⟨t, hkey_inj (hs_mem t) hxS ((hs_key t).trans ht)⟩
  have hidx_ex : ∀ {γ : SimpleCycle G} {w : G.Walk u u} (hw : w.IsCycle),
      SimpleCycle.ofWalk w hw = γ → (∀ t : Fin m, ∃ e ∈ γ.edges, s t ∈ e) →
      ∀ t : Fin m, ∃! i : Fin γ.length, w.getVert i.val = s t := fun hw hγw hm_S t ↦ by
    obtain ⟨i, hi⟩ := cycleWalk_exists_getVert hw hγw (hm_S t)
    have hl := (SimpleCycle.length_ofWalk _ hw).symm.trans (congrArg SimpleCycle.length hγw)
    refine ⟨i, hi, fun j hj ↦ Fin.ext (hw.getVert_injOn' ?_ ?_ (hj.trans hi.symm))⟩ <;>
      rw [Set.mem_ofPred_eq] <;> omega
  have hidx₁_ex := hidx_ex hw₁ hγ₁w fun t ↦ ((mem_cycleVerts_inter_iff_edges (s t)).mp (hs_mem t)).1
  have hidx₂_ex := hidx_ex hw₂ hγ₂w fun t ↦ ((mem_cycleVerts_inter_iff_edges (s t)).mp (hs_mem t)).2
  let idx₁ := fun t ↦ Classical.choose (hidx₁_ex t)
  let idx₂ := fun t ↦ Classical.choose (hidx₂_ex t)
  have hidx₁_vert : ∀ t, w₁.getVert (idx₁ t).val = s t :=
    fun t ↦ (Classical.choose_spec (hidx₁_ex t)).1
  have hidx₂_vert : ∀ t, w₂.getVert (idx₂ t).val = s t :=
    fun t ↦ (Classical.choose_spec (hidx₂_ex t)).1
  have hidx₁_mono : StrictMono idx₁ := fun t₁ t₂ ht ↦ hmono₁.lt_iff_lt.mp (by
    change key (w₁.getVert (idx₁ t₁).val) < key (w₁.getVert (idx₁ t₂).val)
    rw [hidx₁_vert, hidx₁_vert, hs_key, hs_key]; exact emb.strictMono ht)
  have hidx₂_mono : StrictMono idx₂ := fun t₁ t₂ ht ↦ hmono₂.lt_iff_lt.mp (by
    change key (w₂.getVert (idx₂ t₁).val) < key (w₂.getVert (idx₂ t₂).val)
    rw [hidx₂_vert, hidx₂_vert, hs_key, hs_key]; exact emb.strictMono ht)
  have hs0 : s ⟨0, hm⟩ = u := by
    obtain ⟨tu, htu⟩ := hs_surj u huS
    have hidtu : idx₁ tu = ⟨0, by have := γ₁.three_le_length; omega⟩ :=
      (hidx₁_ex tu).unique (hidx₁_vert tu) (by rw [Walk.getVert_zero, htu])
    have h0 :=
      Fin.le_def.mp (hidx₁_mono.monotone (show (⟨0, hm⟩ : Fin m) ≤ tu from Nat.zero_le _))
    rw [hidtu] at h0
    rw [← hidx₁_vert ⟨0, hm⟩,
      show idx₁ ⟨0, hm⟩ = ⟨0, by have := γ₁.three_le_length; omega⟩ from
        Fin.ext (Nat.eq_zero_of_le_zero h0),
      Walk.getVert_zero]
  have hidx₁_0 : idx₁ ⟨0, hm⟩ = ⟨0, by have := γ₁.three_le_length; omega⟩ :=
    (hidx₁_ex ⟨0, hm⟩).unique (hidx₁_vert _) (by rw [Walk.getVert_zero, hs0])
  have hidx₂_0 : idx₂ ⟨0, hm⟩ = ⟨0, by have := γ₂.three_le_length; omega⟩ :=
    (hidx₂_ex ⟨0, hm⟩).unique (hidx₂_vert _) (by rw [Walk.getVert_zero, hs0])
  let seg₁ := cycleSeg hw₁ hγ₁w hm s idx₁ hidx₁_mono hidx₁_vert hs0
  let seg₂ := cycleSeg hw₂ hγ₂w hm s idx₂ hidx₂_mono hidx₂_vert hs0
  obtain ⟨hseg₁_len, hseg₁_pos, hseg₁_path, hseg₁_disj, hseg₁_cover⟩ :=
    cycleSeg_props hw₁ hγ₁w hm2 s idx₁ hidx₁_mono hidx₁_vert hs0 (congrArg Fin.val hidx₁_0)
  obtain ⟨hseg₂_len, hseg₂_pos, hseg₂_path, hseg₂_disj, hseg₂_cover⟩ :=
    cycleSeg_props hw₂ hγ₂w hm2 s idx₂ hidx₂_mono hidx₂_vert hs0 (congrArg Fin.val hidx₂_0)
  let ph3 : Fin m → Bool := fun t ↦ decide (rectPhase d (distanceEmbedding G u v (s t)) = 3)
  have hphase : ∀ t : Fin m, (ph3 t = true ↔ γ₁.length + 2 * d ≤ 2 * (idx₁ t).val) ∧
      (ph3 t = true ↔ γ₂.length + 2 * d ≤ 2 * (idx₂ t).val) ∧
      ((idx₂ t).val = if ph3 t then (idx₁ t).val + (γ₂.length - γ₁.length) else (idx₁ t).val) :=
    fun t ↦ phase_shift_index_eq hγ₁rel hγ₂rel hγ₁γ₂_len hv₁ hv₂ huv hd2 hw₁ hw₂
      hγ₁w hγ₂w hmono₁ hmono₂ (hidx₁_vert t) (hidx₂_vert t)
  have hph3_0 : ph3 ⟨0, hm⟩ = false := by
    have h0 : (idx₁ ⟨0, hm⟩).val = 0 := congrArg Fin.val hidx₁_0
    have := γ₁.three_le_length; exact Bool.eq_false_iff.mpr (mt (hphase ⟨0, hm⟩).1.mp (by omega))
  have hph3_mono : ∀ {t₁ t₂ : Fin m}, t₁ ≤ t₂ → ph3 t₁ = true → ph3 t₂ = true := fun hle h1 ↦
    (hphase _).1.mpr (by
      have := (hphase _).1.mp h1; have := Fin.le_def.mp (hidx₁_mono.monotone hle); omega)
  let ph3Set := Finset.univ.filter (fun t ↦ ph3 t = true)
  let t_jump : Fin m :=
    if hne : ph3Set.Nonempty then ⟨(ph3Set.min' hne).val - 1, by omega⟩
    else ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hph3_jump : ph3 t_jump = false := by
    by_cases hne_set : ph3Set.Nonempty <;> by_contra hnot
    · have hmt := Fin.le_def.mp
        (Finset.min'_le ph3Set t_jump
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hnot⟩))
      have ht₁_mem := (Finset.mem_filter.mp (Finset.min'_mem ph3Set hne_set)).2
      have : 0 < (ph3Set.min' hne_set).val := Nat.pos_of_ne_zero fun h0 ↦
        Bool.false_ne_true
          (hph3_0 ▸ (Fin.ext h0 : ph3Set.min' hne_set = ⟨0, hm⟩) ▸ ht₁_mem)
      dsimp only [t_jump] at hmt; simp only [hne_set, ↓reduceDIte] at hmt; omega
    · exact hne_set ⟨t_jump, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hnot⟩⟩
  have hjump_ne : ∀ t : Fin m, t ≠ t_jump → (seg₁ t).length = (seg₂ t).length := fun t hne ↦ by
    rw [hseg₁_len, hseg₂_len]; have ht_eq := (hphase t).2.2
    by_cases hlt : t.val + 1 < m
    · rw [cycleEndIdx_of_lt _ _ hlt, cycleEndIdx_of_lt _ _ hlt]
      let t' : Fin m := ⟨t.val + 1, hlt⟩
      have ht'_eq := (hphase t').2.2
      have hsame : ph3 t = ph3 t' := by
        cases hpf : ph3 t
        · cases hp't : ph3 t'
          · rfl
          · exfalso; apply hne
            have hne_set : ph3Set.Nonempty :=
              ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp't⟩⟩
            have hle := Fin.le_def.mp
              (Finset.min'_le ph3Set t'
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp't⟩))
            have hlt' : t.val < (ph3Set.min' hne_set).val := Fin.lt_def.mp (by
              by_contra hge; exact Bool.false_ne_true (hpf ▸ hph3_mono (not_lt.mp hge)
                (Finset.mem_filter.mp (Finset.min'_mem ph3Set hne_set)).2))
            have htj : t_jump.val = (ph3Set.min' hne_set).val - 1 := by
              dsimp only [t_jump]; simp only [hne_set, ↓reduceDIte]
            dsimp only [t'] at hle; exact Fin.ext (by rw [htj]; omega)
        · exact (hph3_mono (Fin.le_def.mpr (by change t.val ≤ t.val + 1; omega)) hpf).symm
      have := hidx₁_mono (show t < t' from Fin.lt_def.mpr (by dsimp [t']; omega))
      change (idx₁ t').val - (idx₁ t).val = (idx₂ t').val - (idx₂ t).val
      rw [ht'_eq, ht_eq, ← hsame]; cases ph3 t <;> simp [↓reduceIte]; omega
    · rw [cycleEndIdx_of_not_lt _ _ hlt, cycleEndIdx_of_not_lt _ _ hlt]
      by_cases hne_set : ph3Set.Nonempty
      · have hpt := hph3_mono (Fin.le_def.mpr (show (ph3Set.min' hne_set).val ≤ t.val from by
            have := (ph3Set.min' hne_set).isLt; have := t.isLt; omega))
          (Finset.mem_filter.mp (Finset.min'_mem ph3Set hne_set)).2
        rw [ht_eq, hpt]; simp only [↓reduceIte]; have := (idx₁ t).isLt.le; omega
      · exact absurd (Fin.ext (by
          dsimp only [t_jump]; simp only [hne_set, ↓reduceDIte]; have := t.isLt; omega)) hne
  have hjump_eq : (seg₂ t_jump).length = (seg₁ t_jump).length + γ₂.length - γ₁.length := by
    rw [hseg₁_len, hseg₂_len]
    have ht_eq : (idx₂ t_jump).val = (idx₁ t_jump).val := by
      have h := (hphase t_jump).2.2; rw [hph3_jump] at h; simpa using h
    by_cases hne_set : ph3Set.Nonempty
    · let t₁ := ph3Set.min' hne_set
      have ht₁_mem : ph3 t₁ = true :=
        (Finset.mem_filter.mp (Finset.min'_mem ph3Set hne_set)).2
      have : 0 < t₁.val := Nat.pos_of_ne_zero fun h0 ↦
        Bool.false_ne_true (hph3_0 ▸ (Fin.ext h0 : t₁ = ⟨0, hm⟩) ▸ ht₁_mem)
      have hjval : t_jump.val = t₁.val - 1 := by
        dsimp only [t_jump]; simp only [hne_set, ↓reduceDIte]; rfl
      have hj_lt : t_jump.val + 1 < m := by have := t₁.isLt; omega
      have hj_next : (⟨t_jump.val + 1, hj_lt⟩ : Fin m) = t₁ :=
        Fin.ext (by change t_jump.val + 1 = t₁.val; omega)
      have he1 : cycleEndIdx m γ₁.length idx₁ t_jump = (idx₁ t₁).val := by
        rw [cycleEndIdx_of_lt _ _ hj_lt, hj_next]
      have he2 : cycleEndIdx m γ₂.length idx₂ t_jump = (idx₂ t₁).val := by
        rw [cycleEndIdx_of_lt _ _ hj_lt, hj_next]
      have ht₁_eq : (idx₂ t₁).val = (idx₁ t₁).val + (γ₂.length - γ₁.length) := by
        have h := (hphase t₁).2.2; rw [ht₁_mem] at h; simpa using h
      have hle := (cycleEndIdx_bounds idx₁ hidx₁_mono t_jump).1.le; rw [he1] at hle
      rw [he1, he2, ht_eq, ht₁_eq]; omega
    · have : t_jump.val = m - 1 := by dsimp only [t_jump]; simp only [hne_set, ↓reduceDIte]
      have hnot_lt : ¬ t_jump.val + 1 < m := by omega
      have he1 : cycleEndIdx m γ₁.length idx₁ t_jump = γ₁.length :=
        cycleEndIdx_of_not_lt _ _ hnot_lt
      have he2 : cycleEndIdx m γ₂.length idx₂ t_jump = γ₂.length :=
        cycleEndIdx_of_not_lt _ _ hnot_lt
      have hle := (cycleEndIdx_bounds idx₁ hidx₁_mono t_jump).1.le; rw [he1] at hle
      rw [he1, he2, ht_eq]; omega
  let Gaps :=
    Finset.univ.filter (fun t : Fin m ↦ !decide ((seg₁ t).length = 1 ∧ (seg₂ t).length = 1))
  have hGaps_ne : Gaps.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ t : Fin m, seg₁ t = seg₂ t := fun t ↦ by
      have hnot : t ∉ Gaps := hemp ▸ Finset.notMem_empty t
      simp only [Gaps, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        Bool.not_eq_false] at hnot
      exact walk_length_one_eq
        (decide_eq_true_eq.mp hnot).1 (decide_eq_true_eq.mp hnot).2
    have hsame_e : γ₁.edges = γ₂.edges := by
      ext e; rw [← hγ₁w, ← hγ₂w, SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff,
        hseg₁_cover, hseg₂_cover]
      exact exists_congr fun t ↦ by change e ∈ (seg₁ t).edges ↔ e ∈ (seg₂ t).edges; rw [hall t]
    exact hCne (congrArg SimpleCycle.toCycleSpace (SimpleCycle.ext hsame_e))
  let k := Gaps.card; have hk : 0 < k := hGaps_ne.card_pos
  let gap := Gaps.orderEmbOfFin (rfl : Gaps.card = k); let b : Fin k → V := fun i ↦ s (gap i)
  let pStart : Fin k → Fin m := fun i ↦ cycNext hm (gap (cycPrev hk i))
  let a : Fin k → V := fun i ↦ s (pStart i)
  let pLen : Fin k → ℕ := fun i ↦ ((gap i).val + m - (pStart i).val) % m
  have hpEnd :
      ∀ i : Fin k, (⟨((pStart i).val + pLen i) % m, Nat.mod_lt _ hm⟩ : Fin m) = gap i :=
    fun i ↦ Fin.ext (by
      change ((pStart i).val + ((gap i).val + m - (pStart i).val) % m) % m = (gap i).val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have := (pStart i).isLt; have hgl := (gap i).isLt
      rw [show (pStart i).val + ((gap i).val + m - (pStart i).val) = (gap i).val + m from
          by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hgl])
  let P : ∀ i : Fin k, G.Walk (a i) (b i) := fun i ↦
    (segChain hm s seg₁ (pStart i) (pLen i)).copy rfl (congrArg s (hpEnd i))
  obtain ⟨hstep_notMem, hstep_inj, hstep_cover⟩ := cycGap_partition hk hm Gaps (rfl : Gaps.card = k)
  have hpart : ∀ t : Fin m, (∃ i : Fin k, gap i = t) ∨
      (∃ i : Fin k, ∃ j < pLen i, (⟨((pStart i).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = t) :=
    fun t ↦ by
      by_cases ht : t ∈ Gaps
      · exact Or.inl (Set.mem_range.mp ((Finset.range_orderEmbOfFin Gaps rfl).symm ▸ ht))
      · exact Or.inr (hstep_cover t ht)
  have hstep_ne_gap : ∀ (i₁ i₂ : Fin k) (j : ℕ), j < pLen i₁ →
      (⟨((pStart i₁).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ gap i₂ :=
    fun i₁ i₂ j hj heq ↦ hstep_notMem i₁ hj (heq ▸ Finset.orderEmbOfFin_mem Gaps rfl i₂)
  have hP_eq_seg₂ : ∀ i : Fin k,
      P i = (segChain hm s seg₂ (pStart i) (pLen i)).copy rfl (congrArg s (hpEnd i)) :=
    fun i ↦ by
      dsimp only [P]; congr 1
      refine segChain_congr hm s seg₁ seg₂ (pStart i) (pLen i) fun j hj ↦ ?_
      have hnot := hstep_notMem i hj
      simp only [Gaps, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        Bool.not_eq_false] at hnot
      exact walk_length_one_eq (decide_eq_true_eq.mp hnot).1 (decide_eq_true_eq.mp hnot).2
  have ha_next : ∀ i : Fin k, s (cycNext hm (gap i)) = a (cycNext hk i) := fun i ↦ by
    dsimp only [a, pStart]; rw [cycPrev_cycNext]
  let Q₁ : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i)) :=
    fun i ↦ (seg₁ (gap i)).copy rfl (ha_next i)
  let Q₂ : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i)) :=
    fun i ↦ (seg₂ (gap i)).copy rfl (ha_next i)
  let stepPairs :=
    fun (i : Fin k) (j : ℕ) ↦ (⟨((pStart i).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m)
  have hP_path : ∀ i : Fin k, (P i).IsPath := fun i ↦ by
    rw [Walk.isPath_def, ← List.cons_head_tail (P i).support_ne_nil, List.nodup_cons]
    refine ⟨fun ha ↦ ?_, ?_⟩
    · rw [Walk.head_support (P i)] at ha; dsimp only [P] at ha
      rw [Walk.support_copy, support_tail_segChain, List.mem_flatMap] at ha
      obtain ⟨j, hj, hmem⟩ := ha; have hjm := List.mem_range.mp hj
      have hps : a i = s (pStart i) := rfl; rw [hps] at hmem
      have hvt :=
        cycleSeg_vert_mem_tail hw₁ hγ₁w hm s hs_inj idx₁ hidx₁_mono hidx₁_vert hs0 hmem
      have hv := congrArg Fin.val hvt.symm
      change (pStart i).val = (((pStart i).val + j) % m + 1) % m at hv
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc] at hv
      have hsub := congrArg (fun x ↦ (x + (m - (pStart i).val)) % m) hv
      have hps_lt := (pStart i).isLt; have hlt_m : pLen i < m := Nat.mod_lt _ hm
      rw [Nat.mod_add_mod, add_comm ((pStart i).val) (j + 1), add_assoc,
        show (pStart i).val + (m - (pStart i).val) = m from by omega,
        Nat.mod_self, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsub; omega
    · dsimp only [P]; rw [Walk.support_copy, support_tail_segChain, List.nodup_flatMap]
      refine ⟨fun _ _ ↦ (hseg₁_path _).support_nodup.tail,
        List.nodup_range.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_⟩
      have hp1 : stepPairs i j₁ ≠ stepPairs i j₂ := fun heq ↦
        hne (hstep_inj (List.mem_range.mp hj₁) (List.mem_range.mp hj₂) heq).2
      exact (lt_or_gt_of_ne hp1).elim
        (fun h ↦ (hseg₁_disj h).2) (fun h ↦ (hseg₁_disj h).2.symm)
  obtain ⟨hw₁', hw₁'_ed⟩ := stitched_seg_isCycle_and_edges hk hm s gap pStart pLen a b
    (fun _ ↦ rfl) (fun _ ↦ rfl) P hP_path seg₁ hseg₁_pos hseg₁_path hseg₁_disj hpEnd
    (fun _ ↦ rfl) Q₁ (fun i ↦ ⟨rfl, ha_next i, rfl⟩) hstep_ne_gap hstep_inj hpart
  obtain ⟨hw₂', hw₂'_ed⟩ := stitched_seg_isCycle_and_edges hk hm s gap pStart pLen a b
    (fun _ ↦ rfl) (fun _ ↦ rfl) P hP_path seg₂ hseg₂_pos hseg₂_path hseg₂_disj hpEnd
    hP_eq_seg₂ Q₂ (fun i ↦ ⟨rfl, ha_next i, rfl⟩) hstep_ne_gap hstep_inj hpart
  have hγ₁' : SimpleCycle.ofWalk (stitchWalk hk P Q₁) hw₁' = γ₁ := by
    rw [← hγ₁w]; apply SimpleCycle.ext; ext e
    rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff, hw₁'_ed, hseg₁_cover]
  have hγ₂' : SimpleCycle.ofWalk (stitchWalk hk P Q₂) hw₂' = γ₂ := by
    rw [← hγ₂w]; apply SimpleCycle.ext; ext e
    rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff, hw₂'_ed, hseg₂_cover]
  have hsh_edge : ∀ e : Sym2 V, e ∈ (stitchWalk hk P Q₁).edges →
      e ∈ (stitchWalk hk P Q₂).edges → ∃ i : Fin k, e ∈ (P i).edges := fun e he1 he2 ↦ by
    have he₁_cyc : e ∈ γ₁.edges := by
      rw [← hγ₁w, SimpleCycle.mem_edges_ofWalk_iff, hseg₁_cover]; exact (hw₁'_ed e).mp he1
    have he₂_cyc : e ∈ γ₂.edges := by
      rw [← hγ₂w, SimpleCycle.mem_edges_ofWalk_iff, hseg₂_cover]; exact (hw₂'_ed e).mp he2
    obtain ⟨t₁, ht₁⟩ := (hw₁'_ed e).mp he1; obtain ⟨t₂, ht₂⟩ := (hw₂'_ed e).mp he2
    have hend : ∀ x ∈ e, ∃ tx : Fin m, s tx = x := fun x hx ↦ hs_surj x
      ((mem_cycleVerts_inter_iff_edges x).mpr ⟨⟨e, he₁_cyc, hx⟩, ⟨e, he₂_cyc, hx⟩⟩)
    obtain ⟨h1len, he1_eq⟩ :=
      cycleSeg_edge_eq_step hw₁ hγ₁w hm s idx₁ hidx₁_mono hidx₁_vert hs0 ht₁ hend
    obtain ⟨h2len, he2_eq⟩ :=
      cycleSeg_edge_eq_step hw₂ hγ₂w hm s idx₂ hidx₂_mono hidx₂_vert hs0 ht₂ hend
    have hteq : t₁ = t₂ := by
      rcases Sym2.eq_iff.mp (he1_eq.symm.trans he2_eq) with ⟨hl, _⟩ | ⟨hl, hr⟩
      · exact hs_inj hl
      · exfalso; have h12 := hs_inj hl; have h21 := hs_inj hr
        by_cases hm2' : m = 2
        · have ht₁_ne_t₂ : t₁ ≠ t₂ := fun h ↦ cycNext_ne_self hm hm2 t₁ (h21.trans h.symm)
          obtain ⟨tv, htv⟩ := hs_surj v hvS
          have htv_val : tv.val = 1 := by
            have := tv.isLt
            have : tv.val ≠ 0 :=
              fun h ↦ huv (by have htv0 : tv = ⟨0, hm⟩ := Fin.ext h; rw [← hs0, ← htv0, htv])
            omega
          obtain ⟨hkv₁, _, hdv_lt₁⟩ :=
            cycleWalk_kv_eq_dist hγ₁rel hv₁ huv hd2 hw₁ hγ₁w hmono₁
          obtain ⟨hkv₂, _, hdv_lt₂⟩ :=
            cycleWalk_kv_eq_dist hγ₂rel hv₂ huv (by omega) hw₂ hγ₂w hmono₂
          have htv_idx₁ : (idx₁ tv).val = d := congrArg Fin.val ((hidx₁_ex tv).unique
            (hidx₁_vert tv)
            (show w₁.getVert (⟨d, hdv_lt₁⟩ : Fin γ₁.length).val = s tv from hkv₁.trans htv.symm))
          have htv_idx₂ : (idx₂ tv).val = d := congrArg Fin.val ((hidx₂_ex tv).unique
            (hidx₂_vert tv)
            (show w₂.getVert (⟨d, hdv_lt₂⟩ : Fin γ₂.length).val = s tv from hkv₂.trans htv.symm))
          have hnot1 : ¬ tv.val + 1 < m := by omega
          have hlen₁_tv : (seg₁ tv).length = γ₁.length - d := by
            rw [hseg₁_len tv, cycleEndIdx_of_not_lt _ _ hnot1, htv_idx₁]
          have hlen₂_tv : (seg₂ tv).length = γ₂.length - d := by
            rw [hseg₂_len tv, cycleEndIdx_of_not_lt _ _ hnot1, htv_idx₂]
          by_cases h1_tv : t₁ = tv
          · rw [h1_tv, hlen₁_tv] at h1len; omega
          · have ht₂_eq : t₂ = tv := Fin.ext (by
              have := t₁.isLt; have := t₂.isLt
              have : t₁.val ≠ 1 := fun h ↦ h1_tv (Fin.ext (by omega))
              have : t₁.val ≠ t₂.val := fun h ↦ ht₁_ne_t₂ (Fin.ext h); omega)
            rw [ht₂_eq, hlen₂_tv] at h2len; omega
        · have hv :=
            congrArg Fin.val (show cycNext hm (cycNext hm t₁) = t₁ from by rw [h21, ← h12])
          change ((t₁.val + 1) % m + 1) % m = t₁.val at hv
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv; by_cases hlt : t₁.val + 2 < m
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
            omega
    subst hteq
    have hnot_gap : t₁ ∉ Gaps := by
      simp only [Gaps, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        Bool.not_eq_false]; exact decide_eq_true ⟨h1len, h2len⟩
    obtain ⟨i, j, hj, rfl⟩ := hstep_cover t₁ hnot_gap
    refine ⟨i, ?_⟩
    change e ∈ ((segChain hm s seg₁ (pStart i) (pLen i)).copy rfl (congrArg s (hpEnd i))).edges
    rw [Walk.edges_copy, mem_edges_segChain_iff]; exact ⟨j, hj, ht₁⟩
  have hsh_vert : ∀ x : V, x ∈ (stitchWalk hk P Q₁).support →
      x ∈ (stitchWalk hk P Q₂).support → ∃ i : Fin k, x ∈ (P i).support := fun x hx1 hx2 ↦ by
    have hxS : x ∈ S := (mem_cycleVerts_inter_iff_edges x).mpr
      ⟨by obtain ⟨e, he, hxe⟩ := exists_mem_edges_of_mem_support hw₁'.not_nil hx1
          exact ⟨e, by rwa [← hγ₁w, SimpleCycle.mem_edges_ofWalk_iff, hseg₁_cover, ← hw₁'_ed],
            hxe⟩,
       by obtain ⟨e, he, hxe⟩ := exists_mem_edges_of_mem_support hw₂'.not_nil hx2
          exact ⟨e, by rwa [← hγ₂w, SimpleCycle.mem_edges_ofWalk_iff, hseg₂_cover, ← hw₂'_ed],
            hxe⟩⟩
    obtain ⟨t, rfl⟩ := hs_surj x hxS
    rcases hpart t with ⟨i, rfl⟩ | ⟨i, j, hj, rfl⟩
    · exact ⟨i, (P i).end_mem_support⟩
    · refine ⟨i, ?_⟩
      change s (stepPairs i j) ∈
        ((segChain hm s seg₁ (pStart i) (pLen i)).copy rfl (congrArg s (hpEnd i))).support
      rw [Walk.support_copy]
      exact mem_support_segChain_of_le hm s seg₁ (pStart i) (pLen i) j hj.le
  let d₀ : CycleIntersectionDecomp G γ₁ γ₂ :=
    { k := k, hk := hk, a := a, b := b, P := P, Q₁ := Q₁, Q₂ := Q₂
      w₁ := stitchWalk hk P Q₁, w₂ := stitchWalk hk P Q₂
      hw₁ := hw₁', hw₂ := hw₂', hγ₁ := hγ₁', hγ₂ := hγ₂', w₁_eq := rfl, w₂_eq := rfl,
      P_isPath := hP_path
      Q₁_pos := fun i ↦ by rw [Walk.length_copy]; exact hseg₁_pos _
      Q₂_pos := fun i ↦ by rw [Walk.length_copy]; exact hseg₂_pos _
      Q₁_isPath := fun _ i ↦ by rw [Walk.isPath_copy]; exact hseg₁_path _
      Q₂_isPath := fun _ i ↦ by rw [Walk.isPath_copy]; exact hseg₂_path _
      shared_vert := hsh_vert, shared_edge := hsh_edge }
  have hbne : ∀ i : Fin d₀.k, d₀.b i ≠ d₀.a (cycNext d₀.hk i) := fun i heq ↦ by
    have h1 : d₀.b i = s (gap i) := rfl
    have h2 : d₀.a (cycNext d₀.hk i) = s (cycNext hm (gap i)) := by
      dsimp only [d₀, a, pStart]; rw [cycPrev_cycNext]
    rw [h1, h2] at heq; exact cycNext_ne_self hm hm2 (gap i) (hs_inj heq).symm
  have hQ₁_len : ∀ i : Fin d₀.k, (d₀.Q₁ i).length = (seg₁ (gap i)).length :=
    fun i ↦ Walk.length_copy (seg₁ (gap i)) rfl (ha_next i)
  have hQ₂_len : ∀ i : Fin d₀.k, (d₀.Q₂ i).length = (seg₂ (gap i)).length :=
    fun i ↦ Walk.length_copy (seg₂ (gap i)) rfl (ha_next i)
  by_cases hlt_cyc : γ₁.length < γ₂.length
  · have htjump_gap : t_jump ∈ Gaps := by
      simp only [Gaps, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
      apply decide_eq_false; rintro ⟨h1, h2⟩; have := hseg₁_pos t_jump; omega
    obtain ⟨i₀, hi₀⟩ : t_jump ∈ Set.range gap := by
      rw [Finset.range_orderEmbOfFin]; exact htjump_gap
    have hi₀_ne : ∀ i : Fin d₀.k, i ≠ i₀ → (d₀.Q₁ i).length = (d₀.Q₂ i).length :=
      fun i hi ↦ by
        rw [hQ₁_len, hQ₂_len]
        exact hjump_ne (gap i) (fun h ↦ hi (gap.injective (h.trans hi₀.symm)))
    have hi₀_eq : (d₀.Q₂ i₀).length = (d₀.Q₁ i₀).length + γ₂.length - γ₁.length := by
      rw [hQ₁_len, hQ₂_len, hi₀, hjump_eq]
    have hce_pair := decomp_cycleLength_add_ce d₀ i₀ (hbne i₀)
    have hce_ge : γ₂.length ≤ (SimpleCycle.ofWalk ((d₀.Q₁ i₀).append (d₀.Q₂ i₀).reverse)
        (d₀.Q_union_isCycle i₀ (hbne i₀))).length := by
      by_contra hlt_ce
      exact shorter_exchange_contradiction hγ₂rel (by omega) (not_le.mp hlt_ce)
    exact ⟨d₀, i₀, hi₀_ne, hi₀_eq, by omega, by omega⟩
  · have heq_cyc : γ₁.length = γ₂.length := le_antisymm hγ₁γ₂_len (not_lt.mp hlt_cyc)
    have hall_eq : ∀ i : Fin d₀.k, (d₀.Q₁ i).length = (d₀.Q₂ i).length := fun i ↦ by
      rw [hQ₁_len, hQ₂_len]; by_cases h : gap i = t_jump
      · rw [h, hjump_eq, heq_cyc]; omega
      · exact hjump_ne (gap i) h
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin d₀.k ↦ (d₀.Q₁ i).length) ⟨⟨0, d₀.hk⟩, Finset.mem_univ _⟩
    have hi₀_ge : γ₁.length ≤ 2 * (d₀.Q₁ i₀).length := by
      by_contra hlt_all
      let ce : Fin d₀.k → SimpleCycle G := fun i ↦
        SimpleCycle.ofWalk ((d₀.Q₁ i).append (d₀.Q₂ i).reverse) (d₀.Q_union_isCycle i (hbne i))
      have hinj_ce : Function.Injective (fun i : Fin d₀.k ↦ (ce i).toCycleSpace) := by
        intro i j hij; by_contra hne
        have heq_ed : (ce i).edges = (ce j).edges := by
          simpa [cycleEdges_simpleCycle] using congrArg cycleEdges hij
        obtain ⟨e, he⟩ :=
          List.exists_mem_of_length_pos (by rw [Walk.length_edges]; exact d₀.Q₁_pos i)
        have hej : e ∈ (ce j).edges := heq_ed ▸ by
          dsimp only [ce]; rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append]
          exact Or.inl he
        dsimp only [ce] at hej
        rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append,
          Walk.edges_reverse, List.mem_reverse] at hej
        exact hej.elim (d₀.Q₁_edges_disjoint hne he) (d₀.Q₁_Q₂_edges_disjoint i j he)
      have hsli : ShortLoopInterchangeable G γ₁.toCycleSpace γ₂.toCycleSpace := by
        rw [shortLoopInterchangeable_def]
        refine ⟨hγ₁rel, hγ₂rel, by rw [cycleLength_simpleCycle, cycleLength_simpleCycle, heq_cyc],
          Finset.univ.image (fun i ↦ (ce i).toCycleSpace), fun C hC ↦ ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
          have := hi₀_max i (Finset.mem_univ _)
          rw [cycleLength_simpleCycle, cycleLength_simpleCycle, SimpleCycle.length_ofWalk,
            Walk.length_append, Walk.length_reverse, ← hall_eq i]; omega
        · rw [Finset.sum_image (fun i _ j _ h ↦ hinj_ce h)]; exact decomp_ce_sum_eq d₀ hbne
      have hcard := Finset.card_le_one.mp (card_inter_sliClass_le_one hM γ₁.toCycleSpace)
      exact hCne (hcard γ₁.toCycleSpace
        (Finset.mem_inter.mpr ⟨hC₁, mem_sliClass_iff.mpr
          ⟨hγ₁rel, shortLoopInterchangeable_refl hγ₁rel⟩⟩)
        γ₂.toCycleSpace
        (Finset.mem_inter.mpr ⟨hC₂, mem_sliClass_iff.mpr ⟨hγ₂rel, hsli⟩⟩))
    exact ⟨d₀, i₀, fun i _ ↦ hall_eq i, by rw [← hall_eq i₀, heq_cyc]; omega, hi₀_ge,
      by rw [← hall_eq i₀, ← heq_cyc]; exact hi₀_ge⟩

end CaseConstructions

/-- **Sharp pairwise MCB cycle intersection structure (`Thm:MCB_Intersect`, Appendix B.2)**:
for any two distinct cycles `C₁ ≠ C₂` in an MCB `M` (`cycleLength C₁ ≤ cycleLength C₂`) and
sharing at least one vertex, there exist simple-cycle representatives `γ₁, γ₂` and a cyclic
decomposition `d : CycleIntersectionDecomp G γ₁ γ₂` satisfying:
- `(d.Q₁ i).length = (d.Q₂ i).length` for all `i < k - 1`,
- `(d.Q₂ (k - 1)).length = (d.Q₁ (k - 1)).length + γ₂.length - γ₁.length`,
- `γ₁.length ≤ 2 * (d.Q₁ (k - 1)).length` and `γ₂.length ≤ 2 * (d.Q₂ (k - 1)).length`,
- and either we are in the antipodal two-vertex degenerate case (`k = 2`, `P 0 = nil`,
  `P 1 = nil`, `2 * |Q₁ 0| = 2 * |Q₂ 0| = |γ₁|`), or `2 * (d.Q₁ i).length < γ₁.length` strictly
  for every `i < k - 1`. -/
theorem mcb_intersect_format_strict {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) {C₁ C₂ : G.cycleSpace}
    (hC₁ : C₁ ∈ M) (hC₂ : C₂ ∈ M) (hCne : C₁ ≠ C₂) (hlen : cycleLength C₁ ≤ cycleLength C₂)
    (hshare : (cycleVerts C₁ ∩ cycleVerts C₂).Nonempty) :
    ∃ (γ₁ γ₂ : SimpleCycle G) (d : CycleIntersectionDecomp G γ₁ γ₂),
      γ₁.toCycleSpace = C₁ ∧ γ₂.toCycleSpace = C₂ ∧
      (∀ i : Fin d.k, i.val + 1 < d.k →
        (d.Q₁ i).length = (d.Q₂ i).length ∧ 2 * (d.Q₁ i).length ≤ γ₁.length) ∧
      (d.Q₂ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length =
        (d.Q₁ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length + γ₂.length - γ₁.length ∧
      γ₁.length ≤ 2 * (d.Q₁ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length ∧
      γ₂.length ≤ 2 * (d.Q₂ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length ∧
      ((∃ hk2 : d.k = 2, (d.P ⟨0, d.hk⟩).length = 0 ∧
        (d.P ⟨1, hk2.symm ▸ Nat.one_lt_two⟩).length = 0 ∧
        2 * (d.Q₁ ⟨0, d.hk⟩).length = γ₁.length ∧ 2 * (d.Q₂ ⟨0, d.hk⟩).length = γ₁.length) ∨
        ∀ i : Fin d.k, i.val + 1 < d.k → 2 * (d.Q₁ i).length < γ₁.length) := by
  obtain ⟨γ₁, hγ₁⟩ := hM.exists_simpleCycle hC₁; obtain ⟨γ₂, hγ₂⟩ := hM.exists_simpleCycle hC₂
  have hγ₁γ₂_len : γ₁.length ≤ γ₂.length := by
    rwa [← cycleLength_simpleCycle γ₁, ← cycleLength_simpleCycle γ₂, hγ₁, hγ₂]
  have hγ₁rel : γ₁.toCycleSpace ∈ RelevantCycles G :=
    mem_relevantCycles_iff.mpr ⟨M, hM, hγ₁.symm ▸ hC₁⟩
  have hγ₂rel : γ₂.toCycleSpace ∈ RelevantCycles G :=
    mem_relevantCycles_iff.mpr ⟨M, hM, hγ₂.symm ▸ hC₂⟩
  set S := cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace
  have hS_ne : S.Nonempty := by dsimp only [S]; rwa [hγ₁, hγ₂]
  by_cases hcard1 : S.card = 1
  · obtain ⟨d, h1, h2, h3, h4, h5⟩ := mcb_intersect_case1 hγ₁γ₂_len hcard1
    exact ⟨γ₁, γ₂, d, hγ₁, hγ₂, h1, h2, h3, h4, h5⟩
  · by_cases hcase2 : S.card = 2 ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ 2 * G.dist u v < γ₁.length
    · obtain ⟨d, h1, h2, h3, h4, h5⟩ :=
        mcb_intersect_case2 hγ₁rel hγ₂rel hγ₁γ₂_len hcase2.1 hcase2.2
      exact ⟨γ₁, γ₂, d, hγ₁, hγ₂, h1, h2, h3, h4, h5⟩
    · obtain ⟨u, huS, v, hvS, huv, hd2⟩ := mcb_intersect_case3_exists_pair hS_ne hcard1 hcase2
      obtain ⟨d₀, i₀, hne_len, hi₀_eq, hq1_ge, hq2_ge⟩ :=
        mcb_intersect_case3_decomp hM hC₁ hC₂ hCne hγ₁ hγ₂ hγ₁γ₂_len
          (by rwa [← hγ₁, ← hγ₂]) (by rwa [← hγ₁, ← hγ₂]) huv hd2
      let r := cycNext d₀.hk i₀; let d := d₀.shift r
      have hr_last : shiftFin d₀.hk r ⟨d₀.k - 1, Nat.sub_lt d₀.hk Nat.zero_lt_one⟩ = i₀ :=
        Fin.ext (by
          change ((d₀.k - 1) + (i₀.val + 1) % d₀.k) % d₀.k = i₀.val
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show (d₀.k - 1) + (i₀.val + 1) = d₀.k + i₀.val from by have := d₀.hk; omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt i₀.isLt])
      have hQ₁_sh :
          ∀ i : Fin d₀.k, (d.Q₁ i).length = (d₀.Q₁ (shiftFin d₀.hk r i)).length :=
        fun i ↦ d₀.shift_Q₁_length r i
      have hQ₂_sh :
          ∀ i : Fin d₀.k, (d.Q₂ i).length = (d₀.Q₂ (shiftFin d₀.hk r i)).length :=
        fun i ↦ d₀.shift_Q₂_length r i
      have hlast_Q₁ : (d.Q₁ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length =
          (d₀.Q₁ i₀).length := (hQ₁_sh _).trans (congrArg (fun j ↦ (d₀.Q₁ j).length) hr_last)
      have hlast_Q₂ : (d.Q₂ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length =
          (d₀.Q₂ i₀).length := (hQ₂_sh _).trans (congrArg (fun j ↦ (d₀.Q₂ j).length) hr_last)
      have heq_pairs : ∀ i : Fin d.k, i.val + 1 < d.k → (d.Q₁ i).length = (d.Q₂ i).length :=
        fun i hi ↦ by
          rw [hQ₁_sh i, hQ₂_sh i]; refine hne_len _ fun heq ↦ ?_
          have :=
            congrArg Fin.val (shiftFin_injective d₀.hk r (heq.trans hr_last.symm))
          change i.val = d₀.k - 1 at this; change i.val + 1 < d₀.k at hi; omega
      have hstrict : ∀ i : Fin d.k, i.val + 1 < d.k → 2 * (d.Q₁ i).length < γ₁.length := by
        intro i hi; by_contra hge
        let last : Fin d.k := ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩
        have hilast : i ≠ last := fun h ↦ by
          have := congrArg Fin.val h; change i.val = d.k - 1 at this
          change i.val + 1 < d.k at hi; omega
        have hsum_l := d.sum_lengths_left
        have hsum_two := Finset.add_le_sum (f := fun j : Fin d.k ↦ (d.Q₁ j).length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ last) hilast
        have hlast_ge : γ₁.length ≤ 2 * (d.Q₁ last).length := by
          change
            γ₁.length ≤ 2 * (d.Q₁ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length
          rw [hlast_Q₁]; exact hq1_ge
        have hqi_ge : γ₁.length ≤ 2 * (d.Q₁ i).length := not_lt.mp hge
        have hPsum_zero : ∑ j : Fin d.k, (d.P j).length = 0 := by omega
        have hk2 : d.k = 2 := by
          by_contra hk2'; have h3k : 3 ≤ d.k := by change i.val + 1 < d.k at hi; omega
          obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin d.k, j ≠ i ∧ j ≠ last := by
            by_cases hi0 : i.val = 0
            · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega⟩
            · exact ⟨⟨0, d.hk⟩, fun h ↦ hi0 (congrArg Fin.val h).symm,
                fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega⟩
          have hadd1 :=
            Finset.add_sum_erase Finset.univ (fun x ↦ (d.Q₁ x).length) (Finset.mem_univ i)
          have hadd2 := Finset.add_sum_erase (Finset.univ.erase i) (fun x ↦ (d.Q₁ x).length)
            (Finset.mem_erase.mpr ⟨hilast.symm, Finset.mem_univ _⟩)
          have hle3 := Finset.single_le_sum (f := fun x : Fin d.k ↦ (d.Q₁ x).length)
            (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩⟩)
          have := d.Q₁_pos j; omega
        have hi0 : i = ⟨0, d.hk⟩ :=
          Fin.ext (by change i.val + 1 < d.k at hi; change i.val = 0; omega)
        have hP_len0 : ∀ j : Fin d.k, (d.P j).length = 0 := fun j ↦ Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hPsum_zero)
        have hS_sub : S ⊆ {d.a ⟨0, d.hk⟩, d.a last} := fun x hx ↦ by
          obtain ⟨j, hj⟩ := d.shared_vert x
            ((d.mem_support_left_iff x).mpr ((mem_cycleVerts_inter_iff_edges x).mp hx).1)
            ((d.mem_support_right_iff x).mpr ((mem_cycleVerts_inter_iff_edges x).mp hx).2)
          obtain ⟨n, hnx, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hj
          have := hP_len0 j; rw [← hnx, show n = 0 from by omega, Walk.getVert_zero]
          by_cases hj0 : j = ⟨0, d.hk⟩
          · rw [hj0]; simp
          · rw [show j = last from Fin.ext (by
              have := j.isLt
              have : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
              change j.val = d.k - 1; omega)]; simp
        have hdist_a : G.dist (d.a ⟨0, d.hk⟩) (d.a last) = (d.Q₁ i).length := by
          have hnx : cycNext d.hk i = last := Fin.ext (by
            change (i.val + 1) % d.k = d.k - 1
            have : i.val = 0 := congrArg Fin.val hi0; rw [this, hk2])
          have hwalk_eq : ∀ {x y : V} (p : G.Walk x y), p.length = 0 → x = y := fun p hp ↦ by
            cases p with | nil => rfl | cons _ _ => simp at hp
          have hab_i : d.a i = d.b i := hwalk_eq (d.P i) (hP_len0 i)
          let q0 : G.Walk (d.a ⟨0, d.hk⟩) (d.a last) :=
            (d.Q₁ i).copy (hab_i.symm.trans (congrArg d.a hi0)) (by rw [hnx])
          have hsp := shortest_path_of_le_half_length hγ₁rel q0
            (by rw [Walk.isPath_copy]; exact d.Q₁_isPath (Or.inl (by omega)) i)
            (fun e he ↦ by rw [Walk.edges_copy] at he; exact d.Q₁_edges_subset_left i e he)
            (by rw [Walk.length_copy]; omega)
          rw [Walk.length_copy] at hsp; exact hsp.symm
        have hu_in := hS_sub huS; have hv_in := hS_sub hvS
        rw [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
        rcases hu_in with rfl | rfl <;> rcases hv_in with hveq | hveq
        all_goals first | exact absurd hveq.symm huv | rw [hveq] at hd2
        all_goals first | omega | (rw [SimpleGraph.dist_comm] at hd2; omega)
      exact ⟨γ₁, γ₂, d, hγ₁, hγ₂, fun i hi ↦ ⟨heq_pairs i hi, (hstrict i hi).le⟩,
        by rw [hlast_Q₁, hlast_Q₂]; exact hi₀_eq, by rw [hlast_Q₁]; exact hq1_ge,
        by rw [hlast_Q₂]; exact hq2_ge, Or.inr hstrict⟩

/-- **MCB pairwise intersection structure (`Thm:MCB_Intersect`, Section 5.2)**:
any two distinct intersecting cycles `C₁ ≠ C₂` in an MCB `M` (`cycleLength C₁ ≤ cycleLength C₂`)
admit simple-cycle representatives `γ₁, γ₂` and a cyclic decomposition
`d : CycleIntersectionDecomp G γ₁ γ₂` satisfying `|Q₁ i| = |Q₂ i| ≤ |C₁|/2` for `i < k - 1`,
`|Q₂ (k-1)| = |Q₁ (k-1)| + |C₂| - |C₁|`, and `|Q_j (k-1)| ≥ |C_j|/2`. -/
theorem mcb_intersect_format {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) {C₁ C₂ : G.cycleSpace}
    (hC₁ : C₁ ∈ M) (hC₂ : C₂ ∈ M) (hCne : C₁ ≠ C₂)
    (hlen : cycleLength C₁ ≤ cycleLength C₂)
    (hshare : (cycleVerts C₁ ∩ cycleVerts C₂).Nonempty) :
    ∃ (γ₁ γ₂ : SimpleCycle G) (d : CycleIntersectionDecomp G γ₁ γ₂),
      γ₁.toCycleSpace = C₁ ∧ γ₂.toCycleSpace = C₂ ∧
      (∀ i : Fin d.k, i.val + 1 < d.k →
        (d.Q₁ i).length = (d.Q₂ i).length ∧ 2 * (d.Q₁ i).length ≤ γ₁.length) ∧
      (d.Q₂ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length =
        (d.Q₁ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length + γ₂.length - γ₁.length ∧
      γ₁.length ≤ 2 * (d.Q₁ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length ∧
      γ₂.length ≤ 2 * (d.Q₂ ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩).length := by
  obtain ⟨γ₁, γ₂, d, hγ₁, hγ₂, h1, h2, h3, h4, _⟩ :=
    mcb_intersect_format_strict hM hC₁ hC₂ hCne hlen hshare
  exact ⟨γ₁, γ₂, d, hγ₁, hγ₂, h1, h2, h3, h4⟩

end Papers.arxiv_2511_09732
