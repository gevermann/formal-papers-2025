module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.TraceExclusions

/-!
# Metric Sphere and Ball Intersection Counts in Weak Generalised Hexagons

Distance-path uniqueness and exact cardinality formulas for distance-`4` point balls and their
pairwise intersections in weak generalised `6`-gons (`m = 3`) of order `(s, t)`, proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_07697.edist_inl_eq_six_of_walks`: opposite points from disjoint length-`3`
  paths in a weak generalised `6`-gon.
- `Papers.arxiv_2511_07697.walks_disjoint_of_distTrace_three`: disjointness of length-`3` paths
  from a line to distinct points of a distance `3`-trace.
- `Papers.arxiv_2511_07697.ncard_pointBall_four`: cardinality
  `1 + (t + 1) * s + (t + 1) * t * s ^ 2` of `pointBall P L 4 (Sum.inl z)`.
- `Papers.arxiv_2511_07697.ncard_pointBall_four_inter_of_edist_six`: cardinality
  `(t + 1) * (2 + (t + 1) * (s - 1))` of the intersection of two distance-`4` point balls centered
  at opposite points (`edist = 6`).
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Shortest-Walk Uniqueness and Distance-`3`/`4`/`6` Lemmas in Hexagons -/

section HexagonWalkHelpers

/-- Any walk of length equal to `dist` is a simple path. -/
lemma isPath_of_length_eq_dist_three {P L : Type*} [Membership P L] {u v : P ⊕ L}
    (w : (leviGraph P L).Walk u v) (hw : w.length = (leviGraph P L).dist u v) : w.IsPath := by
  classical
  rw [← SimpleGraph.Walk.bypass_eq_self_iff_isPath,
    ← SimpleGraph.Walk.length_le_bypass_length_iff, hw]
  exact SimpleGraph.dist_le w.bypass

/-- Two internally disjoint paths of length `3` from a line `L₁` force Levi-graph distance `6`. -/
lemma edist_inl_eq_six_of_walks {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] {L₁ : L} {a b : P}
    (Wa : (leviGraph P L).Walk (Sum.inr L₁) (Sum.inl a))
    (hWa : Wa.IsPath) (hWa_len : Wa.length = 3)
    (Wb : (leviGraph P L).Walk (Sum.inr L₁) (Sum.inl b))
    (hWb : Wb.IsPath) (hWb_len : Wb.length = 3)
    (hdisj : ∀ u, u ∈ Wa.support → u ∈ Wb.support → u = Sum.inr L₁) :
    (leviGraph P L).edist (Sum.inl a) (Sum.inl b) = (6 : ℕ) := by
  classical
  have hconn := hW.connected_leviGraph
  have hgirth := hW.egirth_leviGraph
  let Pwalk := Wa.reverse.append Wb
  have hdisj_list : Wa.reverse.support.Disjoint Wb.support.tail := by
    rw [List.disjoint_left]
    intro u hu_a hu_b
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu_a
    have hL₁_not : Sum.inr L₁ ∉ Wb.support.tail :=
      (List.nodup_cons.mp (Wb.cons_tail_support ▸ hWb.support_nodup)).1
    exact hL₁_not (hdisj u hu_a (List.mem_of_mem_tail hu_b) ▸ hu_b)
  have hP_path : Pwalk.IsPath :=
    (SimpleGraph.Walk.isPath_append Wa.reverse Wb).mpr ⟨hWa.reverse, hWb.tail, hdisj_list⟩
  have hP_len : Pwalk.length = 6 := by
    simp [Pwalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      hWa_len, hWb_len]
  obtain ⟨s, hs_path, hs_len⟩ := hconn.exists_path_of_dist (Sum.inl a) (Sum.inl b)
  have hdist_le : (leviGraph P L).dist (Sum.inl a) (Sum.inl b) ≤ 6 :=
    hP_len ▸ SimpleGraph.dist_le Pwalk
  have hdist_eq : (leviGraph P L).dist (Sum.inl a) (Sum.inl b) = 6 := by
    by_contra hne
    have hlt : s.length < Pwalk.length := by omega
    obtain ⟨_, -, -, c, hc, hc_len⟩ :=
      hP_path.exists_isCycle_length_le_add_of_ne hs_path
        (fun h ↦ hlt.ne (congrArg SimpleGraph.Walk.length h).symm)
    have hge : 2 * (2 * 3) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
    omega
  rw [← (hconn _ _).coe_dist_eq_edist, hdist_eq, Nat.cast_ofNat]

/-- Length-`3` walks from `L₁` to distinct points of a distance `3`-trace intersect only at `L₁`.
-/
lemma walks_disjoint_of_distTrace_three {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] {L₁ L₂ : L} {z₁ z₂ : P}
    (hopp : IsOpposite P L (2 * 3) (Sum.inr L₁) (Sum.inr L₂))
    (hz₁ : z₁ ∈ distTrace P L 3 3 (Sum.inr L₁) (Sum.inr L₂))
    (hz₂ : z₂ ∈ distTrace P L 3 3 (Sum.inr L₁) (Sum.inr L₂)) (hne : z₁ ≠ z₂)
    (W₁ : (leviGraph P L).Walk (Sum.inr L₁) (Sum.inl z₁)) (hW₁_len : W₁.length = 3)
    (W₂ : (leviGraph P L).Walk (Sum.inr L₁) (Sum.inl z₂)) (hW₂_len : W₂.length = 3) :
    ∀ u, u ∈ W₁.support → u ∈ W₂.support → u = Sum.inr L₁ := by
  classical
  have hconn := hW.connected_leviGraph
  have hgirth := hW.egirth_leviGraph
  have hz_l2 : ∀ z : P, z ∈ distTrace P L 3 3 (Sum.inr L₁) (Sum.inr L₂) →
      (leviGraph P L).dist (Sum.inl z) (Sum.inr L₂) = 3 := fun z hz ↦ by
    have hsp := (mem_distTrace_iff.mp hz).2
    rw [mem_pointSphere_iff, show (2 * ((3 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)).toNat = 3 by decide] at hsp
    have hed := (leviGraph P L).edist_comm.trans hsp.2
    rw [← (hconn _ _).coe_dist_eq_edist] at hed
    exact Nat.cast_injective hed
  have hL₁_z1 : (leviGraph P L).dist (Sum.inr L₁) (Sum.inl z₁) = 3 := by
    have hz := (mem_distTrace_iff.mp hz₁).1
    rw [mem_pointSphere_iff, Int.toNat_natCast, ← (hconn _ _).coe_dist_eq_edist] at hz
    exact Nat.cast_injective hz.2
  have hL₁_L₂ : (leviGraph P L).dist (Sum.inr L₁) (Sum.inr L₂) = 6 := by
    have hed := isOpposite_iff.mp hopp
    rw [← (hconn _ _).coe_dist_eq_edist] at hed
    exact Nat.cast_injective hed
  obtain ⟨V₁, hV₁_len⟩ := hconn.exists_walk_length_eq_dist (Sum.inl z₁) (Sum.inr L₂)
  obtain ⟨V₂, hV₂_len⟩ := hconn.exists_walk_length_eq_dist (Sum.inl z₂) (Sum.inr L₂)
  rw [hz_l2 z₁ hz₁] at hV₁_len
  rw [hz_l2 z₂ hz₂] at hV₂_len
  intro u hu₁ hu₂
  by_contra hu_ne
  let k₁ := (W₁.takeUntil u hu₁).length
  let k₂ := (W₂.takeUntil u hu₂).length
  have hk₁_le : k₁ ≤ 3 := hW₁_len ▸ W₁.length_takeUntil_le_length hu₁
  have hk₂_le : k₂ ≤ 3 := hW₂_len ▸ W₂.length_takeUntil_le_length hu₂
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0
    exact hu_ne ((W₁.takeUntil u hu₁).eq_of_length_eq_zero (by omega)).symm
  have hk₂_pos : 1 ≤ k₂ := by
    by_contra h0
    exact hu_ne ((W₂.takeUntil u hu₂).eq_of_length_eq_zero (by omega)).symm
  have hdrop : ∀ {z : P} (W : (leviGraph P L).Walk (Sum.inr L₁) (Sum.inl z))
      (hu : u ∈ W.support), W.length = 3 →
      (W.dropUntil u hu).length = 3 - (W.takeUntil u hu).length := fun W hu hWl ↦ by
    have hsp := congrArg SimpleGraph.Walk.length (W.take_spec hu)
    rw [SimpleGraph.Walk.length_append, hWl] at hsp
    omega
  have hdrop₁ : (W₁.dropUntil u hu₁).length = 3 - k₁ := hdrop W₁ hu₁ hW₁_len
  have hdrop₂ : (W₂.dropUntil u hu₂).length = 3 - k₂ := hdrop W₂ hu₂ hW₂_len
  have hk₁_lt : k₁ < 3 := by
    by_contra h3
    have hk1_eq : k₁ = 3 := by omega
    have hu_z1 : u = Sum.inl z₁ := (W₁.dropUntil u hu₁).eq_of_length_eq_zero (by omega)
    have hle_z1 : (leviGraph P L).dist (Sum.inr L₁) (Sum.inl z₁) ≤ k₂ := by
      simpa [hu_z1] using SimpleGraph.dist_le (W₂.takeUntil u hu₂)
    have hk2_eq : k₂ = 3 := by omega
    have hu_z2 : u = Sum.inl z₂ := (W₂.dropUntil u hu₂).eq_of_length_eq_zero (by omega)
    exact hne (Sum.inl.inj (hu_z1.symm.trans hu_z2))
  let R₁ := (W₁.dropUntil u hu₁).append V₁
  let R₂ := (W₂.dropUntil u hu₂).append V₂
  have hR₁_len : R₁.length = 6 - k₁ := by
    simp [R₁, SimpleGraph.Walk.length_append, hdrop₁, hV₁_len]; omega
  have hR₂_len : R₂.length = 6 - k₂ := by
    simp [R₂, SimpleGraph.Walk.length_append, hdrop₂, hV₂_len]; omega
  have htri : ∀ {k : ℕ} (W : (leviGraph P L).Walk (Sum.inr L₁) u), W.length = k →
      6 ≤ k + (leviGraph P L).dist u (Sum.inr L₂) := fun W hWk ↦ by
    have ht := (leviGraph P L).edist_triangle (u := Sum.inr L₁) (v := u) (w := Sum.inr L₂)
    rw [← (hconn _ _).coe_dist_eq_edist, ← (hconn _ _).coe_dist_eq_edist,
      ← (hconn _ _).coe_dist_eq_edist, hL₁_L₂, ← Nat.cast_add, Nat.cast_le] at ht
    have hle : (leviGraph P L).dist (Sum.inr L₁) u ≤ W.length := SimpleGraph.dist_le W
    omega
  have htri₁ : 6 ≤ k₁ + (leviGraph P L).dist u (Sum.inr L₂) := htri (W₁.takeUntil u hu₁) rfl
  have htri₂ : 6 ≤ k₂ + (leviGraph P L).dist u (Sum.inr L₂) := htri (W₂.takeUntil u hu₂) rfl
  have hle_R₁ : (leviGraph P L).dist u (Sum.inr L₂) ≤ 6 - k₁ :=
    hR₁_len ▸ SimpleGraph.dist_le R₁
  have hle_R₂ : (leviGraph P L).dist u (Sum.inr L₂) ≤ 6 - k₂ :=
    hR₂_len ▸ SimpleGraph.dist_le R₂
  have hk_eq : k₁ = k₂ := by omega
  have hR₁_path : R₁.IsPath := isPath_of_length_eq_dist_three R₁ (by omega)
  have hR₂_path : R₂.IsPath := isPath_of_length_eq_dist_three R₂ (by omega)
  have hR_ne : R₁ ≠ R₂ := fun heq ↦ by
    have hget := congrArg (·.getVert (3 - k₁)) heq
    have h1 : R₁.getVert (3 - k₁) = Sum.inl z₁ := by
      dsimp [R₁]
      rw [SimpleGraph.Walk.getVert_append']
      split_ifs
      · rw [show 3 - k₁ = (W₁.dropUntil u hu₁).length from hdrop₁.symm,
          SimpleGraph.Walk.getVert_length]
      · omega
    have h2 : R₂.getVert (3 - k₁) = Sum.inl z₂ := by
      dsimp [R₂]
      rw [SimpleGraph.Walk.getVert_append']
      split_ifs
      · rw [show 3 - k₁ = (W₂.dropUntil u hu₂).length by omega, SimpleGraph.Walk.getVert_length]
      · omega
    rw [h1, h2] at hget
    exact hne (Sum.inl.inj hget)
  obtain ⟨_, -, -, c, hc, hc_len⟩ := hR₁_path.exists_isCycle_length_le_add_of_ne hR₂_path hR_ne
  have hge : 2 * (2 * 3) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
  omega

/-- Shortest walks of length `< 6` in a weak generalised `6`-gon are unique. -/
lemma unique_walk_of_length_eq_dist_lt_six {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] {u v : P ⊕ L}
    {W₁ W₂ : (leviGraph P L).Walk u v} (h₁ : W₁.length = (leviGraph P L).dist u v)
    (h₂ : W₂.length = (leviGraph P L).dist u v) (hlt : W₁.length < 6) : W₁ = W₂ := by
  by_contra hne
  have hp₁ := isPath_of_length_eq_dist_three W₁ h₁
  have hp₂ := isPath_of_length_eq_dist_three W₂ h₂
  obtain ⟨_, -, -, c, hc, hcl⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hne
  have hge : 2 * (2 * 3) ≤ c.length := Nat.cast_le.mp (hW.egirth_leviGraph ▸ hc.egirth_le_length)
  omega

/-- In a weak generalised `6`-gon, any line through `z₁` has distance `5` to any point `z₂` at
distance `6` from `z₁`. -/
lemma edist_point_line_five_of_edist_six {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] {z₁ z₂ : P} {l : L}
    (hed : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (6 : ℕ)) (hzl : z₁ ∈ l) :
    (leviGraph P L).edist (Sum.inl z₂) (Sum.inr l) = (2 * 3 - 1 : ℕ) := by
  obtain ⟨d, hd1, hd2, hed_l⟩ := exists_edist_point_line_odd (m := 3) z₂ l
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
  · rw [show 2 * 1 - 1 = 1 by rfl, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj] at hed_l
    have hz₂l := leviGraph_adj_inl_inr.mp hed_l
    have hle : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) ≤ (2 : ℕ) :=
      (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hzl)
        (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hz₂l) .nil)).edist_le
    rw [hed, Nat.cast_le] at hle
    omega
  · obtain ⟨p, ⟨hpl, hp2, -⟩, _⟩ :=
      existsUnique_point_edist_even_of_line (m := 3) (d := 2) (by decide) (by decide) hed_l
    have hle1 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl p) ≤ (2 : ℕ) :=
      (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hzl)
        (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hpl) .nil)).edist_le
    have htri := (leviGraph P L).edist_triangle (u := Sum.inl z₁) (v := Sum.inl p) (w := Sum.inl z₂)
    rw [hed, (leviGraph P L).edist_comm (u := Sum.inl p), hp2] at htri
    have hle4 := htri.trans (add_le_add_left hle1 _)
    rw [show ((2 : ℕ) : ℕ∞) + (2 * 2 - 2 : ℕ) = (4 : ℕ) by norm_num, Nat.cast_le] at hle4
    omega
  · exact hed_l

/-- Two-step length-`4` chains with distinct lines and distinct points yield distance `4`. -/
lemma edist_eq_four_of_mem_lines {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] {x p y : P} {l₁ l₂ : L}
    (hxl₁ : x ∈ l₁) (hpl₁ : p ∈ l₁) (hpl₂ : p ∈ l₂) (hyl₂ : y ∈ l₂)
    (hlne : l₁ ≠ l₂) (hxp : x ≠ p) (hpy : p ≠ y) :
    (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (4 : ℕ) := by
  classical
  have hconn := hW.connected_leviGraph
  have hgirth := hW.egirth_leviGraph
  have hxy : x ≠ y := fun heq ↦ by
    subst heq
    exact hlne (hW.partialLinear.eq_of_ne_point hxp hxl₁ hpl₁ hyl₂ hpl₂)
  let W : (leviGraph P L).Walk (Sum.inl x) (Sum.inl y) :=
    .cons (leviGraph_adj_inl_inr.mpr hxl₁)
      (.cons (leviGraph_adj_inr_inl.mpr hpl₁)
        (.cons (leviGraph_adj_inl_inr.mpr hpl₂)
          (.cons (leviGraph_adj_inr_inl.mpr hyl₂) .nil)))
  have hnodup : W.support.Nodup := by
    simp [W, hxy, hxp, hpy, hlne]
  have hWp : W.IsPath := W.isPath_def.mpr hnodup
  obtain ⟨s, hs_path, hs_len⟩ := hconn.exists_path_of_dist (Sum.inl x) (Sum.inl y)
  have hdist_le : (leviGraph P L).dist (Sum.inl x) (Sum.inl y) ≤ 4 :=
    by simpa [W] using SimpleGraph.dist_le W
  have hdist_eq : (leviGraph P L).dist (Sum.inl x) (Sum.inl y) = 4 := by
    by_contra hne
    have hlt : s.length < W.length := by simp [W]; omega
    obtain ⟨_, -, -, c, hc, hcl⟩ :=
      hWp.exists_isCycle_length_le_add_of_ne hs_path
        (fun h ↦ hlt.ne (congrArg SimpleGraph.Walk.length h).symm)
    have hge : 2 * (2 * 3) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
    simp [W] at hcl
    omega
  rw [← (hconn _ _).coe_dist_eq_edist, hdist_eq, Nat.cast_ofNat]

/-- Unique `(l₁, p, l₂)` path decomposition for pairs of points at distance `4` in a weak
generalised `6`-gon. -/
lemma existsUnique_mid_of_edist_four {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] {x y : P}
    (hed : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (4 : ℕ)) :
    ∃! t : L × P × L,
      x ∈ t.1 ∧ t.2.1 ∈ t.1 ∧ t.2.1 ∈ t.2.2 ∧ y ∈ t.2.2 ∧
        t.1 ≠ t.2.2 ∧ x ≠ t.2.1 ∧ t.2.1 ≠ y := by
  have hconn := hW.connected_leviGraph
  have hdist4 : (leviGraph P L).dist (Sum.inl x) (Sum.inl y) = 4 := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hed
    exact Nat.cast_injective hed
  obtain ⟨W, hWl⟩ := hconn.exists_walk_length_eq_dist (Sum.inl x) (Sum.inl y)
  have hW4 : W.length = 4 := hWl.trans hdist4
  have hWp : W.IsPath := isPath_of_length_eq_dist_three W hWl
  have hadj0 := W.adj_getVert_succ (by omega : 0 < W.length)
  have hadj1 := W.adj_getVert_succ (by omega : 1 < W.length)
  have hadj2 := W.adj_getVert_succ (by omega : 2 < W.length)
  have hadj3 := W.adj_getVert_succ (by omega : 3 < W.length)
  rw [SimpleGraph.Walk.getVert_zero] at hadj0
  rw [show (3 + 1 : ℕ) = 4 by rfl, ← hW4, SimpleGraph.Walk.getVert_length] at hadj3
  rcases h1 : W.getVert 1 with q₁ | l₁
  · exact False.elim (not_leviGraph_adj_inl_inl (h1 ▸ hadj0))
  · rw [h1] at hadj0 hadj1
    rcases h2 : W.getVert 2 with p | l'
    · rw [h2] at hadj1 hadj2
      rcases h3 : W.getVert 3 with q₃ | l₂
      · exact False.elim (not_leviGraph_adj_inl_inl (h3 ▸ hadj2))
      · rw [h3] at hadj2 hadj3
        have hxl₁ : x ∈ l₁ := leviGraph_adj_inl_inr.mp hadj0
        have hpl₁ : p ∈ l₁ := leviGraph_adj_inr_inl.mp hadj1
        have hpl₂ : p ∈ l₂ := leviGraph_adj_inl_inr.mp hadj2
        have hyl₂ : y ∈ l₂ := leviGraph_adj_inr_inl.mp hadj3
        have hnodup := hWp.support_nodup
        have hne_vert : ∀ i j : ℕ, i < j → j ≤ W.length → W.getVert i ≠ W.getVert j := by
          intro i j hij hjl heq
          have hi_lt : i < W.support.length := by rw [W.length_support]; omega
          have hj_lt : j < W.support.length := by rw [W.length_support]; omega
          have hget : W.support[i]'hi_lt = W.support[j]'hj_lt := by
            rw [W.support_getElem_eq_getVert hi_lt, W.support_getElem_eq_getVert hj_lt, heq]
          have hij_eq : (⟨i, hi_lt⟩ : Fin W.support.length) = ⟨j, hj_lt⟩ :=
            List.nodup_iff_injective_getElem.mp hnodup hget
          have : i = j := congrArg Fin.val hij_eq
          omega
        have hlne : l₁ ≠ l₂ := fun heq ↦ hne_vert 1 3 (by omega) (by omega) (by rw [h1, h3, heq])
        have hxp : x ≠ p := fun heq ↦
          hne_vert 0 2 (by omega) (by omega) (by rw [W.getVert_zero, h2, heq])
        have hpy : p ≠ y := fun heq ↦
          hne_vert 2 4 (by omega) (by omega)
            (by rw [h2, show (4 : ℕ) = W.length from hW4.symm, W.getVert_length, heq])
        refine ⟨(l₁, p, l₂), ⟨hxl₁, hpl₁, hpl₂, hyl₂, hlne, hxp, hpy⟩, ?_⟩
        rintro ⟨l₁', p', l₂'⟩ ⟨hx', hp1', hp2', hy', hl', hxp', hpy'⟩
        let W' : (leviGraph P L).Walk (Sum.inl x) (Sum.inl y) :=
          .cons (leviGraph_adj_inl_inr.mpr hx')
            (.cons (leviGraph_adj_inr_inl.mpr hp1')
              (.cons (leviGraph_adj_inl_inr.mpr hp2')
                (.cons (leviGraph_adj_inr_inl.mpr hy') .nil)))
        have hWeq := unique_walk_of_length_eq_dist_lt_six (W₁ := W') (W₂ := W)
          (by simp [W', hdist4]) hWl (by simp [W'])
        have hv1 := congrArg (·.getVert 1) hWeq
        have hv2 := congrArg (·.getVert 2) hWeq
        have hv3 := congrArg (·.getVert 3) hWeq
        simp only [W'] at hv1 hv2 hv3
        rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
        rcases Sum.inr.inj hv1 with rfl
        rcases Sum.inl.inj hv2 with rfl
        rcases Sum.inr.inj hv3 with rfl
        rfl
    · exact False.elim (not_leviGraph_adj_inr_inr (h2 ▸ hadj1))

/-- Unique line through `y` at distance `3` from `x` whenever `edist (inl x) (inl y) = 4`. -/
lemma existsUnique_line_edist_three_of_edist_four {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] {x y : P}
    (hed : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (4 : ℕ)) :
    ∃! K : L, y ∈ K ∧ (leviGraph P L).edist (Sum.inl x) (Sum.inr K) = (3 : ℕ) := by
  have hconn := hW.connected_leviGraph
  have hdist4 : (leviGraph P L).dist (Sum.inl x) (Sum.inl y) = 4 := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hed
    exact Nat.cast_injective hed
  obtain ⟨W, hWl⟩ := hconn.exists_walk_length_eq_dist (Sum.inl x) (Sum.inl y)
  obtain ⟨⟨l₁, p, K⟩, ⟨hxl₁, hpl₁, hpK, hyK, -, -, -⟩, _⟩ :=
    existsUnique_mid_of_edist_four (P := P) (L := L) hed
  have hed_le : (leviGraph P L).edist (Sum.inl x) (Sum.inr K) ≤ (3 : ℕ) :=
    (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hxl₁)
      (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hpl₁)
        (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hpK) .nil))).edist_le
  have hed3 : (leviGraph P L).edist (Sum.inl x) (Sum.inr K) = (3 : ℕ) := by
    obtain ⟨d, hd1, hd2, hed_d⟩ := exists_edist_point_line_odd (m := 3) x K
    rw [hed_d, Nat.cast_le] at hed_le
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · rw [show 2 * 1 - 1 = 1 by rfl, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj] at hed_d
      have hxK := leviGraph_adj_inl_inr.mp hed_d
      have hle2 : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) ≤ (2 : ℕ) :=
        (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hxK)
          (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hyK) .nil)).edist_le
      rw [hed, Nat.cast_le] at hle2
      omega
    · exact hed_d
  refine ⟨K, ⟨hyK, hed3⟩, fun K' ⟨hyK', hedK'⟩ ↦ ?_⟩
  have hdistK' : (leviGraph P L).dist (Sum.inl x) (Sum.inr K') = 3 := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hedK'
    exact Nat.cast_injective hedK'
  obtain ⟨W', hW'l⟩ := hconn.exists_walk_length_eq_dist (Sum.inl x) (Sum.inr K')
  have hW'3 : W'.length = 3 := hW'l.trans hdistK'
  let W₁ : (leviGraph P L).Walk (Sum.inl x) (Sum.inl y) :=
    .cons (leviGraph_adj_inl_inr.mpr hxl₁)
      (.cons (leviGraph_adj_inr_inl.mpr hpl₁)
        (.cons (leviGraph_adj_inl_inr.mpr hpK)
          (.cons (leviGraph_adj_inr_inl.mpr hyK) .nil)))
  let W₂ := W'.append (.cons (leviGraph_adj_inr_inl.mpr hyK') .nil)
  have hWeq := unique_walk_of_length_eq_dist_lt_six (W₁ := W₂) (W₂ := W₁)
    (by simp [W₂, SimpleGraph.Walk.length_append, hW'3, hdist4])
    (by simp [W₁, hdist4]) (by simp [W₂, SimpleGraph.Walk.length_append, hW'3])
  have hv3 := congrArg (·.getVert 3) hWeq
  have h2_3 : W₂.getVert 3 = Sum.inr K' := by
    dsimp [W₂]
    rw [SimpleGraph.Walk.getVert_append']
    split_ifs
    · rw [show (3 : ℕ) = W'.length from hW'3.symm, SimpleGraph.Walk.getVert_length]
    · omega
  have h1_3 : W₁.getVert 3 = Sum.inr K := by simp [W₁]
  rw [h2_3, h1_3] at hv3
  exact Sum.inr.inj hv3

end HexagonWalkHelpers

/-! ### Section 2: Cardinality of Distance-`4` Point Balls and Ball Intersections -/

section HexagonBallCounts

/-- Exact cardinality of `pointBall P L 4 (Sum.inl z)` in a weak generalised `6`-gon of order
`(s, t)`. -/
theorem ncard_pointBall_four {P L : Type*} [Membership P L] {s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] [HasPolygonOrder P L s t] (z : P) :
    (pointBall P L 4 (Sum.inl z)).ncard = 1 + (t + 1) * s + (t + 1) * t * s ^ 2 := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  let e : ↥(pointSphere P L 4 (Sum.inl z)) ≃
      Σ lp : (Σ l : {l : L // z ∈ l}, {p : P // p ∈ l.1 ∧ p ≠ z}),
        Σ _M : {M : L // lp.2.1 ∈ M ∧ M ≠ lp.1.1}, {q : P // q ∈ _M.1 ∧ q ≠ lp.2.1} :=
    { toFun := fun ⟨q, hq⟩ ↦ by
        rw [mem_pointSphere_iff] at hq
        let h := existsUnique_mid_of_edist_four (P := P) (L := L) (by simpa using hq.2)
        let t₃ := Classical.choose h
        have ht := (Classical.choose_spec h).1
        exact ⟨⟨⟨t₃.1, ht.1⟩, ⟨t₃.2.1, ht.2.1, ht.2.2.2.2.2.1.symm⟩⟩,
          ⟨⟨t₃.2.2, ht.2.2.1, ht.2.2.2.2.1.symm⟩,
            ⟨q, ht.2.2.2.1, ht.2.2.2.2.2.2.symm⟩⟩⟩
      invFun := fun ⟨⟨⟨l, hzl⟩, ⟨p, hpl, hpz⟩⟩, ⟨⟨M, hpM, hMl⟩, ⟨q, hqM, hqp⟩⟩⟩ ↦
        ⟨q, mem_pointSphere_iff.mpr ⟨by decide, by
          simpa using edist_eq_four_of_mem_lines hzl hpl hpM hqM hMl.symm hpz.symm hqp.symm⟩⟩
      left_inv := fun ⟨q, hq⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨l, hzl⟩, ⟨p, hpl, hpz⟩⟩, ⟨⟨M, hpM, hMl⟩, ⟨q, hqM, hqp⟩⟩⟩ ↦ by
        have hed : (leviGraph P L).edist (Sum.inl z) (Sum.inl q) = (4 : ℕ) :=
          edist_eq_four_of_mem_lines hzl hpl hpM hqM hMl.symm hpz.symm hqp.symm
        let h := existsUnique_mid_of_edist_four (P := P) (L := L) hed
        have heq : Classical.choose h = (l, p, M) :=
          ((Classical.choose_spec h).2 (l, p, M)
            ⟨hzl, hpl, hpM, hqM, hMl.symm, hpz.symm, hqp.symm⟩).symm
        rcases (Prod.ext_iff.mp heq) with ⟨hl_eq, hpM_eq⟩
        rcases (Prod.ext_iff.mp hpM_eq) with ⟨hp_eq, hM_eq⟩
        dsimp only at hl_eq hp_eq hM_eq ⊢
        subst hl_eq hp_eq hM_eq
        rfl }
  have hsp4_card : (pointSphere P L 4 (Sum.inl z)).ncard = (t + 1) * t * s ^ 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfibM : ∀ (lp : Σ l : {l : L // z ∈ l}, {p : P // p ∈ l.1 ∧ p ≠ z}),
        Fintype.card (Σ _M : {M : L // lp.2.1 ∈ M ∧ M ≠ lp.1.1},
          {q : P // q ∈ _M.1 ∧ q ≠ lp.2.1}) = t * s := fun lp ↦ by
      rw [Fintype.card_sigma]
      have hfibq : ∀ (M : {M : L // lp.2.1 ∈ M ∧ M ≠ lp.1.1}),
          Fintype.card {q : P // q ∈ M.1 ∧ q ≠ lp.2.1} = s := fun M ↦ by
        rw [← Nat.card_eq_fintype_card]
        change Nat.card ↥({q : P | q ∈ M.1 ∧ q ≠ lp.2.1} : Set P) = s
        rw [Nat.card_coe_set_eq]
        have heq : {q : P | q ∈ M.1 ∧ q ≠ lp.2.1} = {q : P | q ∈ M.1} \ {lp.2.1} := rfl
        rw [heq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr M.2.1), Set.ncard_singleton,
          HasPolygonOrder.ncard_pointsOn (s := s) (t := t) M.1, Nat.add_sub_cancel]
      simp_rw [hfibq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card]
      have hM_card : Nat.card {M : L // lp.2.1 ∈ M ∧ M ≠ lp.1.1} = t := by
        change Nat.card ↥({M : L | lp.2.1 ∈ M ∧ M ≠ lp.1.1} : Set L) = t
        rw [Nat.card_coe_set_eq]
        have heq : {M : L | lp.2.1 ∈ M ∧ M ≠ lp.1.1} = {M : L | lp.2.1 ∈ M} \ {lp.1.1} := rfl
        rw [heq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr lp.2.2.1), Set.ncard_singleton,
          HasPolygonOrder.ncard_linesThrough (s := s) (t := t) lp.2.1, Nat.add_sub_cancel]
      rw [hM_card]
    simp_rw [hfibM, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_sigma]
    have hfibp : ∀ (l : {l : L // z ∈ l}), Fintype.card {p : P // p ∈ l.1 ∧ p ≠ z} = s :=
      fun l ↦ by
        rw [← Nat.card_eq_fintype_card]
        change Nat.card ↥({p : P | p ∈ l.1 ∧ p ≠ z} : Set P) = s
        rw [Nat.card_coe_set_eq]
        have heq : {p : P | p ∈ l.1 ∧ p ≠ z} = {p : P | p ∈ l.1} \ {z} := rfl
        rw [heq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr l.2), Set.ncard_singleton,
          HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l.1, Nat.add_sub_cancel]
    simp_rw [hfibp, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      natCard_linesThrough_subtype (P := P) (L := L) (s := s) (t := t) z]
    ring
  have hpart : pointBall P L 4 (Sum.inl z) =
      insert z (pointSphere P L 2 (Sum.inl z) ∪ pointSphere P L 4 (Sum.inl z)) := by
    ext q
    simp only [mem_pointBall_iff, Set.mem_insert_iff, Set.mem_union, mem_pointSphere_iff]
    constructor
    · rintro ⟨_, hle⟩
      obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
      have hconn := hW.connected_leviGraph
      rw [← (hconn _ _).coe_dist_eq_edist, Nat.cast_le] at hle
      rcases (by omega : (leviGraph P L).dist (Sum.inl z) (Sum.inl q) = 0 ∨
          (leviGraph P L).dist (Sum.inl z) (Sum.inl q) = 2 ∨
          (leviGraph P L).dist (Sum.inl z) (Sum.inl q) = 4) with h0 | h2 | h4
      · left; exact (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0)).symm
      · right; left; refine ⟨by decide, ?_⟩
        rw [← (hconn _ _).coe_dist_eq_edist, h2]; rfl
      · right; right; refine ⟨by decide, ?_⟩
        rw [← (hconn _ _).coe_dist_eq_edist, h4]; rfl
    · rintro (rfl | ⟨_, h2⟩ | ⟨_, h4⟩)
      · exact ⟨by decide, by simp⟩
      · exact ⟨by decide, h2.le.trans (by decide)⟩
      · exact ⟨by decide, h4.le⟩
  have hdisj24 : Disjoint (pointSphere P L 2 (Sum.inl z)) (pointSphere P L 4 (Sum.inl z)) :=
    Set.disjoint_left.mpr fun _ h2 h4 ↦ by
      have h := (mem_pointSphere_iff.mp h2).2.symm.trans (mem_pointSphere_iff.mp h4).2
      have h' := Nat.cast_injective h
      omega
  have hz_not : z ∉ pointSphere P L 2 (Sum.inl z) ∪ pointSphere P L 4 (Sum.inl z) := fun h ↦ by
    rcases h with h2 | h4
    · have := (mem_pointSphere_iff.mp h2).2; simp at this
    · have := (mem_pointSphere_iff.mp h4).2; simp at this
  rw [hpart, Set.ncard_insert_of_notMem hz_not (Set.toFinite _),
    Set.ncard_union_eq hdisj24 (Set.toFinite _) (Set.toFinite _),
    ncard_pointSphere_two (m := 3) (s := s) (t := t) z, hsp4_card]
  ring

/-- Exact cardinality of `pointBall P L 4 (Sum.inl z₁) ∩ pointBall P L 4 (Sum.inl z₂)` when
`edist (Sum.inl z₁) (Sum.inl z₂) = 6` in a weak generalised `6`-gon of order `(s, t)`. -/
theorem ncard_pointBall_four_inter_of_edist_six {P L : Type*} [Membership P L] {s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * 3)] [HasPolygonOrder P L s t] {z₁ z₂ : P}
    (hed : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = (6 : ℕ)) :
    (pointBall P L 4 (Sum.inl z₁) ∩ pointBall P L 4 (Sum.inl z₂)).ncard =
      (t + 1) * (2 + (t + 1) * (s - 1)) := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hs1 : 1 ≤ s :=
    IsWeakGeneralizedPolygon.one_le_left (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  have ht1 : 1 ≤ t :=
    IsWeakGeneralizedPolygon.one_le_right (P := P) (L := L) (n := 2 * 3) (s := s) (t := t)
  let S₂₄ : Set P := {w : P |
    (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (2 : ℕ) ∧
    (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (4 : ℕ)}
  let S₄₂ : Set P := {w : P |
    (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (4 : ℕ) ∧
    (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (2 : ℕ)}
  let S₄₄ : Set P := {w : P |
    (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (4 : ℕ) ∧
    (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (4 : ℕ)}
  have hS_part : pointBall P L 4 (Sum.inl z₁) ∩ pointBall P L 4 (Sum.inl z₂) =
      S₂₄ ∪ S₄₂ ∪ S₄₄ := by
    ext w
    simp only [Set.mem_inter_iff, mem_pointBall_iff, Set.mem_union, Set.mem_ofPred_eq,
      S₂₄, S₄₂, S₄₄]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      have hconn := hW.connected_leviGraph
      obtain ⟨k₁, hk₁⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt h1 (ENat.natCast_lt_top _))
      obtain ⟨k₂, hk₂⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt h2 (ENat.natCast_lt_top _))
      rw [← (hconn _ _).coe_dist_eq_edist, Nat.cast_le] at h1 h2
      have htri := (leviGraph P L).edist_triangle (u := Sum.inl z₁) (v := Sum.inl w)
        (w := Sum.inl z₂)
      rw [hed, (leviGraph P L).edist_comm (u := Sum.inl w), ← (hconn _ _).coe_dist_eq_edist,
        ← (hconn _ _).coe_dist_eq_edist, ← Nat.cast_add, Nat.cast_le] at htri
      rcases (by omega : ((leviGraph P L).dist (Sum.inl z₁) (Sum.inl w) = 2 ∧
            (leviGraph P L).dist (Sum.inl z₂) (Sum.inl w) = 4) ∨
          ((leviGraph P L).dist (Sum.inl z₁) (Sum.inl w) = 4 ∧
            (leviGraph P L).dist (Sum.inl z₂) (Sum.inl w) = 2) ∨
          ((leviGraph P L).dist (Sum.inl z₁) (Sum.inl w) = 4 ∧
            (leviGraph P L).dist (Sum.inl z₂) (Sum.inl w) = 4)) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; left
        exact ⟨by rw [← (hconn _ _).coe_dist_eq_edist, ha],
          by rw [← (hconn _ _).coe_dist_eq_edist, hb]⟩
      · left; right
        exact ⟨by rw [← (hconn _ _).coe_dist_eq_edist, ha],
          by rw [← (hconn _ _).coe_dist_eq_edist, hb]⟩
      · right
        exact ⟨by rw [← (hconn _ _).coe_dist_eq_edist, ha],
          by rw [← (hconn _ _).coe_dist_eq_edist, hb]⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨⟨by decide, h1.le.trans (by decide)⟩, ⟨by decide, h2.le⟩⟩
      · exact ⟨⟨by decide, h1.le⟩, ⟨by decide, h2.le.trans (by decide)⟩⟩
      · exact ⟨⟨by decide, h1.le⟩, ⟨by decide, h2.le⟩⟩
  have hS_pair : ∀ (a b : P) (hed_ab : (leviGraph P L).edist (Sum.inl a) (Sum.inl b) = (6 : ℕ)),
      {w : P | (leviGraph P L).edist (Sum.inl a) (Sum.inl w) = (2 : ℕ) ∧
        (leviGraph P L).edist (Sum.inl b) (Sum.inl w) = (4 : ℕ)}.ncard = t + 1 := by
    intro a b hed_ab
    let e : ↥{w : P | (leviGraph P L).edist (Sum.inl a) (Sum.inl w) = (2 : ℕ) ∧
        (leviGraph P L).edist (Sum.inl b) (Sum.inl w) = (4 : ℕ)} ≃ {l : L // a ∈ l} :=
      { toFun := fun ⟨w, hw1, _⟩ ↦ by
          let h := existsUnique_line_of_edist_two (m := 3) hw1
          exact ⟨Classical.choose h.2, (Classical.choose_spec h.2).1.1⟩
        invFun := fun ⟨l, hal⟩ ↦ by
          let hl5 := edist_point_line_five_of_edist_six hed_ab hal
          let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl hl5
          have hwl : Classical.choose hw ∈ l := (Classical.choose_spec hw).1.1
          have hw4 : (leviGraph P L).edist (Sum.inl b) (Sum.inl (Classical.choose hw)) =
              (4 : ℕ) := (Classical.choose_spec hw).1.2.1
          have hne : a ≠ Classical.choose hw := fun heq ↦ by
            rw [← heq, (leviGraph P L).edist_comm, hed_ab] at hw4
            have := Nat.cast_injective hw4
            omega
          exact ⟨Classical.choose hw,
            ⟨edist_eq_two_of_mem_line_ne (m := 3) hal hwl hne, hw4⟩⟩
        left_inv := fun ⟨w, hw1, hw2⟩ ↦ by
          let hl := existsUnique_line_of_edist_two (m := 3) hw1
          let l := Classical.choose hl.2
          have hal : a ∈ l := (Classical.choose_spec hl.2).1.1
          have hwl : w ∈ l := (Classical.choose_spec hl.2).1.2
          let hl5 := edist_point_line_five_of_edist_six hed_ab hal
          let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl hl5
          let w' := Classical.choose hw
          have hw_other := (Classical.choose_spec hw).1.2.2
          apply Subtype.ext
          dsimp only
          change w' = w
          by_contra hne
          have h6 := hw_other w hwl (Ne.symm hne)
          rw [hw2] at h6
          have := Nat.cast_injective h6
          omega
        right_inv := fun ⟨l, hal⟩ ↦ by
          let hl5 := edist_point_line_five_of_edist_six hed_ab hal
          let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl hl5
          let w := Classical.choose hw
          have hwl : w ∈ l := (Classical.choose_spec hw).1.1
          have hw4 : (leviGraph P L).edist (Sum.inl b) (Sum.inl w) = (4 : ℕ) :=
            (Classical.choose_spec hw).1.2.1
          have hne : a ≠ w := fun heq ↦ by
            rw [← heq, (leviGraph P L).edist_comm, hed_ab] at hw4
            have := Nat.cast_injective hw4
            omega
          have hed2 := edist_eq_two_of_mem_line_ne (m := 3) hal hwl hne
          let hl := existsUnique_line_of_edist_two (m := 3) hed2
          apply Subtype.ext
          exact ((Classical.choose_spec hl.2).2 l ⟨hal, hwl⟩).symm }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e,
      natCard_linesThrough_subtype (P := P) (L := L) (s := s) (t := t) a]
  have hS₂₄_card : S₂₄.ncard = t + 1 := hS_pair z₁ z₂ hed
  have hS₄₂_card : S₄₂.ncard = t + 1 := by
    have hS₄₂_eq : S₄₂ = {w : P |
        (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (2 : ℕ) ∧
        (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (4 : ℕ)} := by
      ext w; simp [S₄₂, and_comm]
    rw [hS₄₂_eq]
    exact hS_pair z₂ z₁ ((leviGraph P L).edist_comm.trans hed)
  let U₆ : Set P := {u : P |
    (leviGraph P L).edist (Sum.inl z₁) (Sum.inl u) = (2 : ℕ) ∧
    (leviGraph P L).edist (Sum.inl z₂) (Sum.inl u) = (6 : ℕ)}
  have hU₆_part : pointSphere P L 2 (Sum.inl z₁) = S₂₄ ∪ U₆ := by
    ext u
    simp only [mem_pointSphere_iff, Set.mem_union, Set.mem_ofPred_eq, S₂₄, U₆]
    constructor
    · rintro ⟨_, h1⟩
      have h1' : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl u) = (2 : ℕ) := by simpa using h1
      have hconn := hW.connected_leviGraph
      have hdiam := hW.ediam_leviGraph
      have hle : (leviGraph P L).edist (Sum.inl z₂) (Sum.inl u) ≤ (6 : ℕ) :=
        SimpleGraph.edist_le_ediam.trans hdiam.le
      obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
      have htri := (leviGraph P L).edist_triangle (u := Sum.inl z₁) (v := Sum.inl u)
        (w := Sum.inl z₂)
      rw [hed, h1', (leviGraph P L).edist_comm (u := Sum.inl u)] at htri
      rw [← (hconn _ _).coe_dist_eq_edist] at htri hle
      have htri' : 6 ≤ 2 + (leviGraph P L).dist (Sum.inl z₂) (Sum.inl u) := by
        norm_cast at htri
      have hle' : (leviGraph P L).dist (Sum.inl z₂) (Sum.inl u) ≤ 6 := Nat.cast_le.mp hle
      rcases (by omega : (leviGraph P L).dist (Sum.inl z₂) (Sum.inl u) = 4 ∨
          (leviGraph P L).dist (Sum.inl z₂) (Sum.inl u) = 6) with h4 | h6
      · left; exact ⟨h1', by rw [← (hconn _ _).coe_dist_eq_edist, h4]⟩
      · right; exact ⟨h1', by rw [← (hconn _ _).coe_dist_eq_edist, h6]⟩
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact ⟨by decide, by simpa using h1⟩
  have hS₂₄_U₆_disj : Disjoint S₂₄ U₆ := Set.disjoint_left.mpr fun u ha hb ↦ by
    have := Nat.cast_injective (ha.2.symm.trans hb.2)
    omega
  have hU₆_card : U₆.ncard = (t + 1) * (s - 1) := by
    have hsp := ncard_pointSphere_two (P := P) (L := L) (m := 3) (s := s) (t := t) z₁
    rw [hU₆_part, Set.ncard_union_eq hS₂₄_U₆_disj (Set.toFinite _) (Set.toFinite _),
      hS₂₄_card] at hsp
    have heq : (t + 1) * s = (t + 1) + (t + 1) * (s - 1) := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      simp; ring
    omega
  let S₄₄a : Set P := {w ∈ S₄₄ |
    ∃ u ∈ S₂₄, (leviGraph P L).edist (Sum.inl u) (Sum.inl w) = (2 : ℕ)}
  let S₄₄b : Set P := {w ∈ S₄₄ |
    ∃ u ∈ U₆, (leviGraph P L).edist (Sum.inl u) (Sum.inl w) = (2 : ℕ)}
  have hS₄₄_part : S₄₄ = S₄₄a ∪ S₄₄b := by
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, S₄₄a, S₄₄b]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    obtain ⟨⟨l, u, M⟩, ⟨hz₁l, hul, huM, hwM, hlM, hzu, huw⟩, _⟩ :=
      existsUnique_mid_of_edist_four (P := P) (L := L) hw.1
    have hed_u1 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl u) = (2 : ℕ) :=
      edist_eq_two_of_mem_line_ne (m := 3) hz₁l hul hzu
    have hed_uw : (leviGraph P L).edist (Sum.inl u) (Sum.inl w) = (2 : ℕ) :=
      edist_eq_two_of_mem_line_ne (m := 3) huM hwM huw
    have hu_sp : u ∈ pointSphere P L 2 (Sum.inl z₁) :=
      mem_pointSphere_iff.mpr ⟨by decide, by simpa using hed_u1⟩
    rw [hU₆_part] at hu_sp
    rcases hu_sp with hu₂₄ | hu₆
    · exact Or.inl ⟨hw, u, hu₂₄, hed_uw⟩
    · exact Or.inr ⟨hw, u, hu₆, hed_uw⟩
  have huniq_mid : ∀ {w u : P} (hw : w ∈ S₄₄),
      (leviGraph P L).edist (Sum.inl z₁) (Sum.inl u) = (2 : ℕ) →
      (leviGraph P L).edist (Sum.inl u) (Sum.inl w) = (2 : ℕ) →
      ∃ l M : L, z₁ ∈ l ∧ u ∈ l ∧ u ∈ M ∧ w ∈ M ∧ l ≠ M ∧ z₁ ≠ u ∧ u ≠ w ∧
        (l, u, M) = Classical.choose (existsUnique_mid_of_edist_four (P := P) (L := L) hw.1) := by
    intro w u hw hu1 hu2
    obtain ⟨hzu, l, ⟨hz₁l, hul⟩, _⟩ := existsUnique_line_of_edist_two (m := 3) hu1
    obtain ⟨huw, M, ⟨huM, hwM⟩, _⟩ := existsUnique_line_of_edist_two (m := 3) hu2
    have hlM : l ≠ M := fun heq ↦ by
      subst heq
      have hle2 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) ≤ (2 : ℕ) :=
        (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hz₁l)
          (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hwM) .nil)).edist_le
      rw [hw.1, Nat.cast_le] at hle2
      omega
    have huniq := existsUnique_mid_of_edist_four (P := P) (L := L) hw.1
    refine ⟨l, M, hz₁l, hul, huM, hwM, hlM, hzu, huw, ?_⟩
    exact (Classical.choose_spec huniq).2 (l, u, M) ⟨hz₁l, hul, huM, hwM, hlM, hzu, huw⟩
  have hS₄₄_disj : Disjoint S₄₄a S₄₄b := Set.disjoint_left.mpr fun w ha hb ↦ by
    obtain ⟨hw, u₁, hu₁, hu₁w⟩ := ha
    obtain ⟨_, u₂, hu₂, hu₂w⟩ := hb
    obtain ⟨_, _, _, _, _, _, _, _, _, heq₁⟩ := huniq_mid hw hu₁.1 hu₁w
    obtain ⟨_, _, _, _, _, _, _, _, _, heq₂⟩ := huniq_mid hw hu₂.1 hu₂w
    have hu_eq : u₁ = u₂ := congrArg (fun t ↦ t.2.1) (heq₁.trans heq₂.symm)
    exact Set.disjoint_left.mp hS₂₄_U₆_disj hu₁ (hu_eq ▸ hu₂)
  have hK_not_l : ∀ {u : P} {l K : L}, u ∈ S₂₄ → z₁ ∈ l → u ∈ l → u ∈ K →
      (leviGraph P L).edist (Sum.inl z₂) (Sum.inr K) = (3 : ℕ) → K ≠ l := by
    intro u l K hu₂₄ hz₁l hul huK hK3 heq
    subst heq
    obtain ⟨y, ⟨hyK, hy2, -⟩, _⟩ :=
      existsUnique_point_edist_even_of_line (m := 3) (d := 2) (by decide) (by decide) hK3
    have hle1 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl y) ≤ (2 : ℕ) :=
      (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hz₁l)
        (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hyK) .nil)).edist_le
    have htri := (leviGraph P L).edist_triangle (u := Sum.inl z₁) (v := Sum.inl y)
      (w := Sum.inl z₂)
    rw [hed, (leviGraph P L).edist_comm (u := Sum.inl y), hy2] at htri
    have h4 := htri.trans (add_le_add_left hle1 _)
    rw [show ((2 : ℕ) : ℕ∞) + (2 * 2 - 2 : ℕ) = (4 : ℕ) by norm_num, Nat.cast_le] at h4
    omega
  have hS₄₄a_uniq_u : ∀ w ∈ S₄₄a, ∃! u : P,
      u ∈ S₂₄ ∧ (leviGraph P L).edist (Sum.inl u) (Sum.inl w) = (2 : ℕ) := by
    intro w ⟨hw, u, hu, huw⟩
    refine ⟨u, ⟨hu, huw⟩, fun u' ⟨hu', hu'w⟩ ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, heq₁⟩ := huniq_mid hw hu.1 huw
    obtain ⟨_, _, _, _, _, _, _, _, _, heq₂⟩ := huniq_mid hw hu'.1 hu'w
    exact congrArg (fun t ↦ t.2.1) (heq₂.trans heq₁.symm)
  let K_of : ↥S₂₄ → L := fun u ↦
    Classical.choose (existsUnique_line_edist_three_of_edist_four (P := P) (L := L) u.2.2)
  have hK_spec : ∀ u : ↥S₂₄,
      u.1 ∈ K_of u ∧ (leviGraph P L).edist (Sum.inl z₂) (Sum.inr (K_of u)) = (3 : ℕ) := fun u ↦
    (Classical.choose_spec
      (existsUnique_line_edist_three_of_edist_four (P := P) (L := L) u.2.2)).1
  let y_of : ↥S₂₄ → P := fun u ↦
    Classical.choose (existsUnique_point_edist_even_of_line (m := 3) (d := 2) (by decide)
      (by decide) (hK_spec u).2)
  have hy_spec : ∀ u : ↥S₂₄, y_of u ∈ K_of u ∧
      (leviGraph P L).edist (Sum.inl z₂) (Sum.inl (y_of u)) = (2 : ℕ) ∧
      ∀ w' : P, w' ∈ K_of u → w' ≠ y_of u →
        (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w') = (4 : ℕ) := fun u ↦ by
    dsimp only [y_of]
    simpa using (Classical.choose_spec (existsUnique_point_edist_even_of_line (m := 3) (d := 2)
      (by decide) (by decide) (hK_spec u).2)).1
  have hy_ne_u : ∀ u : ↥S₂₄, u.1 ≠ y_of u := fun u heq ↦ by
    have h4 := u.2.2
    rw [heq, (hy_spec u).2.1] at h4
    have := Nat.cast_injective h4
    omega
  have hM_eq_K : ∀ (u : ↥S₂₄) (w : P), w ∈ S₄₄ →
      (leviGraph P L).edist (Sum.inl u.1) (Sum.inl w) = (2 : ℕ) →
      ∀ M : L, u.1 ∈ M → w ∈ M → M = K_of u ∧ w ≠ y_of u := by
    intro u w hw huw M huM hwM
    have hw_ne_y : w ≠ y_of u := fun heq ↦ by
      have h4 := hw.2
      rw [heq, (hy_spec u).2.1] at h4
      have := Nat.cast_injective h4
      omega
    have hu_ne_w : u.1 ≠ w := fun heq ↦ by subst heq; simp at huw
    have hM3 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inr M) = (3 : ℕ) := by
      obtain ⟨d, hd1, hd2, hed_M⟩ := exists_edist_point_line_odd (m := 3) z₂ M
      rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
      · rw [show 2 * 1 - 1 = 1 by rfl, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj] at hed_M
        have hz₂M := leviGraph_adj_inl_inr.mp hed_M
        have hle2 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inl u.1) ≤ (2 : ℕ) :=
          (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hz₂M)
            (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr huM) .nil)).edist_le
        rw [u.2.2, Nat.cast_le] at hle2
        omega
      · exact hed_M
      · obtain ⟨p₀, ⟨_, _, hp₀_other⟩, _⟩ :=
          existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl hed_M
        exfalso
        by_cases hup : u.1 = p₀
        · have hwp : w ≠ p₀ := fun h ↦ hu_ne_w (hup.trans h.symm)
          have h6 := hp₀_other w hwM hwp
          rw [hw.2] at h6
          have := Nat.cast_injective h6
          omega
        · have h6 := hp₀_other u.1 huM hup
          rw [u.2.2] at h6
          have := Nat.cast_injective h6
          omega
    exact ⟨(Classical.choose_spec
      (existsUnique_line_edist_three_of_edist_four (P := P) (L := L) u.2.2)).2 M
      ⟨huM, hM3⟩, hw_ne_y⟩
  let eₐ : ↥S₄₄a ≃ Σ u : ↥S₂₄, {w : P // w ∈ K_of u ∧ w ≠ u.1 ∧ w ≠ y_of u} :=
    { toFun := fun ⟨w, hwa⟩ ↦ by
        let hu_ex := hS₄₄a_uniq_u w hwa
        let u_val := Classical.choose hu_ex
        have hu_spec := (Classical.choose_spec hu_ex).1
        let u : ↥S₂₄ := ⟨u_val, hu_spec.1⟩
        have huw : (leviGraph P L).edist (Sum.inl u.1) (Sum.inl w) = (2 : ℕ) := hu_spec.2
        have hne_uw : u.1 ≠ w := fun heq ↦ by rw [heq] at huw; simp at huw
        let hM := existsUnique_line_of_edist_two (m := 3) huw
        let M := Classical.choose hM.2
        have huM : u.1 ∈ M := (Classical.choose_spec hM.2).1.1
        have hwM : w ∈ M := (Classical.choose_spec hM.2).1.2
        have hMK := hM_eq_K u w hwa.1 huw M huM hwM
        exact ⟨u, ⟨w, hMK.1 ▸ hwM, hne_uw.symm, hMK.2⟩⟩
      invFun := fun ⟨u, ⟨w, hwK, hwu, hwy⟩⟩ ↦ by
        let hl := existsUnique_line_of_edist_two (m := 3) u.2.1
        let l := Classical.choose hl.2
        have hz₁l : z₁ ∈ l := (Classical.choose_spec hl.2).1.1
        have hul : u.1 ∈ l := (Classical.choose_spec hl.2).1.2
        have hKl : K_of u ≠ l := hK_not_l u.2 hz₁l hul (hK_spec u).1 (hK_spec u).2
        have hed1 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (4 : ℕ) :=
          edist_eq_four_of_mem_lines hz₁l hul (hK_spec u).1 hwK hKl.symm hl.1 hwu.symm
        have hed2 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (4 : ℕ) :=
          (hy_spec u).2.2 w hwK hwy
        have heduw : (leviGraph P L).edist (Sum.inl u.1) (Sum.inl w) = (2 : ℕ) :=
          edist_eq_two_of_mem_line_ne (m := 3) (hK_spec u).1 hwK hwu.symm
        exact ⟨w, ⟨⟨hed1, hed2⟩, u.1, u.2, heduw⟩⟩
      left_inv := fun ⟨w, _⟩ ↦ rfl
      right_inv := fun ⟨u, ⟨w, hwK, hwu, hwy⟩⟩ ↦ by
        let hl := existsUnique_line_of_edist_two (m := 3) u.2.1
        let l := Classical.choose hl.2
        have hz₁l : z₁ ∈ l := (Classical.choose_spec hl.2).1.1
        have hul : u.1 ∈ l := (Classical.choose_spec hl.2).1.2
        have hKl : K_of u ≠ l := hK_not_l u.2 hz₁l hul (hK_spec u).1 (hK_spec u).2
        have hed1 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (4 : ℕ) :=
          edist_eq_four_of_mem_lines hz₁l hul (hK_spec u).1 hwK hKl.symm hl.1 hwu.symm
        have hed2 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (4 : ℕ) :=
          (hy_spec u).2.2 w hwK hwy
        have heduw : (leviGraph P L).edist (Sum.inl u.1) (Sum.inl w) = (2 : ℕ) :=
          edist_eq_two_of_mem_line_ne (m := 3) (hK_spec u).1 hwK hwu.symm
        have hwa : w ∈ S₄₄a := ⟨⟨hed1, hed2⟩, u.1, u.2, heduw⟩
        have hu_eq : Classical.choose (hS₄₄a_uniq_u w hwa) = u.1 :=
          ((Classical.choose_spec (hS₄₄a_uniq_u w hwa)).2 u.1 ⟨u.2, heduw⟩).symm
        have hu_sub : (⟨Classical.choose (hS₄₄a_uniq_u w hwa),
            (Classical.choose_spec (hS₄₄a_uniq_u w hwa)).1.1⟩ : ↥S₂₄) = u :=
          Subtype.ext hu_eq
        apply Sigma.ext hu_sub
        dsimp only
        have hsub : ∀ {a b : ↥S₂₄} (hab : a = b) (wa : {w // w ∈ K_of a ∧ w ≠ a.1 ∧ w ≠ y_of a})
            (wb : {w // w ∈ K_of b ∧ w ≠ b.1 ∧ w ≠ y_of b}),
            wa.1 = wb.1 → HEq wa wb := by
          rintro a b rfl ⟨x, hx⟩ ⟨y, hy⟩ rfl; rfl
        exact hsub hu_sub _ _ rfl }
  have hS₄₄a_card : S₄₄a.ncard = (t + 1) * (s - 1) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr eₐ, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ u : ↥S₂₄, Fintype.card {w : P // w ∈ K_of u ∧ w ≠ u.1 ∧ w ≠ y_of u} = s - 1 :=
      fun u ↦ by
        rw [← Nat.card_eq_fintype_card]
        change Nat.card ↥({w : P | w ∈ K_of u ∧ w ≠ u.1 ∧ w ≠ y_of u} : Set P) = s - 1
        rw [Nat.card_coe_set_eq]
        have heq : {w : P | w ∈ K_of u ∧ w ≠ u.1 ∧ w ≠ y_of u} =
            {w : P | w ∈ K_of u} \ {u.1, y_of u} := by ext w; simp
        rw [heq, Set.ncard_sdiff (Set.pair_subset (hK_spec u).1 (hy_spec u).1),
          Set.ncard_pair (hy_ne_u u),
          HasPolygonOrder.ncard_pointsOn (s := s) (t := t) (K_of u)]
        omega
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, hS₂₄_card]
  let l_of : ↥U₆ → L := fun u ↦ Classical.choose (existsUnique_line_of_edist_two (m := 3) u.2.1).2
  have hl_of_spec : ∀ u : ↥U₆, z₁ ∈ l_of u ∧ u.1 ∈ l_of u := fun u ↦
    (Classical.choose_spec (existsUnique_line_of_edist_two (m := 3) u.2.1).2).1
  have hS₄₄b_uniq : ∀ w ∈ S₄₄b, ∃! uM : P × L,
      uM.1 ∈ U₆ ∧ (leviGraph P L).edist (Sum.inl uM.1) (Sum.inl w) = (2 : ℕ) ∧
      uM.1 ∈ uM.2 ∧ w ∈ uM.2 := by
    intro w ⟨hw, u, hu, huw⟩
    obtain ⟨_, M, _, _, huM, hwM, _, _, _, heq₁⟩ := huniq_mid hw hu.1 huw
    refine ⟨(u, M), ⟨hu, huw, huM, hwM⟩, ?_⟩
    rintro ⟨u', M'⟩ ⟨hu', hu'w, hu'M', hwM'⟩
    obtain ⟨_, M'', _, _, hu'M'', hwM'', _, _, _, heq₂⟩ := huniq_mid hw hu'.1 hu'w
    have heq12 := heq₂.trans heq₁.symm
    have hu_eq : u' = u := congrArg (fun t ↦ t.2.1) heq12
    have hM_eq : M'' = M := congrArg (fun t ↦ t.2.2) heq12
    have hne' : u' ≠ w := fun heq ↦ by subst heq; simp at hu'w
    have hM''_eq : M' = M'' := (Classical.choose_spec
      (existsUnique_line_of_edist_two (m := 3) hu'w).2).2 M' ⟨hu'M', hwM'⟩ |>.trans
      ((Classical.choose_spec
        (existsUnique_line_of_edist_two (m := 3) hu'w).2).2 M'' ⟨hu'M'', hwM''⟩).symm
    exact Prod.ext hu_eq (hM''_eq.trans hM_eq)
  let eb : ↥S₄₄b ≃ Σ u : ↥U₆, {M : L // u.1 ∈ M ∧ M ≠ l_of u} :=
    { toFun := fun ⟨w, hwb⟩ ↦ by
        let hum := hS₄₄b_uniq w hwb
        let um := Classical.choose hum
        have hum_spec := (Classical.choose_spec hum).1
        let u : ↥U₆ := ⟨um.1, hum_spec.1⟩
        have hne_Ml : um.2 ≠ l_of u := fun heq ↦ by
          have hz₁M : z₁ ∈ um.2 := heq ▸ (hl_of_spec u).1
          have hle2 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) ≤ (2 : ℕ) :=
            (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hz₁M)
              (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hum_spec.2.2.2) .nil)).edist_le
          rw [hwb.1.1, Nat.cast_le] at hle2
          omega
        exact ⟨u, ⟨um.2, hum_spec.2.2.1, hne_Ml⟩⟩
      invFun := fun ⟨u, ⟨M, huM, hMl⟩⟩ ↦ by
        have hM5 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inr M) = (2 * 3 - 1 : ℕ) :=
          edist_point_line_five_of_edist_six ((leviGraph P L).edist_comm.trans u.2.2) huM
        let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl hM5
        let w := Classical.choose hw
        have hwl : w ∈ M := (Classical.choose_spec hw).1.1
        have hw4 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (4 : ℕ) :=
          (Classical.choose_spec hw).1.2.1
        have hzu : z₁ ≠ u.1 := (existsUnique_line_of_edist_two (m := 3) u.2.1).1
        have huw : u.1 ≠ w := fun heq ↦ by
          rw [← heq, u.2.2] at hw4
          have := Nat.cast_injective hw4
          omega
        have hz₁w : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (4 : ℕ) :=
          edist_eq_four_of_mem_lines (hl_of_spec u).1 (hl_of_spec u).2 huM hwl hMl.symm hzu huw
        have heduw : (leviGraph P L).edist (Sum.inl u.1) (Sum.inl w) = (2 : ℕ) :=
          edist_eq_two_of_mem_line_ne (m := 3) huM hwl huw
        exact ⟨w, ⟨⟨hz₁w, hw4⟩, u.1, u.2, heduw⟩⟩
      left_inv := fun ⟨w, hwb⟩ ↦ by
        let hum := hS₄₄b_uniq w hwb
        let um := Classical.choose hum
        have hum_spec := (Classical.choose_spec hum).1
        let u : ↥U₆ := ⟨um.1, hum_spec.1⟩
        have hM5 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inr um.2) = (2 * 3 - 1 : ℕ) :=
          edist_point_line_five_of_edist_six ((leviGraph P L).edist_comm.trans u.2.2)
            hum_spec.2.2.1
        let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl hM5
        let w' := Classical.choose hw
        have hw_other := (Classical.choose_spec hw).1.2.2
        apply Subtype.ext
        dsimp only
        change w' = w
        by_contra hne
        have h6 := hw_other w hum_spec.2.2.2 (Ne.symm hne)
        rw [hwb.1.2] at h6
        have := Nat.cast_injective h6
        omega
      right_inv := fun ⟨u, ⟨M, huM, hMl⟩⟩ ↦ by
        have hM5 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inr M) = (2 * 3 - 1 : ℕ) :=
          edist_point_line_five_of_edist_six ((leviGraph P L).edist_comm.trans u.2.2) huM
        let hw := existsUnique_point_edist_even_of_line (m := 3) (d := 3) (by decide) le_rfl hM5
        let w := Classical.choose hw
        have hwl : w ∈ M := (Classical.choose_spec hw).1.1
        have hw4 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inl w) = (4 : ℕ) :=
          (Classical.choose_spec hw).1.2.1
        have hzu : z₁ ≠ u.1 := (existsUnique_line_of_edist_two (m := 3) u.2.1).1
        have huw : u.1 ≠ w := fun heq ↦ by
          rw [← heq, u.2.2] at hw4
          have := Nat.cast_injective hw4
          omega
        have hz₁w : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl w) = (4 : ℕ) :=
          edist_eq_four_of_mem_lines (hl_of_spec u).1 (hl_of_spec u).2 huM hwl hMl.symm hzu huw
        have heduw : (leviGraph P L).edist (Sum.inl u.1) (Sum.inl w) = (2 : ℕ) :=
          edist_eq_two_of_mem_line_ne (m := 3) huM hwl huw
        have hwb : w ∈ S₄₄b := ⟨⟨hz₁w, hw4⟩, u.1, u.2, heduw⟩
        have hum_eq : Classical.choose (hS₄₄b_uniq w hwb) = (u.1, M) :=
          ((Classical.choose_spec (hS₄₄b_uniq w hwb)).2 (u.1, M)
            ⟨u.2, heduw, huM, hwl⟩).symm
        have hu_sub : (⟨(Classical.choose (hS₄₄b_uniq w hwb)).1,
            (Classical.choose_spec (hS₄₄b_uniq w hwb)).1.1⟩ : ↥U₆) = u :=
          Subtype.ext (congrArg Prod.fst hum_eq)
        apply Sigma.ext hu_sub
        have hsub : ∀ {a b : ↥U₆} (hab : a = b) (Ma : {M : L // a.1 ∈ M ∧ M ≠ l_of a})
            (Mb : {M : L // b.1 ∈ M ∧ M ≠ l_of b}),
            Ma.1 = Mb.1 → HEq Ma Mb := by
          rintro a b rfl ⟨x, hx⟩ ⟨y, hy⟩ rfl; rfl
        exact hsub hu_sub _ _ (congrArg Prod.snd hum_eq) }
  have hS₄₄b_card : S₄₄b.ncard = (t + 1) * (s - 1) * t := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr eb, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ u : ↥U₆, Fintype.card {M : L // u.1 ∈ M ∧ M ≠ l_of u} = t := fun u ↦ by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card ↥({M : L | u.1 ∈ M ∧ M ≠ l_of u} : Set L) = t
      rw [Nat.card_coe_set_eq]
      have heq : {M : L | u.1 ∈ M ∧ M ≠ l_of u} = {M : L | u.1 ∈ M} \ {l_of u} := rfl
      rw [heq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (hl_of_spec u).2),
        Set.ncard_singleton, HasPolygonOrder.ncard_linesThrough (s := s) (t := t) u.1,
        Nat.add_sub_cancel]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, hU₆_card]
  have hS₄₄_card : S₄₄.ncard = (t + 1) * (s - 1) * (t + 1) := by
    rw [hS₄₄_part, Set.ncard_union_eq hS₄₄_disj (Set.toFinite _) (Set.toFinite _), hS₄₄a_card,
      hS₄₄b_card]
    ring
  have hd₂₄_₄₂ : Disjoint S₂₄ S₄₂ := Set.disjoint_left.mpr fun _ ha hb ↦ by
    have := Nat.cast_injective (ha.1.symm.trans hb.1); omega
  have hd₂₄₂_₄₄ : Disjoint (S₂₄ ∪ S₄₂) S₄₄ := Set.disjoint_left.mpr fun _ ha hb ↦ by
    rcases ha with h1 | h2
    · have := Nat.cast_injective (h1.1.symm.trans hb.1); omega
    · have := Nat.cast_injective (h2.2.symm.trans hb.2); omega
  rw [hS_part, Set.ncard_union_eq hd₂₄₂_₄₄ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd₂₄_₄₂ (Set.toFinite _) (Set.toFinite _),
    hS₂₄_card, hS₄₂_card, hS₄₄_card]
  ring

end HexagonBallCounts

end Papers.arxiv_2511_07697
