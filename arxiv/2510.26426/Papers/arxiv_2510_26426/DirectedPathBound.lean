module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Fankang He,
   Anders Yeo, "Note on Long Directed Cycles in Eulerian Digraphs", arXiv:2510.26426,
   https://arxiv.org/abs/2510.26426. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26426.FinalOutBranching

/-!
# Directed Path Lower Bound from Any Vertex in Loopless Eulerian Digraphs

This module formalizes the Section 3 directed path bound of Jiangdong Ai, Gregory Gutin,
Fankang He, and Anders Yeo, *Note on Long Directed Cycles in Eulerian Digraphs*,
`arXiv:2510.26426` (`main.tex`), in Lean with standard axioms:
every loopless finite Eulerian digraph `D` of average out-degree `d` admits, from any prescribed
starting vertex `v`, a simple directed path of arc-length at least `√(2d) - 3/2`.

1. **Longest directed path from a prescribed vertex**:
   `Papers.arxiv_2510_26426.exists_longest_isDirectedPath_from` establishes the existence of a
   simple directed path `P` in `D` starting at `v` (`P.head? = some v`) that maximizes the
   arc-length `P.length - 1`.
2. **Level, back-arc, and forward-arc bounds under a path-length cap**:
   if every directed path starting at `v` has at most `t` arcs, then every vertex `w` in an
   out-branching `F` rooted at `v` has level `F.outBranchingLevel v w ≤ t`
   (`Papers.arxiv_2510_26426.outBranchingLevel_le_of_maxPathLength`); ancestor uniqueness bounds
   the back-arc count by `Fintype.card V * t`
   (`Papers.arxiv_2510_26426.backArcCount_le_card_mul_of_level_le`); and on a final
   out-branching, incoming level-prefix cuts satisfy the `t`-window bound
   `Papers.arxiv_2510_26426.inCutArcCount_levelPrefix_le_of_level_le`, yielding the triangular
   forward-arc bound `Papers.arxiv_2510_26426.forwardArcCount_le_card_mul_tri_of_level_le`.
3. **Directed path bound (`√(2d) - 3/2`)**:
   combining the arc partition on a final out-branching rooted at `v` with the completing-the-
   square inequality yields
   `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_of_isEulerian`,
   `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_from`, and the `TauCeti.ArrowWalk`
   formulation `Papers.arxiv_2510_26426.exists_arrowWalk_isPath_length_ge_from`.
4. **Non-vacuity and boundary witnesses**:
   `Papers.arxiv_2510_26426.loopless_top_fin_four_path_witness` verifies the hypotheses and an
   explicit path `[0, 1, 2, 3]` of arc-length `3 ≥ √6 - 3/2` on `(⊤ : Digraph (Fin 4)).loopless`,
   and `Papers.arxiv_2510_26426.bot_fin_one_path_witness` verifies the `n = 1`, `d = 0` boundary
   on `(⊥ : Digraph (Fin 1))`.

## Main declarations

- `Papers.arxiv_2510_26426.exists_longest_isDirectedPath_from`
- `Papers.arxiv_2510_26426.outBranchingLevel_le_of_maxPathLength`
- `Papers.arxiv_2510_26426.backArcCount_le_card_mul_of_level_le`
- `Papers.arxiv_2510_26426.inCutArcCount_levelPrefix_le_of_level_le`
- `Papers.arxiv_2510_26426.forwardArcCount_le_card_mul_tri_of_level_le`
- `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_of_isEulerian`,
  `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_from`,
  `Papers.arxiv_2510_26426.exists_arrowWalk_isPath_length_ge_from`
- `Papers.arxiv_2510_26426.loopless_top_fin_four_path_witness`,
  `Papers.arxiv_2510_26426.bot_fin_one_path_witness`

## Source correspondence

- `main.tex` (`arXiv:2510.26426`, Section 3, lines 298–304):
  - Concluding theorem ("for any vertex $v \in V(D)$, there exists a directed path of length at
    least $\sqrt{2d} - 3/2$ starting at $v$"):
    `Papers.arxiv_2510_26426.exists_longest_isDirectedPath_from`,
    `Papers.arxiv_2510_26426.outBranchingLevel_le_of_maxPathLength`,
    `Papers.arxiv_2510_26426.backArcCount_le_card_mul_of_level_le`,
    `Papers.arxiv_2510_26426.inCutArcCount_levelPrefix_le_of_level_le`,
    `Papers.arxiv_2510_26426.forwardArcCount_le_card_mul_tri_of_level_le`,
    `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_of_isEulerian`,
    `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_from`,
    `Papers.arxiv_2510_26426.exists_arrowWalk_isPath_length_ge_from`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_26426

open Finset Digraph PaperLib.Digraph

section LongestPathAndLevelBounds

/-- In any finite digraph `D` and from any vertex `v`, there exists a simple directed path `P`
starting at `v` (`P.head? = some v`) that maximizes the arc-length `P.length - 1`. -/
theorem exists_longest_isDirectedPath_from {V : Type*} [Finite V] (D : Digraph V) (v : V) :
    ∃ P : List V, D.IsDirectedPath P ∧ P.head? = some v ∧
      ∀ P' : List V, D.IsDirectedPath P' → P'.head? = some v →
        P'.length - 1 ≤ P.length - 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set ℕ :=
    {k : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.head? = some v ∧ P.length - 1 = k}
  have h0 : 0 ∈ S := ⟨[v], isDirectedPath_singleton D v, rfl, rfl⟩
  have hbdd : BddAbove S :=
    ⟨Fintype.card V, fun _ ⟨P', hP', _, hk⟩ ↦
      hk ▸ (Nat.sub_le P'.length 1).trans hP'.nodup.length_le_card⟩
  obtain ⟨P, hP, hhead, hlen⟩ := Nat.sSup_mem ⟨0, h0⟩ hbdd
  exact ⟨P, hP, hhead, fun P' hP' hhead' ↦ hlen.symm ▸ le_csSup hbdd ⟨P', hP', hhead', rfl⟩⟩

/-- If `F` is an out-branching of `D` rooted at `v` and every simple directed path in `D` starting
at `v` has at most `t` arcs (`P.length - 1 ≤ t`), then every vertex `w` has level
`F.outBranchingLevel v w ≤ t`. -/
theorem outBranchingLevel_le_of_maxPathLength {V : Type*} {D F : Digraph V} {v : V} {t : ℕ}
    (hF : D.IsOutBranchingAt F v)
    (hmax : ∀ P : List V, D.IsDirectedPath P → P.head? = some v → P.length - 1 ≤ t) :
    ∀ w : V, F.outBranchingLevel v w ≤ t := by
  intro w
  obtain ⟨P, hP, hPlen⟩ := hF.exists_isDirectedPathFromTo_length_eq_sub (hF.reflTransGen_root w)
  have hP_D : D.IsDirectedPathFromTo P v w := hP.mono hF.le
  have hle : P.length - 1 ≤ t := hmax P hP_D.isDirectedPath hP_D.head?_eq
  rw [outBranchingLevel_self] at hPlen
  omega

/-- If `F` is an out-branching of a finite digraph `D` rooted at `v` whose levels are bounded above
by `t`, then `D` has at most `Fintype.card V * t` back arcs with respect to `F`. -/
theorem backArcCount_le_card_mul_of_level_le {V : Type*} [Fintype V] {D F : Digraph V} {v : V}
    {t : ℕ} (hF : D.IsOutBranchingAt F v) (hlvl : ∀ w : V, F.outBranchingLevel v w ≤ t) :
    backArcCount D F v ≤ Fintype.card V * t := by
  classical
  rw [backArcCount_eq_sum hF]
  have hfib : ∀ u : V, {w : V | D.Adj u w ∧ F.IsBackArc u w}.ncard ≤ t := fun u ↦ by
    let S : Finset V := {w : V | D.Adj u w ∧ F.IsBackArc u w}
    have hncard : {w : V | D.Adj u w ∧ F.IsBackArc u w}.ncard = #S := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
    have hmaps : Set.MapsTo (F.outBranchingLevel v) (S : Set V)
        (Finset.range (F.outBranchingLevel v u) : Set ℕ) := by
      intro w hw
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.coe_range, Set.mem_Iio] at hw ⊢
      exact (hF.isBackArc_iff_reflTransGen_and_level_lt.mp hw.2).2
    have hinj : Set.InjOn (F.outBranchingLevel v) (S : Set V) := by
      intro w₁ hw₁ w₂ hw₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hF.eq_of_reflTransGen_and_outBranchingLevel_eq
        hw₁.2.reflTransGen hw₂.2.reflTransGen heq
    have hle : #S ≤ #(Finset.range (F.outBranchingLevel v u)) :=
      Finset.card_le_card_of_injOn (F.outBranchingLevel v) hmaps hinj
    rw [hncard]
    exact hle.trans ((Finset.card_range _).le.trans (hlvl u))
  calc
    ∑ u : V, {w : V | D.Adj u w ∧ F.IsBackArc u w}.ncard
        ≤ ∑ _u : V, t := Finset.sum_le_sum fun u _ ↦ hfib u
    _ = Fintype.card V * t := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- In a finite digraph `D` with a final out-branching `F` rooted at `v` whose levels satisfy
`∀ w, F.outBranchingLevel v w ≤ t`, the incoming cut into every level prefix
`levelPrefixFinset F v i` has cardinality at most
`∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F v (i + j)).card`. -/
theorem inCutArcCount_levelPrefix_le_of_level_le {V : Type*} [Fintype V] {D F : Digraph V} {v : V}
    {t : ℕ} (hF : D.IsFinalOutBranchingAt F v) (hlvl : ∀ w : V, F.outBranchingLevel v w ≤ t)
    (i : ℕ) :
    D.inCutArcCount (levelPrefixFinset F v i) ≤
      ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F v (i + j)).card := by
  classical
  let S : Finset V := levelPrefixFinset F v i
  rw [inCutArcCount_eq_card_filter]
  let Cut : Finset (V × V) := {p : V × V | p.1 ∉ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2}
  let Y : V → Finset V := fun x ↦ {y : V | y ∈ S ∧ D.Adj x y}
  have hsub : Cut ⊆ (Finset.Icc 1 t).biUnion fun j ↦
      (levelSetFinset F v (i + j)).biUnion fun x ↦ (Y x).image fun y ↦ (x, y) := by
    intro ⟨x, y⟩ hp
    simp only [Cut, S, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_levelPrefixFinset_iff, not_le] at hp
    obtain ⟨hx_gt, hy_le, hxy⟩ := hp
    have hx_le : F.outBranchingLevel v x ≤ t := hlvl x
    refine Finset.mem_biUnion.mpr ⟨F.outBranchingLevel v x - i,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨x, mem_levelSetFinset_iff.mpr (by omega), ?_⟩
    exact Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, mem_levelPrefixFinset_iff.mpr hy_le, hxy⟩, rfl⟩
  have hcard_Y : ∀ j ∈ Finset.Icc 1 t, ∀ x ∈ levelSetFinset F v (i + j),
      #(Y x) ≤ t + 1 - j := by
    intro j hj x hx
    obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
    have hx_lvl : F.outBranchingLevel v x = i + j := mem_levelSetFinset_iff.mp hx
    have hx_le : F.outBranchingLevel v x ≤ t := hlvl x
    have hmaps : Set.MapsTo (F.outBranchingLevel v) (Y x : Set V)
        (Finset.Icc 0 i : Set ℕ) := by
      intro y hy
      simp only [Y, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_levelPrefixFinset_iff, Finset.coe_Icc, Set.mem_Icc] at hy ⊢
      exact ⟨Nat.zero_le _, hy.1⟩
    have hinj : Set.InjOn (F.outBranchingLevel v) (Y x : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hlvl_eq
      simp only [Y, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_levelPrefixFinset_iff] at hy₁ hy₂
      have hback₁ : F.IsBackArc x y₁ :=
        isFinalOutBranchingAt_upper_to_lower_isBackArc hF hy₁.2 (by omega)
      have hback₂ : F.IsBackArc x y₂ :=
        isFinalOutBranchingAt_upper_to_lower_isBackArc hF hy₂.2 (by omega)
      exact hF.isOutBranchingAt.eq_of_reflTransGen_and_outBranchingLevel_eq
        hback₁.reflTransGen hback₂.reflTransGen hlvl_eq
    have hle_icc : #(Y x) ≤ #(Finset.Icc 0 i) :=
      Finset.card_le_card_of_injOn (F.outBranchingLevel v) hmaps hinj
    rw [Nat.card_Icc] at hle_icc
    omega
  calc
    #Cut ≤ ∑ j ∈ Finset.Icc 1 t,
        #((levelSetFinset F v (i + j)).biUnion fun x ↦ (Y x).image fun y ↦ (x, y)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc 1 t,
        ∑ x ∈ levelSetFinset F v (i + j), #((Y x).image fun y ↦ (x, y)) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc 1 t, ∑ x ∈ levelSetFinset F v (i + j), #(Y x) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ j ∈ Finset.Icc 1 t, ∑ _x ∈ levelSetFinset F v (i + j), (t + 1 - j) :=
      Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun x hx ↦ hcard_Y j hj x hx
    _ = ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F v (i + j)).card := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- In a finite Eulerian digraph `D` with a final out-branching `F` rooted at `v` whose levels
satisfy `∀ w, F.outBranchingLevel v w ≤ t`, the forward-arc count is bounded by
`2 * forwardArcCount D F v ≤ Fintype.card V * t * (t + 1)` (and hence
`(forwardArcCount D F v : ℝ) ≤ |V| * t * (t + 1) / 2`). -/
theorem forwardArcCount_le_card_mul_tri_of_level_le {V : Type*} [Fintype V] {D F : Digraph V}
    {v : V} {t : ℕ} (hEul : D.IsEulerian) (hF : D.IsFinalOutBranchingAt F v)
    (hlvl : ∀ w : V, F.outBranchingLevel v w ≤ t) :
    2 * forwardArcCount D F v ≤ Fintype.card V * t * (t + 1) ∧
      (forwardArcCount D F v : ℝ) ≤ (Fintype.card V : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / 2 :=
  forwardArcCount_le_card_mul_tri_of_cut_bound hEul hF fun i _ ↦
    inCutArcCount_levelPrefix_le_of_level_le hF hlvl i

end LongestPathAndLevelBounds

section DirectedPathBoundTheorem

/-- Every loopless finite Eulerian digraph `D` on `n` vertices with average out-degree `d`
contains, from any prescribed vertex `v`, a simple directed path `P` starting at `v` of arc-length
`P.length - 1 ≥ √(2d) - 3/2`. -/
theorem exists_isDirectedPath_length_ge_of_isEulerian {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hEul : D.IsEulerian) {n : ℕ} (hn : Fintype.card V = n)
    {d : ℝ} (hd : D.avgOutDegree = d) (v : V) :
    ∃ P : List V, D.IsDirectedPath P ∧ P.head? = some v ∧
      Real.sqrt (2 * d) - 3 / 2 ≤ ((P.length - 1 : ℕ) : ℝ) := by
  obtain ⟨P, hP, hPhead, hPmax⟩ := exists_longest_isDirectedPath_from D v
  let t : ℕ := P.length - 1
  obtain ⟨F, hF⟩ := hEul.isStronglyConnected.exists_isFinalOutBranchingAt hloop v
  have hlvl : ∀ w : V, F.outBranchingLevel v w ≤ t :=
    outBranchingLevel_le_of_maxPathLength hF.isOutBranchingAt hPmax
  have hback : backArcCount D F v ≤ n * t := by
    rw [← hn]
    exact backArcCount_le_card_mul_of_level_le hF.isOutBranchingAt hlvl
  have hfwd : 2 * forwardArcCount D F v ≤ n * t * (t + 1) := by
    rw [← hn]
    exact (forwardArcCount_le_card_mul_tri_of_level_le hEul hF hlvl).1
  have harc : D.arcCount = forwardArcCount D F v + backArcCount D F v :=
    arcCount_eq_forwardArcCount_add_backArcCount hF
  have h2arc : 2 * D.arcCount ≤ n * (t ^ 2 + 3 * t) := by
    have hmul : n * t * (t + 1) + 2 * (n * t) = n * (t ^ 2 + 3 * t) := by ring
    omega
  have : Nonempty V := ⟨v⟩
  have hcard_mul : (n : ℝ) * d = (D.arcCount : ℝ) := by
    rw [← hn, ← hd]
    exact card_mul_avgOutDegree D
  have hn_pos : 0 < n := hn ▸ Fintype.card_pos
  have h2real : 2 * (n : ℝ) * d ≤ (n : ℝ) * ((t : ℝ) ^ 2 + 3 * (t : ℝ)) := by
    have hcast : (2 * D.arcCount : ℝ) ≤ ((n * (t ^ 2 + 3 * t) : ℕ) : ℝ) := by
      exact_mod_cast h2arc
    push_cast at hcast
    linarith
  exact ⟨P, hP, hPhead, real_sqrt_two_mul_sub_three_halves_le hn_pos h2real⟩

/-- Every loopless finite Eulerian digraph `D` admits, from any prescribed starting vertex `v`, a
simple directed path `P` starting at `v` whose arc-length `P.length - 1` is at least
`√(2 * D.avgOutDegree) - 3/2`. -/
theorem exists_isDirectedPath_length_ge_from {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hEul : D.IsEulerian) (v : V) :
    ∃ P : List V, D.IsDirectedPath P ∧ P.head? = some v ∧
      Real.sqrt (2 * D.avgOutDegree) - 3 / 2 ≤ ((P.length - 1 : ℕ) : ℝ) :=
  exists_isDirectedPath_length_ge_of_isEulerian hloop hEul rfl rfl v

/-- `TauCeti.ArrowWalk` formulation: every loopless finite Eulerian digraph `D` admits, from any
prescribed starting vertex `v`, a simple directed walk `p` (`p.IsPath`) starting at `v` of length
at least `√(2 * D.avgOutDegree) - 3/2`. -/
theorem exists_arrowWalk_isPath_length_ge_from {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hEul : D.IsEulerian) (v : V) :
    ∃ (w : V) (p : TauCeti.ArrowWalk D.AdjHom v w), p.IsPath ∧
      Real.sqrt (2 * D.avgOutDegree) - 3 / 2 ≤ (p.length : ℝ) := by
  obtain ⟨P, hP, hPhead, hlen⟩ := exists_isDirectedPath_length_ge_from hloop hEul v
  let w : V := P.getLast hP.ne_nil
  let p : TauCeti.ArrowWalk D.AdjHom v w :=
    (D.arrowWalkEquiv v w).symm ⟨P, hP.isChain, hPhead, List.getLast?_eq_some_getLast hP.ne_nil⟩
  have hp_vert : p.vertices = P :=
    vertices_arrowWalkEquiv_symm_apply
      ⟨P, hP.isChain, hPhead, List.getLast?_eq_some_getLast hP.ne_nil⟩
  have hp_path : p.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, hp_vert]
    exact hP.nodup
  have hp_len : p.length = P.length - 1 := by
    have hplen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v w p
    rw [hp_vert] at hplen
    omega
  exact ⟨w, p, hp_path, hp_len ▸ hlen⟩

end DirectedPathBoundTheorem

section Witnesses

/-- Non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` is loopless and Eulerian with
`avgOutDegree = 3`, and from `0` admits the simple directed path `[0, 1, 2, 3]` of arc-length
`3 ≥ √6 - 3/2`. -/
theorem loopless_top_fin_four_path_witness :
    (⊤ : Digraph (Fin 4)).loopless.IsLoopless ∧
      (⊤ : Digraph (Fin 4)).loopless.IsEulerian ∧
      (⊤ : Digraph (Fin 4)).loopless.avgOutDegree = 3 ∧
      (⊤ : Digraph (Fin 4)).loopless.IsDirectedPath ([0, 1, 2, 3] : List (Fin 4)) ∧
      ([0, 1, 2, 3] : List (Fin 4)).head? = some 0 ∧
      ([0, 1, 2, 3] : List (Fin 4)).length - 1 = 3 ∧
      Real.sqrt (2 * (⊤ : Digraph (Fin 4)).loopless.avgOutDegree) - 3 / 2 ≤
        ((([0, 1, 2, 3] : List (Fin 4)).length - 1 : ℕ) : ℝ) := by
  let D : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
  let P : List (Fin 4) := [0, 1, 2, 3]
  have hout : ∀ v : Fin 4, D.outDegree v = 3 := fun v ↦ by
    rw [outDegree_def]
    have hset : D.outNeighborSet v = ({v} : Set (Fin 4))ᶜ := by
      ext w
      simp only [D, mem_outNeighborSet_iff, loopless_adj, top_adj, true_and,
        Set.mem_compl_iff, Set.mem_singleton_iff, ne_comm]
    rw [hset, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]
  have havg : D.avgOutDegree = 3 := by
    dsimp only [Digraph.avgOutDegree]
    rw [avgOutDegree_def, Fintype.card_fin]
    have hsum : ∑ v : Fin 4, (D.outDegree v : ℝ) = 12 := by
      calc
        ∑ v : Fin 4, (D.outDegree v : ℝ) = ∑ _v : Fin 4, (3 : ℝ) :=
          Finset.sum_congr rfl fun v _ ↦ by simp [hout v]
        _ = 12 := by norm_num
    rw [hsum]
    norm_num
  have hchain : P.IsChain D.Adj := by
    simp only [D, P, List.isChain_cons_cons, List.isChain_singleton, loopless_adj, top_adj,
      true_and]
    decide
  have hpath : D.IsDirectedPath P :=
    isDirectedPath_iff.mpr ⟨List.cons_ne_nil _ _, by decide, hchain⟩
  have hsqrt : Real.sqrt (2 * D.avgOutDegree) - 3 / 2 ≤ ((P.length - 1 : ℕ) : ℝ) := by
    have hlen : ((P.length - 1 : ℕ) : ℝ) = 3 := by norm_num [P]
    rw [havg, hlen]
    have hsq : Real.sqrt (2 * 3) ≤ 3 + 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  exact ⟨isLoopless_loopless ⊤, isEulerian_loopless_top, havg, hpath, rfl, rfl, hsqrt⟩

/-- Boundary witness on `Fin 1` (`n = 1`, `d = 0`): `(⊥ : Digraph (Fin 1))` is loopless and
Eulerian with `avgOutDegree = 0` and singleton directed path `[0]` of arc-length
`0 ≥ √0 - 3/2 = -3/2`. -/
theorem bot_fin_one_path_witness :
    (⊥ : Digraph (Fin 1)).IsLoopless ∧
      (⊥ : Digraph (Fin 1)).IsEulerian ∧
      (⊥ : Digraph (Fin 1)).avgOutDegree = 0 ∧
      (⊥ : Digraph (Fin 1)).IsDirectedPath ([0] : List (Fin 1)) ∧
      ([0] : List (Fin 1)).head? = some 0 ∧
      ([0] : List (Fin 1)).length - 1 = 0 ∧
      Real.sqrt (2 * (⊥ : Digraph (Fin 1)).avgOutDegree) - 3 / 2 ≤
        ((([0] : List (Fin 1)).length - 1 : ℕ) : ℝ) := by
  have hsqrt : Real.sqrt (2 * (⊥ : Digraph (Fin 1)).avgOutDegree) - 3 / 2 ≤
      ((([0] : List (Fin 1)).length - 1 : ℕ) : ℝ) := by
    simp only [avgOutDegree_eq_arcCount_div, arcCount_bot, Nat.cast_zero, zero_div, mul_zero,
      Real.sqrt_zero, List.length_singleton, Nat.sub_self]
    norm_num
  exact ⟨isLoopless_bot, isEulerian_of_subsingleton ⊥,
    by simp [avgOutDegree_eq_arcCount_div], isDirectedPath_singleton ⊥ 0, rfl, rfl, hsqrt⟩

end Witnesses

end Papers.arxiv_2510_26426
