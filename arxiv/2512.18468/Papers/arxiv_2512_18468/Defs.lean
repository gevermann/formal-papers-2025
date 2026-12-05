module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Berend, Michael D. Boshernitzan, "A
   cop-robber game on metric graphs", arXiv:2512.18468, https://arxiv.org/abs/2512.18468v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Berend and Michael D. Boshernitzan,
"A cop-robber game on metric graphs", arXiv:2512.18468 (v1), https://arxiv.org/abs/2512.18468v1.
Original paper copyright (c) 2025 Daniel Berend and Michael D. Boshernitzan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2512_18468/README.md.
-/

public import PaperLib.Analysis.MetricGraph.Gluing

/-!
# Continuous-Time Cop–Robber Game and Critical Speed on Metric Graphs

This module develops the foundational definitions and structural properties for the continuous-time
zero-visibility cop–robber pursuit–evasion game on metric graphs introduced by Daniel Berend and
Michael D. Boshernitzan (`arXiv:2512.18468v1`, Sections 1–2):

1. **Compactness bridges and topological characterization**: automatic `Fact` bridges from
   `MetricGraph.IsCompactGraph` to `MetricGraph.HasPosInfEdgeLen` and `CompactSpace G.Point`,
   canonical `Fact` instances for `trivialTree`, `segmentGraph`, `bouquetGraph`, `cycleGraph`,
   pointed wedge sums, leaf attachments, and interior edge subdivisions, and the equivalence
   `CompactSpace G.Point ↔ G.IsCompactGraph` on connected graphs with positive infimal edge length.
2. **Refined critical speed carrier**: `CriticalSpeed` encoding achieved thresholds $s$
   (`CriticalSpeed.exact s`) and unachieved infimal thresholds $s^+$ (`CriticalSpeed.plus s`) with
   their linear order $s_1 < s_1^+ < s_2$ for $s_1 < s_2$.
3. **Strategies, capture, winning speeds, and critical speed**: `IsCopStrategy`, `IsRobberStrategy`,
   `Captures`, `IsWinningStrategy`, `IsWinningTime` (including its `Set.Icc 0 T` subtype
   characterization), `winningTimes`, `HasWinningSpeed`, speed/time monotonicity, positivity of
   winning speeds and times on nontrivial graphs, and `criticalSpeed` valued in
   `WithTop CriticalSpeed` together with its Galois characterizations.
4. **Retract monotonicity, isometric invariance, disconnectedness, and elementary benchmarks**:
   transfer of winning strategies across $1$-Lipschitz retracts, invariance under global point
   isometries and combinatorial isomorphisms `MetricGraph.CombIso`, impossibility of capture by a
   continuous trajectory on a non-preconnected space, and the exact critical speeds
   $s^*(\mathcal{T}_0) = 0$ and $s^*(\mathcal{I}_L) = 0^+$.

## Main declarations

- `instFactHasPosInfEdgeLenOfIsCompactGraph`, `instCompactSpacePointOfIsCompactGraph`,
  `compactSpace_point_iff_isCompactGraph`: compactness bridges and metric-topological
  characterization of `MetricGraph.IsCompactGraph`.
- `CriticalSpeed`, `CriticalSpeed.exact`, `CriticalSpeed.plus`, `CriticalSpeed.equivLex`,
  `CriticalSpeed.instLinearOrder`: refined critical speed type and order API.
- `IsCopStrategy`, `IsRobberStrategy`, `Captures`, `IsWinningStrategy`, `IsWinningTime`,
  `isWinningTime_iff_subtype`, `winningTimes`, `HasWinningSpeed`, `criticalSpeed`:
  continuous-time cop–robber game predicates and critical speed $s^*(G)$.
- `IsWinningStrategy.of_lipschitz_retract`, `criticalSpeed_le_of_lipschitz_retract`,
  `criticalSpeed_eq_of_isometryEquiv`, `criticalSpeed_eq_of_combIso`: $1$-Lipschitz retract
  monotonicity and isometric invariance.
- `not_exists_continuous_capture_of_not_preconnectedSpace`,
  `exists_const_lipschitzOnWith_evade_of_not_preconnectedSpace`, `criticalSpeed_trivialTree`,
  `criticalSpeed_segmentGraph`: disconnectedness evasion and exact benchmarks for a point and a
  path.

## Source correspondence

- `arXiv:2512.18468v1`, Section 1 (Introduction): `IsCopStrategy`, `IsRobberStrategy`, `Captures`,
  `IsWinningStrategy`, `IsWinningTime`, `HasWinningSpeed`, `CriticalSpeed`, `criticalSpeed`,
  `criticalSpeed_trivialTree`, `criticalSpeed_segmentGraph`.
- `arXiv:2512.18468v1`, Section 2:
  `compactSpace_point_iff_isCompactGraph`, `criticalSpeed_eq_of_combIso`,
  `criticalSpeed_eq_of_isometryEquiv`, `not_exists_continuous_capture_of_not_preconnectedSpace`,
  `exists_const_lipschitzOnWith_evade_of_not_preconnectedSpace`, `CriticalSpeed.instLinearOrder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18468

open MetricGraph

/-! ### 1. Compactness Typeclass Bridges and Topological Characterization -/

section CompactnessBridges

/-- Every combinatorially compact metric multigraph has positive infimal bounded-edge length. -/
scoped instance instFactHasPosInfEdgeLenOfIsCompactGraph {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsCompactGraph] : Fact G.HasPosInfEdgeLen := by
  have ⟨_, _⟩ := G.isCompactGraph_iff.mp Fact.out
  exact ⟨G.hasPosInfEdgeLen_of_finite⟩

/-- The point carrier of any connected, combinatorially compact metric multigraph is compact. -/
noncomputable scoped instance instCompactSpacePointOfIsCompactGraph {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] [Fact G.IsCompactGraph] :
    CompactSpace G.Point :=
  G.compactSpace_of_isCompactGraph

/-- `Fact` instance witnessing combinatorial compactness of `trivialTree`. -/
scoped instance instFactIsCompactGraphTrivialTree : Fact trivialTree.IsCompactGraph :=
  ⟨isCompactGraph_trivialTree⟩

/-- `Fact` instance witnessing combinatorial compactness of `segmentGraph L hL`. -/
scoped instance instFactIsCompactGraphSegmentGraph (L : ℝ) (hL : 0 < L) :
    Fact (segmentGraph L hL).IsCompactGraph :=
  ⟨isCompactGraph_segmentGraph L hL⟩

/-- `Fact` instance witnessing combinatorial compactness of `bouquetGraph m ℓ hℓ`. -/
scoped instance instFactIsCompactGraphBouquetGraph (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    Fact (bouquetGraph m ℓ hℓ).IsCompactGraph :=
  ⟨isCompactGraph_bouquetGraph m ℓ hℓ⟩

/-- `Fact` instance witnessing combinatorial compactness of `cycleGraph L hL`. -/
scoped instance instFactIsCompactGraphCycleGraph (L : ℝ) (hL : 0 < L) :
    Fact (cycleGraph L hL).IsCompactGraph :=
  ⟨isCompactGraph_cycleGraph L hL⟩

/-- `Fact` instance witnessing combinatorial compactness of `pointedWedge`. -/
scoped instance instFactIsCompactGraphPointedWedge {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂) (v₁ : V₁) (v₂ : V₂)
    [Fact G₁.IsCompactGraph] [Fact G₂.IsCompactGraph] :
    Fact (G₁.pointedWedge G₂ v₁ v₂).IsCompactGraph :=
  ⟨isCompactGraph_pointedWedge G₁ G₂ v₁ v₂ Fact.out Fact.out⟩

/-- `Fact` instance witnessing connectedness of `pointedWedgeRayless`. -/
scoped instance instFactIsConnectedPointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty) (v₁ : V₁) (v₂ : V₂)
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    Fact (G₁.pointedWedgeRayless G₂ v₁ v₂).IsConnected :=
  ⟨isConnected_pointedWedgeRayless G₁ G₂ v₁ v₂ Fact.out Fact.out⟩

/-- `Fact` instance witnessing combinatorial compactness of `pointedWedgeRayless`. -/
scoped instance instFactIsCompactGraphPointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty) (v₁ : V₁) (v₂ : V₂)
    [Fact G₁.IsCompactGraph] [Fact G₂.IsCompactGraph] :
    Fact (G₁.pointedWedgeRayless G₂ v₁ v₂).IsCompactGraph :=
  ⟨isCompactGraph_pointedWedgeRayless G₁ G₂ v₁ v₂ Fact.out Fact.out⟩

/-- `Fact` instance witnessing connectedness of `attachLeafSegment`. -/
scoped instance instFactIsConnectedAttachLeafSegment {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v₀ : V) (L : ℝ) (hL : 0 < L) [Fact G.IsPreconnected] :
    Fact (G.attachLeafSegment v₀ L hL).IsConnected :=
  ⟨isConnected_attachLeafSegment G v₀ L hL Fact.out⟩

/-- `Fact` instance witnessing combinatorial compactness of `attachLeafSegment`. -/
scoped instance instFactIsCompactGraphAttachLeafSegment {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v₀ : V) (L : ℝ) (hL : 0 < L) [Fact G.IsCompactGraph] :
    Fact (G.attachLeafSegment v₀ L hL).IsCompactGraph :=
  ⟨isCompactGraph_attachLeafSegment G v₀ L hL Fact.out⟩

/-- `Fact` instance witnessing combinatorial compactness of `subdivideEdge`. -/
scoped instance instFactIsCompactGraphSubdivideEdge {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))
    [Fact G.IsCompactGraph] : Fact (G.subdivideEdge e₀ t₀ ht₀).IsCompactGraph :=
  ⟨isCompactGraph_subdivideEdge G e₀ t₀ ht₀ Fact.out⟩

/-- On a connected metric multigraph with positive infimal bounded-edge length, the point carrier
`G.Point` is compact if and only if `G` has finitely many bounded edges and no unbounded rays. -/
theorem compactSpace_point_iff_isCompactGraph {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] [Fact G.HasPosInfEdgeLen] :
    CompactSpace G.Point ↔ G.IsCompactGraph := by
  refine ⟨fun hcomp ↦ G.isCompactGraph_iff.mpr ⟨?_, ?_⟩,
    fun h ↦ by have : Fact G.IsCompactGraph := ⟨h⟩; exact G.compactSpace_of_isCompactGraph⟩
  · obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := G.hasPosInfEdgeLen_iff.mp Fact.out
    have hmid_dist : ∀ {e₁ e₂ : BEdge}, e₁ ≠ e₂ →
        ℓ₀ / 2 ≤ dist (G.edgeMidpoint e₁) (G.edgeMidpoint e₂) := by
      intro e₁ e₂ hne
      let s₁ : Set.Ioo (0 : ℝ) (G.edgeLen e₁) :=
        ⟨G.edgeLen e₁ / 2, by linarith [G.edgeLen_pos e₁], by linarith [G.edgeLen_pos e₁]⟩
      have hs₁ : G.edgeMidpoint e₁ = .edge e₁ s₁ := G.edgeMidpoint_def e₁
      have hy₂ : G.edgeMidpoint e₂ ∈ G.openEdgeSet e₂ := by
        rw [G.edgeMidpoint_def e₂]
        exact G.edge_mem_openEdgeSet e₂ _
      have hnot : G.edgeMidpoint e₂ ∉ G.openEdgeSet e₁ :=
        Set.disjoint_right.mp (G.disjoint_openEdgeSet hne) hy₂
      have hmin := G.min_le_dist_edge_of_notMem_openEdgeSet e₁ s₁ hnot
      rw [← hs₁] at hmin
      have heq : min s₁.1 (G.edgeLen e₁ - s₁.1) = G.edgeLen e₁ / 2 := by
        change min (G.edgeLen e₁ / 2) (G.edgeLen e₁ - G.edgeLen e₁ / 2) = G.edgeLen e₁ / 2
        rw [show G.edgeLen e₁ - G.edgeLen e₁ / 2 = G.edgeLen e₁ / 2 by ring, min_self]
      linarith [hℓ₀ e₁]
    have htb : TotallyBounded (Set.univ : Set G.Point) :=
      (isCompact_univ : IsCompact (Set.univ : Set G.Point)).totallyBounded
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (ℓ₀ / 4) (by linarith)
    have hmem : ∀ e : BEdge, ∃ y : t, G.edgeMidpoint e ∈ Metric.ball y.1 (ℓ₀ / 4) := by
      intro e
      obtain ⟨y, hyt, hyb⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ (G.edgeMidpoint e)))
      exact ⟨⟨y, hyt⟩, hyb⟩
    choose center hcenter using hmem
    have hinj : Function.Injective center := by
      intro e₁ e₂ hc
      by_contra hne
      have hd := hmid_dist hne
      have hb₁ : dist (G.edgeMidpoint e₁) (center e₁).1 < ℓ₀ / 4 := Metric.mem_ball.mp (hcenter e₁)
      have hb₂ : dist (G.edgeMidpoint e₂) (center e₁).1 < ℓ₀ / 4 := by
        rw [hc]; exact Metric.mem_ball.mp (hcenter e₂)
      have htri : dist (G.edgeMidpoint e₁) (G.edgeMidpoint e₂) ≤
          dist (G.edgeMidpoint e₁) (center e₁).1 + dist (center e₁).1 (G.edgeMidpoint e₂) :=
        dist_triangle _ _ _
      rw [dist_comm (center e₁).1 (G.edgeMidpoint e₂)] at htri
      linarith
    have : Finite t := ht_fin.to_subtype
    exact Finite.of_injective center hinj
  · refine ⟨fun r ↦ ?_⟩
    have hbd : Bornology.IsBounded (Set.univ : Set G.Point) :=
      (isCompact_univ : IsCompact (Set.univ : Set G.Point)).isBounded
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbd
    let u : ℝ := max 0 C + 1
    have hu0 : 0 ≤ u := by linarith [le_max_left (0 : ℝ) C]
    have hdist := G.dist_rayMap_eq_abs_sub r le_rfl hu0
    rw [sub_zero, abs_of_nonneg hu0] at hdist
    have hle := hC (Set.mem_univ (G.rayMap r 0)) (Set.mem_univ (G.rayMap r u))
    linarith [le_max_right (0 : ℝ) C]

end CompactnessBridges

/-! ### 2. Refined Critical Speed Carrier -/

/-- Refined critical speed value of the form $s$ (`isPlus = false`, infimum attained) or $s^+$
(`isPlus = true`, infimum not attained), ordered lexicographically so that $s_1 < s_1^+ < s_2$
whenever $s_1 < s_2$. -/
@[ext]
structure CriticalSpeed where
  /-- Underlying real speed threshold. -/
  val : ℝ
  /-- Strictness flag distinguishing $s^+$ (`true`) from $s$ (`false`). -/
  isPlus : Bool

namespace CriticalSpeed

/-- Exact critical speed $s$, indicating that the threshold speed $s$ itself is winning. -/
def exact (s : ℝ) : CriticalSpeed := ⟨s, false⟩
lemma exact_def (s : ℝ) : exact s = ⟨s, false⟩ := rfl
@[simp, grind =] lemma exact_val (s : ℝ) : (exact s).val = s := rfl
@[simp, grind =] lemma exact_isPlus (s : ℝ) : (exact s).isPlus = false := rfl

/-- Strict right-limit critical speed $s^+$, indicating that speeds strictly above $s$ are winning
while $s$ itself is not. -/
def plus (s : ℝ) : CriticalSpeed := ⟨s, true⟩
lemma plus_def (s : ℝ) : plus s = ⟨s, true⟩ := rfl
@[simp, grind =] lemma plus_val (s : ℝ) : (plus s).val = s := rfl
@[simp, grind =] lemma plus_isPlus (s : ℝ) : (plus s).isPlus = true := rfl

/-- Every `CriticalSpeed` is either `exact c.val` or `plus c.val`. -/
theorem eq_exact_or_eq_plus (c : CriticalSpeed) : c = exact c.val ∨ c = plus c.val := by
  cases h : c.isPlus
  · left; ext <;> simp [h]
  · right; ext <;> simp [h]

/-- Equivalence between `CriticalSpeed` and the lexicographic product `ℝ ×ₗ Bool`. -/
def equivLex : CriticalSpeed ≃ ℝ ×ₗ Bool where
  toFun c := toLex (c.val, c.isPlus)
  invFun p := ⟨(ofLex p).1, (ofLex p).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivLex_def (c : CriticalSpeed) : equivLex c = toLex (c.val, c.isPlus) := rfl
@[simp, grind =] lemma equivLex_apply (c : CriticalSpeed) :
    equivLex c = toLex (c.val, c.isPlus) := rfl
@[simp, grind =] lemma equivLex_symm_apply (p : ℝ ×ₗ Bool) :
    equivLex.symm p = ⟨(ofLex p).1, (ofLex p).2⟩ := rfl

/-- Lexicographic linear order on `CriticalSpeed` lifted along `equivLex`. -/
noncomputable instance instLinearOrder : LinearOrder CriticalSpeed :=
  LinearOrder.lift' equivLex equivLex.injective

/-- Characterization of `≤` on `CriticalSpeed`. -/
theorem le_iff {c₁ c₂ : CriticalSpeed} :
    c₁ ≤ c₂ ↔ c₁.val < c₂.val ∨ (c₁.val = c₂.val ∧ (c₁.isPlus → c₂.isPlus)) := by
  change equivLex c₁ ≤ equivLex c₂ ↔ _
  rw [equivLex_apply, equivLex_apply, Prod.Lex.toLex_le_toLex]; dsimp only
  refine or_congr_right (and_congr_right fun _ ↦ ?_)
  cases c₁.isPlus <;> cases c₂.isPlus <;> decide

/-- Characterization of `<` on `CriticalSpeed`. -/
theorem lt_iff {c₁ c₂ : CriticalSpeed} :
    c₁ < c₂ ↔ c₁.val < c₂.val ∨ (c₁.val = c₂.val ∧ c₁.isPlus = false ∧ c₂.isPlus = true) := by
  change equivLex c₁ < equivLex c₂ ↔ _
  rw [equivLex_apply, equivLex_apply, Prod.Lex.toLex_lt_toLex]; dsimp only
  refine or_congr_right (and_congr_right fun _ ↦ ?_)
  cases c₁.isPlus <;> cases c₂.isPlus <;> decide

@[simp, grind =] theorem exact_le_exact_iff {s₁ s₂ : ℝ} : exact s₁ ≤ exact s₂ ↔ s₁ ≤ s₂ := by
  rw [le_iff]; simp [le_iff_lt_or_eq]
@[simp, grind =] theorem exact_lt_exact_iff {s₁ s₂ : ℝ} : exact s₁ < exact s₂ ↔ s₁ < s₂ := by
  rw [lt_iff]; simp
@[simp, grind =] theorem plus_le_plus_iff {s₁ s₂ : ℝ} : plus s₁ ≤ plus s₂ ↔ s₁ ≤ s₂ := by
  rw [le_iff]; simp [le_iff_lt_or_eq]
@[simp, grind =] theorem plus_lt_plus_iff {s₁ s₂ : ℝ} : plus s₁ < plus s₂ ↔ s₁ < s₂ := by
  rw [lt_iff]; simp
@[simp, grind =] theorem exact_le_plus_iff {s₁ s₂ : ℝ} : exact s₁ ≤ plus s₂ ↔ s₁ ≤ s₂ := by
  rw [le_iff]; simp [le_iff_lt_or_eq]
@[simp, grind =] theorem exact_lt_plus_iff {s₁ s₂ : ℝ} : exact s₁ < plus s₂ ↔ s₁ ≤ s₂ := by
  rw [lt_iff]; simp [le_iff_lt_or_eq]

/-- For every real speed $s$, `exact s` is strictly less than `plus s`. -/
theorem exact_lt_plus_self (s : ℝ) : exact s < plus s := exact_lt_plus_iff.mpr le_rfl

@[simp, grind =] theorem plus_le_exact_iff {s₁ s₂ : ℝ} : plus s₁ ≤ exact s₂ ↔ s₁ < s₂ := by
  rw [le_iff]; simp
@[simp, grind =] theorem plus_lt_exact_iff {s₁ s₂ : ℝ} : plus s₁ < exact s₂ ↔ s₁ < s₂ := by
  rw [lt_iff]; simp
@[simp] theorem exact_inj {s₁ s₂ : ℝ} : exact s₁ = exact s₂ ↔ s₁ = s₂ :=
  ⟨fun h ↦ by simpa using congrArg val h, fun h ↦ congrArg exact h⟩
@[simp] theorem plus_inj {s₁ s₂ : ℝ} : plus s₁ = plus s₂ ↔ s₁ = s₂ :=
  ⟨fun h ↦ by simpa using congrArg val h, fun h ↦ congrArg plus h⟩
@[simp] theorem exact_ne_plus (s₁ s₂ : ℝ) : exact s₁ ≠ plus s₂ :=
  fun h ↦ by simpa using congrArg isPlus h
@[simp] theorem plus_ne_exact (s₁ s₂ : ℝ) : plus s₁ ≠ exact s₂ :=
  fun h ↦ by simpa using congrArg isPlus h

end CriticalSpeed

/-! ### 3. Cop–Robber Strategies, Capture, Winning Speeds, and Critical Speed -/

section GameDefs
variable {V BEdge Ray : Type*}

/-- An admissible cop strategy of maximal speed $s \ge 0$ on time horizon $[0, T]$ ($T \ge 0$) is a
path `f : ℝ → G.Point` that is $s$-Lipschitz on `Set.Icc 0 T`. -/
def IsCopStrategy (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (s T : ℝ) (f : ℝ → G.Point) : Prop :=
  0 ≤ s ∧ 0 ≤ T ∧ LipschitzOnWith s.toNNReal f (Set.Icc 0 T)

lemma isCopStrategy_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (s T : ℝ) (f : ℝ → G.Point) :
    IsCopStrategy G s T f = (0 ≤ s ∧ 0 ≤ T ∧ LipschitzOnWith s.toNNReal f (Set.Icc 0 T)) := rfl

@[grind =] lemma isCopStrategy_iff {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {s T : ℝ} {f : ℝ → G.Point} :
    IsCopStrategy G s T f ↔ 0 ≤ s ∧ 0 ≤ T ∧ LipschitzOnWith s.toNNReal f (Set.Icc 0 T) := Iff.rfl

section CopStrategyAPI
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {s T : ℝ} {f : ℝ → G.Point}

/-- Every cop strategy has nonnegative speed bound $s \ge 0$. -/
theorem IsCopStrategy.speed_nonneg (hf : IsCopStrategy G s T f) : 0 ≤ s := hf.1

/-- Every cop strategy has nonnegative time horizon $T \ge 0$. -/
theorem IsCopStrategy.time_nonneg (hf : IsCopStrategy G s T f) : 0 ≤ T := hf.2.1

/-- Every cop strategy is `s.toNNReal`-Lipschitz on `Set.Icc 0 T`. -/
theorem IsCopStrategy.lipschitzOnWith (hf : IsCopStrategy G s T f) :
    LipschitzOnWith s.toNNReal f (Set.Icc 0 T) := hf.2.2

/-- Every cop strategy is continuous on `Set.Icc 0 T`. -/
theorem IsCopStrategy.continuousOn (hf : IsCopStrategy G s T f) :
    ContinuousOn f (Set.Icc 0 T) := hf.lipschitzOnWith.continuousOn

/-- Distance bound `dist (f t₁) (f t₂) ≤ s * |t₁ - t₂|` along a cop strategy on `[0, T]`. -/
theorem IsCopStrategy.dist_le (hf : IsCopStrategy G s T f)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    dist (f t₁) (f t₂) ≤ s * |t₁ - t₂| := by
  have h := hf.lipschitzOnWith.dist_le_mul t₁ ht₁ t₂ ht₂
  rwa [Real.coe_toNNReal s hf.speed_nonneg, Real.dist_eq] at h

/-- Metric characterization of `IsCopStrategy G s T f` in terms of `dist (f t₁) (f t₂)`. -/
theorem isCopStrategy_iff_dist :
    IsCopStrategy G s T f ↔
      0 ≤ s ∧ 0 ≤ T ∧ ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
        dist (f t₁) (f t₂) ≤ s * |t₁ - t₂| := by
  refine ⟨fun hf ↦ ⟨hf.speed_nonneg, hf.time_nonneg, fun _ ht₁ _ ht₂ ↦ hf.dist_le ht₁ ht₂⟩, ?_⟩
  rintro ⟨hs, hT, hdist⟩
  refine ⟨hs, hT, LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  simpa [Real.coe_toNNReal s hs, Real.dist_eq] using hdist t₁ ht₁ t₂ ht₂

end CopStrategyAPI

/-- An admissible robber strategy on time horizon $[0, T]$ ($T \ge 0$) is a path `g : ℝ → G.Point`
that is $1$-Lipschitz on `Set.Icc 0 T`. -/
def IsRobberStrategy (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (T : ℝ) (g : ℝ → G.Point) : Prop :=
  0 ≤ T ∧ LipschitzOnWith 1 g (Set.Icc 0 T)

lemma isRobberStrategy_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (T : ℝ) (g : ℝ → G.Point) :
    IsRobberStrategy G T g = (0 ≤ T ∧ LipschitzOnWith 1 g (Set.Icc 0 T)) := rfl

@[grind =] lemma isRobberStrategy_iff {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {T : ℝ} {g : ℝ → G.Point} :
    IsRobberStrategy G T g ↔ 0 ≤ T ∧ LipschitzOnWith 1 g (Set.Icc 0 T) := Iff.rfl

section RobberStrategyAPI
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {T : ℝ} {g : ℝ → G.Point}

/-- Every robber strategy has nonnegative time horizon $T \ge 0$. -/
theorem IsRobberStrategy.time_nonneg (hg : IsRobberStrategy G T g) : 0 ≤ T := hg.1

/-- Every robber strategy is `1`-Lipschitz on `Set.Icc 0 T`. -/
theorem IsRobberStrategy.lipschitzOnWith (hg : IsRobberStrategy G T g) :
    LipschitzOnWith 1 g (Set.Icc 0 T) := hg.2

/-- Every robber strategy is continuous on `Set.Icc 0 T`. -/
theorem IsRobberStrategy.continuousOn (hg : IsRobberStrategy G T g) :
    ContinuousOn g (Set.Icc 0 T) := hg.lipschitzOnWith.continuousOn

/-- Distance bound `dist (g t₁) (g t₂) ≤ |t₁ - t₂|` along a robber strategy on `[0, T]`. -/
theorem IsRobberStrategy.dist_le (hg : IsRobberStrategy G T g)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    dist (g t₁) (g t₂) ≤ |t₁ - t₂| := by
  simpa [Real.dist_eq] using hg.lipschitzOnWith.dist_le_mul t₁ ht₁ t₂ ht₂

/-- Metric characterization of `IsRobberStrategy G T g` in terms of `dist (g t₁) (g t₂)`. -/
theorem isRobberStrategy_iff_dist :
    IsRobberStrategy G T g ↔
      0 ≤ T ∧ ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, dist (g t₁) (g t₂) ≤ |t₁ - t₂| := by
  refine ⟨fun hg ↦ ⟨hg.time_nonneg, fun _ ht₁ _ ht₂ ↦ hg.dist_le ht₁ ht₂⟩, ?_⟩
  rintro ⟨hT, hdist⟩
  refine ⟨hT, LipschitzOnWith.mk_one fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  simpa [Real.dist_eq] using hdist t₁ ht₁ t₂ ht₂

/-- A stationary trajectory at any point `x : G.Point` is an admissible robber strategy for every
$T \ge 0$. -/
theorem isRobberStrategy_const (hT : 0 ≤ T) (x : G.Point) :
    IsRobberStrategy G T (fun _ ↦ x) :=
  isRobberStrategy_iff_dist.mpr ⟨hT, fun _ _ _ _ ↦ by simp⟩

end RobberStrategyAPI

/-- Cop trajectory `f` captures robber trajectory `g` by time `T` if `f t = g t` for some
`t ∈ Set.Icc 0 T`. -/
def Captures (G : MetricGraph V BEdge Ray) (T : ℝ) (f g : ℝ → G.Point) : Prop :=
  ∃ t ∈ Set.Icc 0 T, f t = g t

lemma captures_def (G : MetricGraph V BEdge Ray) (T : ℝ) (f g : ℝ → G.Point) :
    Captures G T f g = (∃ t ∈ Set.Icc 0 T, f t = g t) := rfl

@[simp, grind =] lemma captures_iff {G : MetricGraph V BEdge Ray} {T : ℝ} {f g : ℝ → G.Point} :
    Captures G T f g ↔ ∃ t ∈ Set.Icc 0 T, f t = g t := Iff.rfl

/-- A path `f` is a winning cop strategy of speed `s` on `[0, T]` if `f` is an admissible cop
strategy and captures every admissible robber strategy on `[0, T]`. -/
def IsWinningStrategy (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (s T : ℝ) (f : ℝ → G.Point) : Prop :=
  IsCopStrategy G s T f ∧ ∀ g : ℝ → G.Point, IsRobberStrategy G T g → Captures G T f g

lemma isWinningStrategy_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (s T : ℝ) (f : ℝ → G.Point) :
    IsWinningStrategy G s T f =
      (IsCopStrategy G s T f ∧ ∀ g : ℝ → G.Point, IsRobberStrategy G T g → Captures G T f g) :=
  rfl

@[grind =] lemma isWinningStrategy_iff {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {s T : ℝ} {f : ℝ → G.Point} :
    IsWinningStrategy G s T f ↔
      IsCopStrategy G s T f ∧ ∀ g : ℝ → G.Point, IsRobberStrategy G T g → Captures G T f g :=
  Iff.rfl

/-- Time `T` is a winning time at speed `s` on `G` if there exists a winning cop strategy of speed
`s` on `[0, T]`. -/
def IsWinningTime (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s T : ℝ) : Prop :=
  ∃ f : ℝ → G.Point, IsWinningStrategy G s T f

lemma isWinningTime_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s T : ℝ) :
    IsWinningTime G s T = ∃ f : ℝ → G.Point, IsWinningStrategy G s T f := rfl

@[grind =] lemma isWinningTime_iff {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {s T : ℝ} : IsWinningTime G s T ↔ ∃ f : ℝ → G.Point, IsWinningStrategy G s T f := Iff.rfl

section WinningStrategyAPI
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {s T : ℝ} {f : ℝ → G.Point}

/-- Underlying cop strategy of a winning strategy. -/
theorem IsWinningStrategy.isCopStrategy (hf : IsWinningStrategy G s T f) :
    IsCopStrategy G s T f := hf.1

/-- Capture guarantee of a winning strategy against any admissible robber strategy. -/
theorem IsWinningStrategy.captures (hf : IsWinningStrategy G s T f) {g : ℝ → G.Point}
    (hg : IsRobberStrategy G T g) : Captures G T f g := hf.2 g hg

/-- Nonnegativity of speed for a winning strategy. -/
theorem IsWinningStrategy.speed_nonneg (hf : IsWinningStrategy G s T f) : 0 ≤ s :=
  hf.isCopStrategy.speed_nonneg

/-- Nonnegativity of time horizon for a winning strategy. -/
theorem IsWinningStrategy.time_nonneg (hf : IsWinningStrategy G s T f) : 0 ≤ T :=
  hf.isCopStrategy.time_nonneg

/-- `IsWinningStrategy` depends only on the values of `f` on `Set.Icc 0 T`. -/
theorem IsWinningStrategy.congr {f₁ f₂ : ℝ → G.Point} (hf₁ : IsWinningStrategy G s T f₁)
    (heq : Set.EqOn f₁ f₂ (Set.Icc 0 T)) : IsWinningStrategy G s T f₂ := by
  refine ⟨isCopStrategy_iff_dist.mpr ⟨hf₁.speed_nonneg, hf₁.time_nonneg,
    fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [← heq ht₁, ← heq ht₂]
      exact hf₁.isCopStrategy.dist_le ht₁ ht₂⟩, fun g hg ↦ ?_⟩
  obtain ⟨t, ht, hcap⟩ := hf₁.captures hg
  exact ⟨t, ht, (heq ht).symm.trans hcap⟩

/-- Nonnegativity of speed for a winning time. -/
theorem IsWinningTime.speed_nonneg (h : IsWinningTime G s T) : 0 ≤ s := by
  obtain ⟨_, hf⟩ := h; exact hf.speed_nonneg

/-- Nonnegativity of time horizon for a winning time. -/
theorem IsWinningTime.time_nonneg (h : IsWinningTime G s T) : 0 ≤ T := by
  obtain ⟨_, hf⟩ := h; exact hf.time_nonneg

/-- Equivalence between `IsWinningTime G s T` (existence of a winning strategy `f : ℝ → G.Point`)
and existence of a subtype strategy `f₀ : Set.Icc 0 T → G.Point` capturing all `1`-Lipschitz
subtype trajectories `g₀ : Set.Icc 0 T → G.Point`. -/
theorem isWinningTime_iff_subtype :
    IsWinningTime G s T ↔
      0 ≤ s ∧ 0 ≤ T ∧ ∃ f₀ : Set.Icc (0 : ℝ) T → G.Point,
        LipschitzWith s.toNNReal f₀ ∧
        ∀ g₀ : Set.Icc (0 : ℝ) T → G.Point, LipschitzWith 1 g₀ →
          ∃ t : Set.Icc (0 : ℝ) T, f₀ t = g₀ t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hs : 0 ≤ s := hf.speed_nonneg
    have hT : 0 ≤ T := hf.time_nonneg
    refine ⟨hs, hT, fun t ↦ f t.1, ?_, fun g₀ hg₀ ↦ ?_⟩
    · exact LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
        simpa [Real.coe_toNNReal s hs, Subtype.dist_eq, Real.dist_eq] using hf.1.dist_le t₁.2 t₂.2
    · let g : ℝ → G.Point := g₀ ∘ Set.projIcc 0 T hT
      have hg_lip : LipschitzWith 1 g := by
        simpa using hg₀.comp (LipschitzWith.projIcc hT)
      obtain ⟨t, ht, hcap⟩ := hf.captures ⟨hT, hg_lip.lipschitzOnWith⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      simpa [g, Set.projIcc_of_mem hT ht] using hcap
  · rintro ⟨hs, hT, f₀, hf₀, hcap⟩
    let f : ℝ → G.Point := f₀ ∘ Set.projIcc 0 T hT
    have hf_lip : LipschitzWith s.toNNReal f := by
      simpa using hf₀.comp (LipschitzWith.projIcc hT)
    refine ⟨f, ⟨hs, hT, hf_lip.lipschitzOnWith⟩, fun g hg ↦ ?_⟩
    let g₀ : Set.Icc (0 : ℝ) T → G.Point := fun t ↦ g t.1
    have hg₀ : LipschitzWith 1 g₀ := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      simpa [Subtype.dist_eq, Real.dist_eq] using hg.dist_le t₁.2 t₂.2
    obtain ⟨t, ht⟩ := hcap g₀ hg₀
    refine ⟨t.1, t.2, ?_⟩
    simpa [f, g₀, Set.projIcc_val hT t] using ht

end WinningStrategyAPI

/-- Set of all winning time horizons $T \ge 0$ for cop speed `s` on `G`. -/
def winningTimes (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) : Set ℝ :=
  {T : ℝ | IsWinningTime G s T}

lemma winningTimes_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) :
    winningTimes G s = {T : ℝ | IsWinningTime G s T} := rfl

@[simp, grind =] lemma mem_winningTimes_iff {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {s T : ℝ} : T ∈ winningTimes G s ↔ IsWinningTime G s T := Iff.rfl

/-- Speed `s` is a winning speed on `G` if there exists some time horizon $T \ge 0$ at which the
cop has a winning strategy of speed `s`. -/
def HasWinningSpeed (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) : Prop :=
  ∃ T : ℝ, IsWinningTime G s T

lemma hasWinningSpeed_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (s : ℝ) :
    HasWinningSpeed G s = ∃ T : ℝ, IsWinningTime G s T := rfl

@[grind =] lemma hasWinningSpeed_iff {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {s : ℝ} : HasWinningSpeed G s ↔ ∃ T : ℝ, IsWinningTime G s T := Iff.rfl

/-- Every winning speed is nonnegative. -/
theorem HasWinningSpeed.nonneg {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {s : ℝ}
    (hs : HasWinningSpeed G s) : 0 ≤ s := by
  obtain ⟨_, hT⟩ := hs; exact hT.speed_nonneg

section Monotonicity
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]

/-- Increasing the speed bound preserves cop strategies. -/
theorem IsCopStrategy.mono_speed {s₁ s₂ T : ℝ} {f : ℝ → G.Point} (h : s₁ ≤ s₂)
    (hf : IsCopStrategy G s₁ T f) : IsCopStrategy G s₂ T f :=
  isCopStrategy_iff_dist.mpr ⟨hf.speed_nonneg.trans h, hf.time_nonneg,
    fun t₁ ht₁ t₂ ht₂ ↦
      (hf.dist_le ht₁ ht₂).trans (mul_le_mul_of_nonneg_right h (abs_nonneg (t₁ - t₂)))⟩

/-- Increasing the speed bound preserves winning strategies. -/
theorem IsWinningStrategy.mono_speed {s₁ s₂ T : ℝ} {f : ℝ → G.Point} (h : s₁ ≤ s₂)
    (hf : IsWinningStrategy G s₁ T f) : IsWinningStrategy G s₂ T f :=
  ⟨hf.isCopStrategy.mono_speed h, hf.2⟩

/-- Increasing the speed bound preserves winning times. -/
theorem IsWinningTime.mono_speed {s₁ s₂ T : ℝ} (h : s₁ ≤ s₂) (hT : IsWinningTime G s₁ T) :
    IsWinningTime G s₂ T := by
  obtain ⟨f, hf⟩ := hT; exact ⟨f, hf.mono_speed h⟩

/-- Increasing the speed bound preserves `HasWinningSpeed`. -/
theorem HasWinningSpeed.mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (hs : HasWinningSpeed G s₁) :
    HasWinningSpeed G s₂ := by
  obtain ⟨T, hT⟩ := hs; exact ⟨T, hT.mono_speed h⟩

/-- Increasing the time horizon preserves winning times by holding the cop stationary after `T₁`. -/
theorem IsWinningTime.mono_time {s T₁ T₂ : ℝ} (h : T₁ ≤ T₂) (hT₁ : IsWinningTime G s T₁) :
    IsWinningTime G s T₂ := by
  obtain ⟨f, hf⟩ := hT₁
  refine ⟨fun t ↦ f (min t T₁), isCopStrategy_iff_dist.mpr ⟨hf.speed_nonneg,
    hf.time_nonneg.trans h, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩, fun g hg ↦ ?_⟩
  · have hm₁ : min t₁ T₁ ∈ Set.Icc 0 T₁ := ⟨le_min ht₁.1 hf.time_nonneg, min_le_right _ _⟩
    have hm₂ : min t₂ T₁ ∈ Set.Icc 0 T₁ := ⟨le_min ht₂.1 hf.time_nonneg, min_le_right _ _⟩
    have hmin_le : |min t₁ T₁ - min t₂ T₁| ≤ |t₁ - t₂| :=
      (abs_min_sub_min_le_max t₁ T₁ t₂ T₁).trans (by simp [abs_nonneg])
    exact (hf.isCopStrategy.dist_le hm₁ hm₂).trans
      (mul_le_mul_of_nonneg_left hmin_le hf.speed_nonneg)
  · have hg₁ : IsRobberStrategy G T₁ g :=
      ⟨hf.time_nonneg, hg.lipschitzOnWith.mono (Set.Icc_subset_Icc_right h)⟩
    obtain ⟨t, ht, hcap⟩ := hf.captures hg₁
    exact ⟨t, ⟨ht.1, ht.2.trans h⟩, by simpa [min_eq_left ht.2] using hcap⟩

end Monotonicity

section Nondegeneracy

/-- On any graph with at least two distinct points, every winning time horizon is strictly
positive. -/
theorem IsWinningTime.time_pos_of_nontrivial {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    [Nontrivial G.Point] {s T : ℝ} (h : IsWinningTime G s T) : 0 < T := by
  refine lt_of_le_of_ne h.time_nonneg fun hT0 ↦ ?_
  subst hT0
  obtain ⟨f, hf⟩ := h
  obtain ⟨y, hy⟩ := exists_ne (f 0)
  obtain ⟨t, ht, hcap⟩ := hf.captures (isRobberStrategy_const le_rfl y)
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  subst ht0
  exact hy hcap.symm

/-- On any nontrivial metric graph with positive infimal edge length, every winning speed is
strictly positive. -/
theorem IsWinningTime.speed_pos_of_nontrivial {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen] [Nontrivial G.Point] {s T : ℝ}
    (h : IsWinningTime G s T) : 0 < s := by
  refine lt_of_le_of_ne h.speed_nonneg fun hs0 ↦ ?_
  subst hs0
  obtain ⟨f, hf⟩ := h
  obtain ⟨y, hy⟩ := exists_ne (f 0)
  obtain ⟨t, ht, hcap⟩ := hf.captures (isRobberStrategy_const hf.time_nonneg y)
  have hd : dist (f t) (f 0) ≤ 0 := by
    simpa using hf.isCopStrategy.dist_le ht ⟨le_rfl, hf.time_nonneg⟩
  have hft : f t = f 0 := dist_le_zero.mp hd
  exact hy (hcap.symm.trans hft)

/-- On any nontrivial metric graph with positive infimal edge length, speed `0` is never a winning
speed. -/
theorem not_hasWinningSpeed_zero_of_nontrivial {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen] [Nontrivial G.Point] :
    ¬ HasWinningSpeed G 0 := by
  rintro ⟨T, hT⟩
  exact (lt_irrefl (0 : ℝ)) hT.speed_pos_of_nontrivial

/-- On any nontrivial metric graph with positive infimal edge length, every winning speed is
strictly positive. -/
theorem HasWinningSpeed.pos_of_nontrivial {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen] [Nontrivial G.Point] {s : ℝ}
    (hs : HasWinningSpeed G s) : 0 < s := by
  obtain ⟨_, hT⟩ := hs; exact hT.speed_pos_of_nontrivial

end Nondegeneracy

/-- Critical cop speed $s^*(G) \in \mathrm{WithTop}(\mathrm{CriticalSpeed})$: `⊤` if no winning
speed exists, `exact s₀` if $s_0 = \inf\{s \mid \text{winning}\}$ is itself a winning speed, and
`plus s₀` ($s_0^+$) otherwise. -/
noncomputable def criticalSpeed (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] :
    WithTop CriticalSpeed := by
  classical
  exact if {s : ℝ | HasWinningSpeed G s}.Nonempty then
    let s₀ := sInf {s : ℝ | HasWinningSpeed G s}
    if HasWinningSpeed G s₀ then ↑(CriticalSpeed.exact s₀) else ↑(CriticalSpeed.plus s₀)
  else ⊤

lemma criticalSpeed_def (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    [Decidable {s : ℝ | HasWinningSpeed G s}.Nonempty]
    [Decidable (HasWinningSpeed G (sInf {s : ℝ | HasWinningSpeed G s}))] :
    criticalSpeed G =
      if {s : ℝ | HasWinningSpeed G s}.Nonempty then
        let s₀ := sInf {s : ℝ | HasWinningSpeed G s}
        if HasWinningSpeed G s₀ then ↑(CriticalSpeed.exact s₀) else ↑(CriticalSpeed.plus s₀)
      else ⊤ := by
  simp only [criticalSpeed]
  split_ifs <;> rfl

section CriticalSpeedAPI
variable {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]

private lemma bddBelow_winningSpeeds : BddBelow {s : ℝ | HasWinningSpeed G s} :=
  ⟨0, fun _ hs ↦ hs.nonneg⟩

/-- The critical speed of `G` is `⊤` if and only if no finite speed is winning. -/
theorem criticalSpeed_eq_top_iff :
    criticalSpeed G = ⊤ ↔ ∀ s : ℝ, ¬ HasWinningSpeed G s := by
  classical
  rw [criticalSpeed_def]
  dsimp only
  split_ifs with hne
  · simp only [WithTop.coe_ne_top, false_iff]; push Not; exact hne
  · simp only [WithTop.coe_ne_top, false_iff]; push Not; exact hne
  · simp only [true_iff]
    exact fun s hs ↦ hne ⟨s, hs⟩

/-- The critical speed of `G` is not `⊤` if and only if at least one winning speed exists. -/
theorem criticalSpeed_ne_top_iff :
    criticalSpeed G ≠ ⊤ ↔ ∃ s : ℝ, HasWinningSpeed G s := by
  rw [ne_eq, criticalSpeed_eq_top_iff]
  push Not
  rfl

/-- The critical speed of `G` is strictly below `⊤` if and only if at least one winning speed
exists. -/
theorem criticalSpeed_lt_top_iff :
    criticalSpeed G < ⊤ ↔ ∃ s : ℝ, HasWinningSpeed G s := by
  rw [lt_top_iff_ne_top, criticalSpeed_ne_top_iff]

/-- Galois characterization of `criticalSpeed G ≤ exact s₀`: holds if and only if `s₀` itself is a
winning speed. -/
@[simp] theorem criticalSpeed_le_exact_iff {s₀ : ℝ} :
    criticalSpeed G ≤ ↑(CriticalSpeed.exact s₀) ↔ HasWinningSpeed G s₀ := by
  classical
  rw [criticalSpeed_def]
  dsimp only
  split_ifs with hne hwin
  · rw [WithTop.coe_le_coe, CriticalSpeed.exact_le_exact_iff]
    exact ⟨fun hle ↦ hwin.mono hle, fun hs₀ ↦ csInf_le bddBelow_winningSpeeds hs₀⟩
  · rw [WithTop.coe_le_coe, CriticalSpeed.plus_le_exact_iff]
    refine ⟨fun hlt ↦ ?_, fun hs₀ ↦ ?_⟩
    · obtain ⟨s', hs', hlt'⟩ := exists_lt_of_csInf_lt hne hlt
      exact hs'.mono hlt'.le
    · refine lt_of_le_of_ne (csInf_le bddBelow_winningSpeeds hs₀) fun heq ↦ ?_
      exact hwin (heq ▸ hs₀)
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hs₀ ↦ hne ⟨s₀, hs₀⟩

/-- Characterization of `criticalSpeed G ≤ plus s₀`: holds if and only if every speed `s > s₀` is
winning. -/
@[simp] theorem criticalSpeed_le_plus_iff {s₀ : ℝ} :
    criticalSpeed G ≤ ↑(CriticalSpeed.plus s₀) ↔ ∀ s > s₀, HasWinningSpeed G s := by
  classical
  rw [criticalSpeed_def]
  dsimp only
  have h_inf : ∀ hne : {s : ℝ | HasWinningSpeed G s}.Nonempty,
      sInf {s : ℝ | HasWinningSpeed G s} ≤ s₀ ↔ ∀ s > s₀, HasWinningSpeed G s := by
    intro hne
    refine ⟨fun hle s hs ↦ ?_, fun hall ↦ ?_⟩
    · obtain ⟨s', hs', hlt'⟩ := exists_lt_of_csInf_lt hne (hle.trans_lt hs)
      exact hs'.mono hlt'.le
    · by_contra! hlt
      have hm_gt : s₀ < (s₀ + sInf {s : ℝ | HasWinningSpeed G s}) / 2 := by linarith
      have hm_lt : (s₀ + sInf {s : ℝ | HasWinningSpeed G s}) / 2 <
          sInf {s : ℝ | HasWinningSpeed G s} := by linarith
      exact hm_lt.not_ge (csInf_le bddBelow_winningSpeeds (hall _ hm_gt))
  split_ifs with hne
  · rw [WithTop.coe_le_coe, CriticalSpeed.exact_le_plus_iff, h_inf hne]
  · rw [WithTop.coe_le_coe, CriticalSpeed.plus_le_plus_iff, h_inf hne]
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hall ↦ hne ⟨s₀ + 1, hall (s₀ + 1) (by linarith)⟩

/-- `criticalSpeed G` equals `plus s₀` ($s_0^+$) if and only if `s₀` is not winning and every
`s > s₀` is winning. -/
theorem criticalSpeed_eq_plus_iff {s₀ : ℝ} :
    criticalSpeed G = ↑(CriticalSpeed.plus s₀) ↔
      ¬ HasWinningSpeed G s₀ ∧ ∀ s > s₀, HasWinningSpeed G s := by
  refine ⟨fun h ↦ ?_, fun ⟨hnot, hall⟩ ↦ ?_⟩
  · rw [← criticalSpeed_le_exact_iff, ← criticalSpeed_le_plus_iff, h]
    simp
  · have hle : criticalSpeed G ≤ ↑(CriticalSpeed.plus s₀) := criticalSpeed_le_plus_iff.mpr hall
    have hnot_le : ¬ criticalSpeed G ≤ ↑(CriticalSpeed.exact s₀) := by
      rwa [criticalSpeed_le_exact_iff]
    cases hc : criticalSpeed G with
    | top => rw [hc] at hle; exact absurd hle (by simp)
    | coe c =>
      rw [hc, WithTop.coe_le_coe] at hle hnot_le
      rw [WithTop.coe_eq_coe]
      rcases c.eq_exact_or_eq_plus with heq | heq <;> rw [heq] at hle hnot_le ⊢
      · rw [CriticalSpeed.exact_le_plus_iff] at hle
        rw [CriticalSpeed.exact_le_exact_iff] at hnot_le
        exact absurd hle hnot_le
      · rw [CriticalSpeed.plus_le_plus_iff] at hle
        rw [CriticalSpeed.plus_le_exact_iff, not_lt] at hnot_le
        exact congrArg CriticalSpeed.plus (le_antisymm hle hnot_le)

/-- `criticalSpeed G` equals `exact s₀` if and only if `s₀` is winning and no speed `s < s₀` is
winning. -/
theorem criticalSpeed_eq_exact_iff {s₀ : ℝ} :
    criticalSpeed G = ↑(CriticalSpeed.exact s₀) ↔
      HasWinningSpeed G s₀ ∧ ∀ s < s₀, ¬ HasWinningSpeed G s := by
  refine ⟨fun h ↦ ?_, fun ⟨hwin, hlow⟩ ↦ ?_⟩
  · refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [← criticalSpeed_le_exact_iff, h]
    · rw [← criticalSpeed_le_exact_iff, h, WithTop.coe_le_coe, CriticalSpeed.exact_le_exact_iff]
      linarith
  · have hle : criticalSpeed G ≤ ↑(CriticalSpeed.exact s₀) := criticalSpeed_le_exact_iff.mpr hwin
    cases hc : criticalSpeed G with
    | top => rw [hc] at hle; exact absurd hle (by simp)
    | coe c =>
      rw [hc, WithTop.coe_le_coe] at hle
      rw [WithTop.coe_eq_coe]
      refine le_antisymm hle ?_
      by_contra! hlt
      have hval_lt : c.val < s₀ := by
        rcases CriticalSpeed.lt_iff.mp hlt with hv | ⟨_, _, hp⟩
        · exact hv
        · simp at hp
      have hm₁ : c.val < (c.val + s₀) / 2 := by linarith
      have hm₂ : (c.val + s₀) / 2 < s₀ := by linarith
      have hcm : c ≤ CriticalSpeed.exact ((c.val + s₀) / 2) :=
        CriticalSpeed.le_iff.mpr (Or.inl hm₁)
      have hm_win : HasWinningSpeed G ((c.val + s₀) / 2) := by
        rw [← criticalSpeed_le_exact_iff, hc, WithTop.coe_le_coe]
        exact hcm
      exact hlow _ hm₂ hm_win

end CriticalSpeedAPI
end GameDefs

/-! ### 4. Retracts, Isometries, Disconnectedness, and Elementary Benchmarks -/

section Retracts
variable {V BEdge Ray V' BEdge' Ray' : Type*}
  {G : MetricGraph V BEdge Ray} {G' : MetricGraph V' BEdge' Ray'}
  [Fact G.IsPreconnected] [Fact G'.IsPreconnected]
  {ι : G'.Point → G.Point} {π : G.Point → G'.Point}

/-- Pushing a winning cop strategy forward along a $1$-Lipschitz retraction `(ι, π)` with
`π ∘ ι = id` yields a winning strategy on the retract graph. -/
theorem IsWinningStrategy.of_lipschitz_retract
    (hι : ∀ x y, dist (ι x) (ι y) ≤ dist x y) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hπι : ∀ y, π (ι y) = y) {s T : ℝ} {f : ℝ → G.Point} (hf : IsWinningStrategy G s T f) :
    IsWinningStrategy G' s T (π ∘ f) := by
  refine ⟨isCopStrategy_iff_dist.mpr ⟨hf.speed_nonneg, hf.time_nonneg, fun t₁ ht₁ t₂ ht₂ ↦
    (hπ (f t₁) (f t₂)).trans (hf.isCopStrategy.dist_le ht₁ ht₂)⟩, fun g' hg' ↦ ?_⟩
  have hg : IsRobberStrategy G T (ι ∘ g') :=
    isRobberStrategy_iff_dist.mpr ⟨hg'.time_nonneg, fun t₁ ht₁ t₂ ht₂ ↦
      (hι (g' t₁) (g' t₂)).trans (hg'.dist_le ht₁ ht₂)⟩
  obtain ⟨t, ht, hcap⟩ := hf.captures hg
  exact ⟨t, ht, by simp [Function.comp_apply, hcap, hπι]⟩

/-- Winning time horizons transfer to any $1$-Lipschitz retract. -/
theorem IsWinningTime.of_lipschitz_retract
    (hι : ∀ x y, dist (ι x) (ι y) ≤ dist x y) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hπι : ∀ y, π (ι y) = y) {s T : ℝ} (hT : IsWinningTime G s T) : IsWinningTime G' s T := by
  obtain ⟨f, hf⟩ := hT
  exact ⟨π ∘ f, hf.of_lipschitz_retract hι hπ hπι⟩

/-- Winning speeds transfer to any $1$-Lipschitz retract. -/
theorem HasWinningSpeed.of_lipschitz_retract
    (hι : ∀ x y, dist (ι x) (ι y) ≤ dist x y) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hπι : ∀ y, π (ι y) = y) {s : ℝ} (hs : HasWinningSpeed G s) : HasWinningSpeed G' s := by
  obtain ⟨T, hT⟩ := hs
  exact ⟨T, hT.of_lipschitz_retract hι hπ hπι⟩

/-- Critical speed monotonicity under $1$-Lipschitz retractions: if `G'` is a $1$-Lipschitz retract
of `G`, then $s^*(G') \le s^*(G)$. -/
theorem criticalSpeed_le_of_lipschitz_retract
    (hι : ∀ x y, dist (ι x) (ι y) ≤ dist x y) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hπι : ∀ y, π (ι y) = y) : criticalSpeed G' ≤ criticalSpeed G := by
  cases hc : criticalSpeed G with
  | top => exact le_top
  | coe c =>
    rcases c.eq_exact_or_eq_plus with heq | heq <;> rw [heq] at hc ⊢
    · have hs : HasWinningSpeed G c.val := by rw [← criticalSpeed_le_exact_iff, hc]
      exact criticalSpeed_le_exact_iff.mpr (hs.of_lipschitz_retract hι hπ hπι)
    · have hall : ∀ s > c.val, HasWinningSpeed G s := by rw [← criticalSpeed_le_plus_iff, hc]
      exact criticalSpeed_le_plus_iff.mpr fun s hs ↦ (hall s hs).of_lipschitz_retract hι hπ hπι

end Retracts

section Isometries
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]

/-- Global point-carrier isometries preserve `IsWinningTime`. -/
theorem isWinningTime_iff_of_isometryEquiv (e : G₁.Point ≃ᵢ G₂.Point) {s T : ℝ} :
    IsWinningTime G₁ s T ↔ IsWinningTime G₂ s T :=
  ⟨fun h ↦ h.of_lipschitz_retract (fun x y ↦ (e.symm.dist_eq x y).le)
      (fun x y ↦ (e.dist_eq x y).le) e.apply_symm_apply,
   fun h ↦ h.of_lipschitz_retract (fun x y ↦ (e.dist_eq x y).le)
      (fun x y ↦ (e.symm.dist_eq x y).le) e.symm_apply_apply⟩

/-- Global point-carrier isometries preserve `HasWinningSpeed`. -/
theorem hasWinningSpeed_iff_of_isometryEquiv (e : G₁.Point ≃ᵢ G₂.Point) {s : ℝ} :
    HasWinningSpeed G₁ s ↔ HasWinningSpeed G₂ s :=
  exists_congr fun _ ↦ isWinningTime_iff_of_isometryEquiv e

/-- Global point-carrier isometries preserve `criticalSpeed` (in particular, subdividing loops or
parallel edges leaves $s^*(G)$ unchanged). -/
theorem criticalSpeed_eq_of_isometryEquiv (e : G₁.Point ≃ᵢ G₂.Point) :
    criticalSpeed G₁ = criticalSpeed G₂ :=
  le_antisymm
    (criticalSpeed_le_of_lipschitz_retract (fun x y ↦ (e.dist_eq x y).le)
      (fun x y ↦ (e.symm.dist_eq x y).le) e.symm_apply_apply)
    (criticalSpeed_le_of_lipschitz_retract (fun x y ↦ (e.symm.dist_eq x y).le)
      (fun x y ↦ (e.dist_eq x y).le) e.apply_symm_apply)

/-- Combinatorial metric-graph isomorphisms preserve `IsWinningTime`. -/
theorem isWinningTime_iff_of_combIso (φ : G₁.CombIso G₂) {s T : ℝ} :
    IsWinningTime G₁ s T ↔ IsWinningTime G₂ s T :=
  isWinningTime_iff_of_isometryEquiv φ.toIsometryEquiv

/-- Combinatorial metric-graph isomorphisms preserve `HasWinningSpeed`. -/
theorem hasWinningSpeed_iff_of_combIso (φ : G₁.CombIso G₂) {s : ℝ} :
    HasWinningSpeed G₁ s ↔ HasWinningSpeed G₂ s :=
  hasWinningSpeed_iff_of_isometryEquiv φ.toIsometryEquiv

/-- Combinatorial metric-graph isomorphisms preserve `criticalSpeed`. -/
theorem criticalSpeed_eq_of_combIso (φ : G₁.CombIso G₂) :
    criticalSpeed G₁ = criticalSpeed G₂ :=
  criticalSpeed_eq_of_isometryEquiv φ.toIsometryEquiv

end Isometries

section Disconnectedness

/-- On a non-preconnected topological space `X`, no continuous trajectory `f : [0, T] → X` ($T \ge
0$) visits every point of `X`: there exists a point `y : X` missed by `f` throughout `[0, T]`. -/
theorem not_exists_continuous_capture_of_not_preconnectedSpace {X : Type*} [TopologicalSpace X]
    (hX : ¬ PreconnectedSpace X) {T : ℝ} (hT : 0 ≤ T) {f : ℝ → X}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    ∃ y : X, ∀ t ∈ Set.Icc 0 T, f t ≠ y := by
  have hnot_univ : ¬ _root_.IsPreconnected (Set.univ : Set X) := fun hu ↦ hX ⟨hu⟩
  change ¬ ∀ u v : Set X, IsOpen u → IsOpen v → Set.univ ⊆ u ∪ v →
    (Set.univ ∩ u).Nonempty → (Set.univ ∩ v).Nonempty →
    (Set.univ ∩ (u ∩ v)).Nonempty at hnot_univ
  push Not at hnot_univ
  obtain ⟨u, v, hu, hv, huv, ⟨x₁, -, hx₁⟩, ⟨x₂, -, hx₂⟩, hdisj⟩ := hnot_univ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
  have himg : _root_.IsPreconnected (f '' Set.Icc 0 T) := isPreconnected_Icc.image f hf
  have hcov : f '' Set.Icc 0 T ⊆ u ∪ v := fun z _ ↦ huv (Set.mem_univ z)
  by_cases hf0 : f 0 ∈ u
  · refine ⟨x₂, fun t ht hft ↦ ?_⟩
    obtain ⟨z, -, hzu, hzv⟩ :=
      himg u v hu hv hcov ⟨f 0, ⟨0, h0, rfl⟩, hf0⟩ ⟨x₂, ⟨t, ht, hft⟩, hx₂⟩
    exact Set.notMem_empty z (hdisj ▸ ⟨Set.mem_univ z, hzu, hzv⟩)
  · have hf0v : f 0 ∈ v := (huv (Set.mem_univ (f 0))).resolve_left hf0
    refine ⟨x₁, fun t ht hft ↦ ?_⟩
    obtain ⟨z, -, hzu, hzv⟩ :=
      himg u v hu hv hcov ⟨x₁, ⟨t, ht, hft⟩, hx₁⟩ ⟨f 0, ⟨0, h0, rfl⟩, hf0v⟩
    exact Set.notMem_empty z (hdisj ▸ ⟨Set.mem_univ z, hzu, hzv⟩)

/-- Metric-space specialization of disconnectedness evasion: on any non-preconnected metric space
`X`, for every $s$-Lipschitz cop trajectory `f` on `[0, T]` ($T \ge 0$), there exists a stationary
`1`-Lipschitz robber strategy `fun _ ↦ y` that avoids `f` at every time `t ∈ [0, T]`. -/
theorem exists_const_lipschitzOnWith_evade_of_not_preconnectedSpace {X : Type*} [MetricSpace X]
    (hX : ¬ PreconnectedSpace X) {s T : ℝ} (hT : 0 ≤ T) {f : ℝ → X}
    (hf : LipschitzOnWith s.toNNReal f (Set.Icc 0 T)) :
    ∃ y : X, (0 ≤ T ∧ LipschitzOnWith 1 (fun _ : ℝ ↦ y) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, f t ≠ y := by
  obtain ⟨y, hy⟩ := not_exists_continuous_capture_of_not_preconnectedSpace hX hT hf.continuousOn
  exact ⟨y, ⟨hT, ((LipschitzWith.const y).weaken zero_le_one).lipschitzOnWith⟩, hy⟩

end Disconnectedness

section Benchmarks

/-- On the single-vertex metric graph `trivialTree`, speed `0` is a winning speed. -/
theorem hasWinningSpeed_zero_trivialTree : HasWinningSpeed trivialTree 0 := by
  refine ⟨0, fun _ ↦ .vertex (), ?_, fun g _ ↦ ?_⟩
  · exact isCopStrategy_iff_dist.mpr ⟨le_rfl, le_rfl, fun _ _ _ _ ↦ by simp⟩
  · exact ⟨0, ⟨le_rfl, le_rfl⟩, (trivialTree_point_eq_vertex (g 0)).symm⟩

/-- The critical speed of the single-point metric graph `trivialTree` is $0$ (`exact 0`). -/
@[simp] theorem criticalSpeed_trivialTree :
    criticalSpeed trivialTree = ↑(CriticalSpeed.exact 0) :=
  criticalSpeed_eq_exact_iff.mpr
    ⟨hasWinningSpeed_zero_trivialTree, fun _ hs hwin ↦ hs.not_ge hwin.nonneg⟩

/-- On the single-segment path graph `segmentGraph L hL` ($L > 0$), every positive speed `s > 0`
is winning via a linear sweep from `0` to `L` in time `L / s`. -/
theorem hasWinningSpeed_segmentGraph_of_pos (L : ℝ) (hL : 0 < L) {s : ℝ} (hs : 0 < s) :
    HasWinningSpeed (segmentGraph L hL) s := by
  let G := segmentGraph L hL
  let T : ℝ := L / s
  have hT_pos : 0 < T := div_pos hL hs
  refine ⟨T, fun t ↦ G.edgeMap () (s * t), ?_, fun g hg ↦ ?_⟩
  · refine isCopStrategy_iff_dist.mpr ⟨hs.le, hT_pos.le, fun t₁ _ t₂ _ ↦ ?_⟩
    calc dist (G.edgeMap () (s * t₁)) (G.edgeMap () (s * t₂))
        ≤ |s * t₂ - s * t₁| := G.dist_edgeMap_le () (s * t₁) (s * t₂)
      _ = s * |t₁ - t₂| := by
          rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos hs]
  · let e := segmentGraphIccIsometryEquiv L hL
    let φ : ℝ → ℝ := fun t ↦ s * t - (e (g t)).1
    have hcont_coord : ContinuousOn (fun t ↦ (e (g t)).1) (Set.Icc 0 T) :=
      (continuous_subtype_val.comp e.continuous).comp_continuousOn hg.continuousOn
    have hcont_φ : ContinuousOn φ (Set.Icc 0 T) :=
      ((continuous_const.mul continuous_id).continuousOn).sub hcont_coord
    have hφ0 : φ 0 ≤ 0 := by
      have h0 : 0 ≤ (e (g 0)).1 := (e (g 0)).2.1
      dsimp only [φ]; linarith
    have hφT : 0 ≤ φ T := by
      have hTL : (e (g T)).1 ≤ L := (e (g T)).2.2
      have hsT : s * T = L := mul_div_cancel₀ L hs.ne'
      dsimp only [φ]; linarith
    obtain ⟨t, ht, hφt⟩ :=
      intermediate_value_Icc hT_pos.le hcont_φ ⟨hφ0, hφT⟩
    have hst : s * t = (e (g t)).1 := sub_eq_zero.mp hφt
    refine ⟨t, ht, ?_⟩
    change G.edgeMap () (s * t) = g t
    rw [hst, ← segmentGraphIccIsometryEquiv_symm_apply L hL (e (g t)), e.symm_apply_apply]

/-- The critical speed of a nontrivial segment (path) metric graph `segmentGraph L hL` ($L > 0$)
is $0^+$ (`plus 0`). -/
@[simp] theorem criticalSpeed_segmentGraph (L : ℝ) (hL : 0 < L) :
    criticalSpeed (segmentGraph L hL) = ↑(CriticalSpeed.plus 0) :=
  criticalSpeed_eq_plus_iff.mpr
    ⟨not_hasWinningSpeed_zero_of_nontrivial, fun _ hs ↦ hasWinningSpeed_segmentGraph_of_pos L hL hs⟩

end Benchmarks

end Papers.arxiv_2512_18468
