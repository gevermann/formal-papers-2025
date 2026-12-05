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

public import PaperLib.Analysis.MetricGraph.MetricTree
public import Papers.arxiv_2512_18468.Defs

/-!
# Canonical $k$-Star Metric Graphs, Path Cases, Growth Root, and Excursions

This module develops the star metric graph $S_k(\ell)$, its $1$-Lipschitz arm coordinates, the
exact critical speeds for path stars $k = 1, 2$, the open critical-speed conjecture for $k \ge 3$,
the polynomial growth root $\lambda > 1$, and single-arm excursion bounds from Daniel Berend and
Michael D. Boshernitzan (`arXiv:2512.18468v1`, Sections 2 and 4):

1. **Canonical $k$-star metric graph and arm coordinates**: `starGraph`,
   connectedness/compactness/tree properties, leaf degree verification, $1$-Lipschitz arm
   coordinate `starArmCoord`, and exact shortest-path distance from $O$.
2. **Path cases $k = 1, 2$ and open conjecture**: $s^*(S_1(\ell)) = s^*(S_2(\ell)) = 0^+$ and
   `StarCriticalSpeedConjecture` ($s^*(S_k(\ell)) = (2k - 3)^+$ for all $k \ge 3$).
3. **Growth root $\lambda > 1$ and single-arm excursions**: `starGrowthRoot`, `starExcursion`,
   and single-arm outward/full-arm clearing estimates.

## Main declarations

- `starGraph`, `isConnected_starGraph`, `isCompactGraph_starGraph`, `isMetricTree_starGraph`,
  `isLeaf_starGraph_some`, `starArmCoord`, `lipschitzWith_one_starArmCoord`,
  `eq_edgeMap_starArmCoord_of_pos`, `dist_center_edgeMap_starGraph`,
  `dist_center_starGraph_eq_sum`: canonical $k$-star metric graph and arm coordinate API.
- `starGraphOneCombIsoSegmentGraph`, `criticalSpeed_starGraph_one`,
  `starGraphTwoCombIsoSubdivideSegment`, `criticalSpeed_starGraph_two`,
  `StarCriticalSpeedConjecture`: path cases $k = 1, 2$ and open conjecture for $k \ge 3$.
- `starGrowthRoot`, `one_lt_starGrowthRoot`, `sum_pow_starGrowthRoot`, `starGrowthRoot_three`,
  `starExcursion`, `dist_starExcursion_le`, `lipschitzWith_starExcursion`,
  `excursion_outward_stay_and_bound`, `excursion_full_arm_clear_or_capture`: growth root and
  single-arm excursion estimates.

## Source correspondence

- `arXiv:2512.18468v1`, Section 2:
  `starGraph`, `criticalSpeed_starGraph_one`, `criticalSpeed_starGraph_two`,
  `StarCriticalSpeedConjecture`.
- `arXiv:2512.18468v1`, Section 4:
  `starArmCoord`, `starGrowthRoot`, `one_lt_starGrowthRoot`, `starExcursion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18468

open MetricGraph
open scoped Papers.arxiv_2512_18468

/-! ### 1. Canonical $k$-Star Metric Graph and $1$-Lipschitz Arm Coordinates -/

section StarGraph

/-- The $k$-star metric graph $S_k(\ell)$ with central vertex `none`, leaf vertices `some i` for
`i : Fin k`, and bounded edges `i : Fin k` directed from `none` to `some i` of length `ℓ i > 0`. -/
def starGraph (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    MetricGraph (Option (Fin k)) (Fin k) Empty :=
  ofEdgeLen (fun _ ↦ none) some ℓ hℓ Empty.elim

lemma starGraph_def (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    starGraph k ℓ hℓ = ofEdgeLen (fun _ ↦ none) some ℓ hℓ Empty.elim := rfl
@[simp, grind =] lemma starGraph_src (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i : Fin k) :
    (starGraph k ℓ hℓ).src i = none := rfl
@[simp, grind =] lemma starGraph_tgt (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i : Fin k) :
    (starGraph k ℓ hℓ).tgt i = some i := rfl
@[simp, grind =] lemma starGraph_edgeLen (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i : Fin k) :
    (starGraph k ℓ hℓ).edgeLen i = ℓ i := rfl

/-- Every $k$-star metric graph `starGraph k ℓ hℓ` is walk-preconnected. -/
theorem isPreconnected_starGraph (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (starGraph k ℓ hℓ).IsPreconnected := by
  have toCenter : ∀ v : Option (Fin k), Nonempty ((starGraph k ℓ hℓ).Walk v none) := fun
    | none => ⟨.nil none⟩ | some i => ⟨.consBwd i rfl rfl (.nil none)⟩
  intro u v; obtain ⟨pu⟩ := toCenter u; obtain ⟨pv⟩ := toCenter v; exact ⟨pu.append pv.reverse⟩

/-- Every $k$-star metric graph `starGraph k ℓ hℓ` is connected. -/
theorem isConnected_starGraph (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (starGraph k ℓ hℓ).IsConnected :=
  (starGraph k ℓ hℓ).isConnected_iff.mpr ⟨⟨none⟩, isPreconnected_starGraph k ℓ hℓ⟩
/-- Every $k$-star metric graph `starGraph k ℓ hℓ` is combinatorially compact. -/
theorem isCompactGraph_starGraph (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (starGraph k ℓ hℓ).IsCompactGraph :=
  (starGraph k ℓ hℓ).isCompactGraph_iff.mpr ⟨inferInstance, inferInstance⟩
/-- Every $k$-star metric graph `starGraph k ℓ hℓ` is a finite metric tree. -/
theorem isMetricTree_starGraph (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (starGraph k ℓ hℓ).IsMetricTree := by
  rw [isMetricTree_iff_card_eq]
  exact ⟨isConnected_starGraph k ℓ hℓ, inferInstance, by rw [Fintype.card_option, Fintype.card_fin]⟩
/-- `Fact` instance witnessing walk-preconnectedness of `starGraph k ℓ hℓ`. -/
scoped instance instFactIsPreconnectedStarGraph (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    Fact (starGraph k ℓ hℓ).IsPreconnected := ⟨isPreconnected_starGraph k ℓ hℓ⟩
/-- `Fact` instance witnessing connectedness of `starGraph k ℓ hℓ`. -/
scoped instance instFactIsConnectedStarGraph (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    Fact (starGraph k ℓ hℓ).IsConnected := ⟨isConnected_starGraph k ℓ hℓ⟩
/-- `Fact` instance witnessing combinatorial compactness of `starGraph k ℓ hℓ`. -/
scoped instance instFactIsCompactGraphStarGraph (k : ℕ) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    Fact (starGraph k ℓ hℓ).IsCompactGraph := ⟨isCompactGraph_starGraph k ℓ hℓ⟩

/-- Every outer vertex `some i` of `starGraph k ℓ hℓ` is a leaf (degree $1$). -/
theorem isLeaf_starGraph_some {k : ℕ} (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i : Fin k) :
    (starGraph k ℓ hℓ).IsLeaf (some i) := by
  rw [isLeaf_iff_nonempty_subsingleton_incidHalfEdge]
  refine ⟨⟨.inEdge i rfl⟩, ⟨fun a b ↦ ?_⟩⟩
  cases a with
  | outEdge _ hs => cases hs | ray r _ => exact r.elim
  | inEdge e₁ ht₁ => cases b with
    | outEdge _ hs => cases hs | ray r _ => exact r.elim
    | inEdge e₂ ht₂ =>
      obtain rfl : e₁ = i := Option.some.inj ht₁
      obtain rfl : e₂ = e₁ := Option.some.inj ht₂; rfl

/-- Arm coordinate along edge `i` of `starGraph k ℓ hℓ`, equal to distance from the center `none`
for points on closed arm `i` and `0` on all other arms. -/
noncomputable def starArmCoord {k : ℕ} (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i : Fin k) :
    (starGraph k ℓ hℓ).Point → ℝ :=
  (starGraph k ℓ hℓ).mkFun (fun | none => 0 | some j => if j = i then ℓ i else 0)
    (fun j t ↦ if j = i then t else 0) Empty.elim
lemma starArmCoord_def {k : ℕ} (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i : Fin k)
    (x : (starGraph k ℓ hℓ).Point) :
    starArmCoord ℓ hℓ i x = (starGraph k ℓ hℓ).mkFun
      (fun | none => 0 | some j => if j = i then ℓ i else 0)
      (fun j t ↦ if j = i then t else 0) Empty.elim x := rfl

section StarArmCoordAPI
variable {k : ℕ} (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i)

@[simp, grind =] theorem starArmCoord_center (i : Fin k) :
    starArmCoord ℓ hℓ i (.vertex none) = 0 := rfl
lemma starArmCoord_vertex_some (i j : Fin k) :
    starArmCoord ℓ hℓ i (.vertex (some j)) = if j = i then ℓ i else 0 := rfl
@[simp, grind =] lemma starArmCoord_vertex_some_self (i : Fin k) :
    starArmCoord ℓ hℓ i (.vertex (some i)) = ℓ i := by simp [starArmCoord_vertex_some]
lemma starArmCoord_vertex_some_of_ne {i j : Fin k} (hji : j ≠ i) :
    starArmCoord ℓ hℓ i (.vertex (some j)) = 0 := by simp [starArmCoord_vertex_some, hji]
lemma starArmCoord_edge (i j : Fin k) (t : Set.Ioo (0 : ℝ) ((starGraph k ℓ hℓ).edgeLen j)) :
    starArmCoord ℓ hℓ i (.edge j t) = if j = i then t.1 else 0 := rfl

@[simp, grind =] theorem starArmCoord_edgeMap_self (i : Fin k) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (ℓ i)) :
    starArmCoord ℓ hℓ i ((starGraph k ℓ hℓ).edgeMap i r) = r := by
  have h := (starGraph k ℓ hℓ).mkFun_edgeMap
    (fun | none => 0 | some j => if j = i then ℓ i else 0)
    (fun j t ↦ if j = i then t else 0) Empty.elim i (by simp) (by simp) hr
  simpa only [← starArmCoord_def, ↓reduceIte] using h

/-- Clamped evaluation of `starArmCoord` along its own arm `edgeMap i r` for arbitrary `r : ℝ`. -/
theorem starArmCoord_edgeMap_self_clamp (i : Fin k) (r : ℝ) :
    starArmCoord ℓ hℓ i ((starGraph k ℓ hℓ).edgeMap i r) = max 0 (min (ℓ i) r) := by
  rw [← (starGraph k ℓ hℓ).edgeMap_clamp i r, starGraph_edgeLen]
  exact starArmCoord_edgeMap_self ℓ hℓ i ⟨le_max_left _ _, max_le (hℓ i).le (min_le_left _ _)⟩

/-- Along any arm `j ≠ i`, `starArmCoord ℓ hℓ i` vanishes identically on `edgeMap j r`. -/
theorem starArmCoord_edgeMap_of_ne {i j : Fin k} (hji : j ≠ i) (r : ℝ) :
    starArmCoord ℓ hℓ i ((starGraph k ℓ hℓ).edgeMap j r) = 0 := by
  by_cases hr0 : r ≤ 0
  · rw [(starGraph k ℓ hℓ).edgeMap_of_le_zero j hr0, starGraph_src, starArmCoord_center]
  · by_cases hrl : ℓ j ≤ r
    · have hrl' : (starGraph k ℓ hℓ).edgeLen j ≤ r := by rwa [starGraph_edgeLen]
      rw [(starGraph k ℓ hℓ).edgeMap_of_ge_edgeLen j hrl', starGraph_tgt,
        starArmCoord_vertex_some_of_ne ℓ hℓ hji]
    · have hmem : r ∈ Set.Ioo 0 ((starGraph k ℓ hℓ).edgeLen j) := by
        rw [starGraph_edgeLen]; exact ⟨not_le.mp hr0, not_le.mp hrl⟩
      rw [(starGraph k ℓ hℓ).edgeMap_of_mem_Ioo j hmem, starArmCoord_edge]; simp [hji]

/-- Every arm coordinate `starArmCoord ℓ hℓ i x` is nonnegative. -/
theorem starArmCoord_nonneg (i : Fin k) (x : (starGraph k ℓ hℓ).Point) :
    0 ≤ starArmCoord ℓ hℓ i x := by
  cases x with
  | vertex v => cases v with
    | none => exact le_rfl
    | some j => rw [starArmCoord_vertex_some]; split_ifs <;> linarith [hℓ i]
  | edge j t => rw [starArmCoord_edge]; split_ifs <;> linarith [t.2.1]
  | ray r _ => exact r.elim

/-- Every arm coordinate `starArmCoord ℓ hℓ i x` is bounded above by `ℓ i`. -/
theorem starArmCoord_le_edgeLen (i : Fin k) (x : (starGraph k ℓ hℓ).Point) :
    starArmCoord ℓ hℓ i x ≤ ℓ i := by
  cases x with
  | vertex v => cases v with
    | none => exact (hℓ i).le
    | some j => rw [starArmCoord_vertex_some]; split_ifs <;> linarith [hℓ i]
  | edge j t =>
    rw [starArmCoord_edge]; split_ifs with hji
    · subst hji; exact t.2.2.le
    · exact (hℓ i).le
  | ray r _ => exact r.elim

/-- If `starArmCoord ℓ hℓ i x > 0`, then `x` lies on arm `i` at coordinate `starArmCoord ℓ hℓ i x`
and all other arm coordinates of `x` vanish. -/
theorem eq_edgeMap_starArmCoord_of_pos {i : Fin k} {x : (starGraph k ℓ hℓ).Point}
    (hx : 0 < starArmCoord ℓ hℓ i x) :
    x = (starGraph k ℓ hℓ).edgeMap i (starArmCoord ℓ hℓ i x) ∧
      ∀ j : Fin k, j ≠ i → starArmCoord ℓ hℓ j x = 0 := by
  cases x with
  | vertex v => cases v with
    | none => simp only [starArmCoord_center, lt_self_iff_false] at hx
    | some i' =>
      rw [starArmCoord_vertex_some] at hx
      by_cases hi : i' = i
      · subst hi
        refine ⟨?_, fun j hj ↦ starArmCoord_vertex_some_of_ne ℓ hℓ hj.symm⟩
        rw [starArmCoord_vertex_some_self, ← starGraph_edgeLen k ℓ hℓ i',
          (starGraph k ℓ hℓ).edgeMap_edgeLen, starGraph_tgt]
      · simp [hi] at hx
  | edge i' t =>
    rw [starArmCoord_edge] at hx
    by_cases hi : i' = i
    · subst hi
      refine ⟨?_, fun j hj ↦ by rw [starArmCoord_edge]; simp [hj.symm]⟩
      rw [starArmCoord_edge]; simp only [↓reduceIte]
      exact ((starGraph k ℓ hℓ).edgeMap_coe_Ioo i' t).symm
    · simp [hi] at hx
  | ray r _ => exact r.elim

lemma edgeMap_starArmCoord_edgeMap (i : Fin k) (r : ℝ) :
    (starGraph k ℓ hℓ).edgeMap i (starArmCoord ℓ hℓ i ((starGraph k ℓ hℓ).edgeMap i r)) =
      (starGraph k ℓ hℓ).edgeMap i r := by
  rw [starArmCoord_edgeMap_self_clamp, ← starGraph_edgeLen k ℓ hℓ i]
  exact (starGraph k ℓ hℓ).edgeMap_clamp i r

/-- A point `x` of `starGraph k ℓ hℓ` equals the center `.vertex none` if and only if all of its
arm coordinates vanish. -/
theorem eq_center_iff_forall_starArmCoord_eq_zero {x : (starGraph k ℓ hℓ).Point} :
    x = .vertex none ↔ ∀ i : Fin k, starArmCoord ℓ hℓ i x = 0 := by
  refine ⟨by rintro rfl i; exact starArmCoord_center ℓ hℓ i, fun h ↦ ?_⟩
  cases x with
  | vertex v => cases v with
    | none => rfl
    | some i => have hi := h i; rw [starArmCoord_vertex_some_self] at hi; linarith [hℓ i]
  | edge i t =>
    have hi := h i; rw [starArmCoord_edge] at hi; simp only [↓reduceIte] at hi; linarith [t.2.1]
  | ray r _ => exact r.elim

/-- Every non-central point `x ≠ .vertex none` of `starGraph k ℓ hℓ` has a unique arm with strictly
positive `starArmCoord`. -/
theorem existsUnique_starArmCoord_pos_of_ne_center {x : (starGraph k ℓ hℓ).Point}
    (hx : x ≠ .vertex none) : ∃! i : Fin k, 0 < starArmCoord ℓ hℓ i x := by
  have hnot := mt (eq_center_iff_forall_starArmCoord_eq_zero ℓ hℓ).mpr hx
  push Not at hnot
  obtain ⟨i, hi_ne⟩ := hnot
  have hi_pos := lt_of_le_of_ne (starArmCoord_nonneg ℓ hℓ i x) hi_ne.symm
  exact ⟨i, hi_pos, fun j hj_pos ↦ by
    by_contra hji; exact hj_pos.ne' ((eq_edgeMap_starArmCoord_of_pos ℓ hℓ hi_pos).2 j hji)⟩

/-- Each arm coordinate `starArmCoord ℓ hℓ i` is globally $1$-Lipschitz on `starGraph k ℓ hℓ`. -/
theorem lipschitzWith_one_starArmCoord (i : Fin k) : LipschitzWith 1 (starArmCoord ℓ hℓ i) := by
  refine (starGraph k ℓ hℓ).lipschitzWith_one_of_edge_ray_lipschitz (fun e s hs t ht ↦ ?_)
    (fun r ↦ r.elim)
  rw [starGraph_edgeLen] at hs ht
  by_cases hei : e = i
  · subst hei; rw [starArmCoord_edgeMap_self ℓ hℓ e ht, starArmCoord_edgeMap_self ℓ hℓ e hs]
  · rw [starArmCoord_edgeMap_of_ne ℓ hℓ hei t, starArmCoord_edgeMap_of_ne ℓ hℓ hei s,
      sub_self, abs_zero]
    exact abs_nonneg _

/-- Coordinate difference bound `|starArmCoord i x - starArmCoord i y| ≤ dist x y`. -/
theorem abs_starArmCoord_sub_le_dist (i : Fin k) (x y : (starGraph k ℓ hℓ).Point) :
    |starArmCoord ℓ hℓ i x - starArmCoord ℓ hℓ i y| ≤ dist x y := by
  simpa [Real.dist_eq] using (lipschitzWith_one_starArmCoord ℓ hℓ i).dist_le_mul x y

/-- Continuity of `starArmCoord ℓ hℓ i`. -/
theorem continuous_starArmCoord (i : Fin k) : Continuous (starArmCoord ℓ hℓ i) :=
  (lipschitzWith_one_starArmCoord ℓ hℓ i).continuous

/-- Exact distance from the center `.vertex none` to `edgeMap i r` for `r ∈ [0, ℓ i]`. -/
@[simp, grind =] theorem dist_center_edgeMap_starGraph (i : Fin k) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (ℓ i)) :
    dist (Point.vertex none : (starGraph k ℓ hℓ).Point) ((starGraph k ℓ hℓ).edgeMap i r) = r := by
  refine le_antisymm ?_ ?_
  · have h0 : (starGraph k ℓ hℓ).edgeMap i 0 = .vertex none := by
      rw [(starGraph k ℓ hℓ).edgeMap_zero, starGraph_src]
    simpa [h0, abs_of_nonneg hr.1] using (starGraph k ℓ hℓ).dist_edgeMap_le i 0 r
  · have h := abs_starArmCoord_sub_le_dist ℓ hℓ i (.vertex none) ((starGraph k ℓ hℓ).edgeMap i r)
    rwa [starArmCoord_center, starArmCoord_edgeMap_self ℓ hℓ i hr, zero_sub, abs_neg,
      abs_of_nonneg hr.1] at h

/-- Exact formula for distance from the center `.vertex none` to an arbitrary point `x` as the sum
of all arm coordinates. -/
theorem dist_center_starGraph_eq_sum (x : (starGraph k ℓ hℓ).Point) :
    dist (Point.vertex none : (starGraph k ℓ hℓ).Point) x =
      ∑ i : Fin k, starArmCoord ℓ hℓ i x := by
  by_cases hx : x = .vertex none
  · subst hx; simp
  · obtain ⟨i, hi_pos, _⟩ := existsUnique_starArmCoord_pos_of_ne_center ℓ hℓ hx
    obtain ⟨hx_eq, hother⟩ := eq_edgeMap_starArmCoord_of_pos ℓ hℓ hi_pos
    conv_lhs => rw [hx_eq]
    rw [dist_center_edgeMap_starGraph ℓ hℓ i ⟨hi_pos.le, starArmCoord_le_edgeLen ℓ hℓ i x⟩]
    exact (Finset.sum_eq_single i (fun j _ hji ↦ hother j hji)
      (fun hi_not ↦ absurd (Finset.mem_univ i) hi_not)).symm

end StarArmCoordAPI
end StarGraph

/-! ### 2. Path Cases $k = 1, 2$ and Open Conjecture for $k \ge 3$ -/

section PathCasesAndConjecture

/-- Combinatorial isomorphism between the $1$-star `starGraph 1 ℓ hℓ` and `segmentGraph (ℓ 0) _`. -/
def starGraphOneCombIsoSegmentGraph (ℓ : Fin 1 → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (starGraph 1 ℓ hℓ).CombIso (segmentGraph (ℓ 0) (hℓ 0)) where
  vEquiv :=
    { toFun := fun | none => false | some _ => true
      invFun := fun | false => none | true => some 0
      left_inv := fun | none => rfl | some i => congrArg some (Subsingleton.elim 0 i)
      right_inv := fun | false => rfl | true => rfl }
  bEdgeEquiv :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ 0
      left_inv := fun i ↦ Subsingleton.elim 0 i, right_inv := fun | () => rfl }
  rayEquiv := Equiv.refl Empty
  edgeLen_eq i := by rw [segmentGraph_edgeLen, starGraph_edgeLen, Subsingleton.elim i 0]
  endpoints_eq _ := rfl
  rayOrigin_eq r := r.elim

lemma starGraphOneCombIsoSegmentGraph_def (ℓ : Fin 1 → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (starGraphOneCombIsoSegmentGraph ℓ hℓ).vEquiv none = false ∧
      (starGraphOneCombIsoSegmentGraph ℓ hℓ).vEquiv (some 0) = true := ⟨rfl, rfl⟩

/-- The $1$-star metric graph is a single segment, so its critical speed is $0^+$. -/
@[simp] theorem criticalSpeed_starGraph_one (ℓ : Fin 1 → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    criticalSpeed (starGraph 1 ℓ hℓ) = ↑(CriticalSpeed.plus 0) :=
  (criticalSpeed_eq_of_combIso (starGraphOneCombIsoSegmentGraph ℓ hℓ)).trans
    (criticalSpeed_segmentGraph (ℓ 0) (hℓ 0))

/-- Combinatorial isomorphism between the $2$-star `starGraph 2 ℓ hℓ` and the interior subdivision
of `segmentGraph (ℓ 0 + ℓ 1) _` at coordinate `ℓ 0`. -/
def starGraphTwoCombIsoSubdivideSegment (ℓ : Fin 2 → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (starGraph 2 ℓ hℓ).CombIso
      ((segmentGraph (ℓ 0 + ℓ 1) (add_pos (hℓ 0) (hℓ 1))).subdivideEdge () (ℓ 0)
        ⟨hℓ 0, by rw [segmentGraph_edgeLen]; linarith [hℓ 1]⟩) where
  vEquiv := Equiv.optionCongr
    { toFun := fun i ↦ decide (i.1 = 1), invFun := fun | false => 0 | true => 1
      left_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨_ + 2, h⟩ => absurd h (by omega)
      right_inv := fun | false => rfl | true => rfl }
  bEdgeEquiv :=
    { toFun := fun i ↦ .inr (decide (i.1 = 1))
      invFun := fun
        | .inl e => (e.2 (Subsingleton.elim e.1 ())).elim | .inr false => 0 | .inr true => 1
      left_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨_ + 2, h⟩ => absurd h (by omega)
      right_inv := fun
        | .inl e => (e.2 (Subsingleton.elim e.1 ())).elim | .inr false => rfl | .inr true => rfl }
  rayEquiv := Equiv.refl Empty
  edgeLen_eq
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => by
      change (segmentGraph (ℓ 0 + ℓ 1) _).edgeLen () - ℓ 0 = ℓ 1
      rw [segmentGraph_edgeLen, add_sub_cancel_left]
    | ⟨_ + 2, h⟩ => absurd h (by omega)
  endpoints_eq | ⟨0, _⟩ => Sym2.eq_swap | ⟨1, _⟩ => rfl | ⟨_ + 2, h⟩ => absurd h (by omega)
  rayOrigin_eq r := r.elim

lemma starGraphTwoCombIsoSubdivideSegment_def (ℓ : Fin 2 → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (starGraphTwoCombIsoSubdivideSegment ℓ hℓ).vEquiv none = none ∧
      (starGraphTwoCombIsoSubdivideSegment ℓ hℓ).bEdgeEquiv 0 = .inr false ∧
      (starGraphTwoCombIsoSubdivideSegment ℓ hℓ).bEdgeEquiv 1 = .inr true := ⟨rfl, rfl, rfl⟩

/-- The $2$-star metric graph is isometric to a segment of length $\ell_0 + \ell_1$, so its critical
speed is $0^+$. -/
@[simp] theorem criticalSpeed_starGraph_two (ℓ : Fin 2 → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    criticalSpeed (starGraph 2 ℓ hℓ) = ↑(CriticalSpeed.plus 0) := by
  have ht₀ : ℓ 0 ∈ Set.Ioo 0 ((segmentGraph (ℓ 0 + ℓ 1) (add_pos (hℓ 0) (hℓ 1))).edgeLen ()) :=
    ⟨hℓ 0, by rw [segmentGraph_edgeLen]; linarith [hℓ 1]⟩
  have : Fact (segmentGraph (ℓ 0 + ℓ 1) (add_pos (hℓ 0) (hℓ 1))).IsPreconnected :=
    ⟨isPreconnected_segmentGraph _ _⟩
  have hsub_pre := isPreconnected_subdivideEdge _ _ _ ht₀ (isPreconnected_segmentGraph _ _)
  have : Fact ((segmentGraph (ℓ 0 + ℓ 1) (add_pos (hℓ 0) (hℓ 1))).subdivideEdge () (ℓ 0)
      ht₀).IsPreconnected := ⟨hsub_pre⟩
  exact (criticalSpeed_eq_of_combIso (starGraphTwoCombIsoSubdivideSegment ℓ hℓ)).trans
    ((criticalSpeed_eq_of_isometryEquiv
      ((segmentGraph (ℓ 0 + ℓ 1) (add_pos (hℓ 0) (hℓ 1))).subdivideEdgeIsometryEquiv () (ℓ 0)
        ht₀)).trans (criticalSpeed_segmentGraph (ℓ 0 + ℓ 1) (add_pos (hℓ 0) (hℓ 1))))

/-- Open conjecture of Berend and Boshernitzan (`arXiv:2512.18468v1`, Section 2) asserting that
for every $k \ge 3$ and positive arm lengths $\ell$, the critical speed of the $k$-star metric
graph equals $(2k - 3)^+$. -/
def StarCriticalSpeedConjecture : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i),
    criticalSpeed (starGraph k ℓ hℓ) = ↑(CriticalSpeed.plus (2 * (k : ℝ) - 3))

lemma starCriticalSpeedConjecture_def :
    StarCriticalSpeedConjecture = ∀ (k : ℕ), 3 ≤ k → ∀ (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i),
      criticalSpeed (starGraph k ℓ hℓ) = ↑(CriticalSpeed.plus (2 * (k : ℝ) - 3)) := rfl

@[grind =] lemma starCriticalSpeedConjecture_iff :
    StarCriticalSpeedConjecture ↔ ∀ (k : ℕ), 3 ≤ k → ∀ (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i),
      criticalSpeed (starGraph k ℓ hℓ) = ↑(CriticalSpeed.plus (2 * (k : ℝ) - 3)) := Iff.rfl

end PathCasesAndConjecture

/-! ### 3. Growth Root $\lambda > 1$ and Single-Arm Excursions -/

section GrowthRootAndExcursion

private lemma sum_Icc_one_pow_eq_mul_sum_range (x : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, x ^ j = x * ∑ r ∈ Finset.range m, x ^ r := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, pow_succ']; ring

private lemma one_add_mul_sum_range_pow_aux (x : ℝ) (m : ℕ) :
    1 + x * ∑ r ∈ Finset.range m, x ^ r = ∑ r ∈ Finset.range (m + 1), x ^ r := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, Finset.sum_range_succ (n := n + 1),
      pow_succ']

private lemma strictMonoOn_sum_Icc_pow {k : ℕ} (hk : 3 ≤ k) :
    StrictMonoOn (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (k - 2), x ^ j) (Set.Ici 0) :=
  fun _ hx₁ _ _ hlt ↦ Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    fun j hj ↦ pow_lt_pow_left₀ hlt (Set.mem_Ici.mp hx₁)
      (by have := (Finset.mem_Icc.mp hj).1; omega)

private lemma sum_Icc_one_pow_one {k : ℕ} (hk : 2 ≤ k) :
    (∑ j ∈ Finset.Icc 1 (k - 2), (1 : ℝ) ^ j) = (k : ℝ) - 2 := by
  rw [sum_Icc_one_pow_eq_mul_sum_range, one_mul]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub hk]
  norm_num

private lemma continuous_sum_pow (S : Finset ℕ) : Continuous (fun x : ℝ ↦ ∑ j ∈ S, x ^ j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hjs ih => simp only [Finset.sum_insert hjs]; exact (continuous_pow j).add ih

/-- For `k ≥ 3` and `s > 2k - 3`, there exists a unique positive real root `x > 0` of
`∑ j ∈ Finset.Icc 1 (k - 2), x ^ j = (s - 1) / 2`. -/
theorem existsUnique_starGrowthRoot {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) :
    ∃! x : ℝ, 0 < x ∧ ∑ j ∈ Finset.Icc 1 (k - 2), x ^ j = (s - 1) / 2 := by
  let φ : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Icc 1 (k - 2), x ^ j
  let B : ℝ := (s - 1) / 2
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hB_gt_one : 1 < B := by dsimp only [B]; linarith
  have hφ1 : φ 1 < B := by
    have h1 : φ 1 = (k : ℝ) - 2 := sum_Icc_one_pow_one (by omega)
    dsimp only [B]; linarith
  have hφB : B ≤ φ B := by
    have hmem : 1 ∈ Finset.Icc 1 (k - 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    simpa only [φ, pow_one] using Finset.single_le_sum (f := fun j ↦ B ^ j)
      (fun j _ ↦ pow_nonneg (by linarith) j) hmem
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hB_gt_one.le
    (continuous_sum_pow _).continuousOn ⟨hφ1.le, hφB⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_mem.1
  exact ⟨r, ⟨hr_pos, hr_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦
    (strictMonoOn_sum_Icc_pow hk).injOn (Set.mem_Ici.mpr hy_pos.le)
      (Set.mem_Ici.mpr hr_pos.le) (hy_eq.trans hr_eq.symm)⟩

/-- Unique positive real root $\lambda$ of $\sum_{j=1}^{k-2} x^j = \frac{s - 1}{2}$ for $k \ge 3$
and $s > 2k - 3$ (defaulting to `0` outside that domain). -/
noncomputable def starGrowthRoot (k : ℕ) (s : ℝ) : ℝ := by
  classical
  exact if h : 3 ≤ k ∧ 2 * (k : ℝ) - 3 < s then
    (existsUnique_starGrowthRoot h.1 h.2).choose else 0
lemma starGrowthRoot_def (k : ℕ) (s : ℝ) [Decidable (3 ≤ k ∧ 2 * (k : ℝ) - 3 < s)] :
    starGrowthRoot k s = if h : 3 ≤ k ∧ 2 * (k : ℝ) - 3 < s then
      (existsUnique_starGrowthRoot h.1 h.2).choose else 0 := by simp only [starGrowthRoot]
/-- Positivity of `starGrowthRoot k s` for `3 ≤ k` and `2k - 3 < s`. -/
theorem starGrowthRoot_pos {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) :
    0 < starGrowthRoot k s := by
  classical rw [starGrowthRoot_def]; simp only [hk, hs, and_self, ↓reduceDIte]
  exact (existsUnique_starGrowthRoot hk hs).choose_spec.1.1
/-- Defining polynomial identity `∑_{j=1}^{k-2} (starGrowthRoot k s)^j = (s - 1) / 2`. -/
theorem sum_pow_starGrowthRoot {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) :
    ∑ j ∈ Finset.Icc 1 (k - 2), (starGrowthRoot k s) ^ j = (s - 1) / 2 := by
  classical rw [starGrowthRoot_def]; simp only [hk, hs, and_self, ↓reduceDIte]
  exact (existsUnique_starGrowthRoot hk hs).choose_spec.1.2
/-- Uniqueness characterization of `starGrowthRoot k s` among positive reals. -/
theorem eq_starGrowthRoot_of_sum_pow {k : ℕ} (hk : 3 ≤ k) {s x : ℝ} (hs : 2 * (k : ℝ) - 3 < s)
    (hx : 0 < x) (hsum : ∑ j ∈ Finset.Icc 1 (k - 2), x ^ j = (s - 1) / 2) :
    x = starGrowthRoot k s := by
  classical rw [starGrowthRoot_def]; simp only [hk, hs, and_self, ↓reduceDIte]
  exact (existsUnique_starGrowthRoot hk hs).choose_spec.2 x ⟨hx, hsum⟩
/-- For `k ≥ 3` and `s > 2k - 3`, the growth factor satisfies `1 < starGrowthRoot k s`. -/
theorem one_lt_starGrowthRoot {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) :
    1 < starGrowthRoot k s := by
  by_contra! hle
  have hmono := (strictMonoOn_sum_Icc_pow hk).monotoneOn
    (Set.mem_Ici.mpr (starGrowthRoot_pos hk hs).le) (Set.mem_Ici.mpr zero_le_one) hle
  rw [sum_pow_starGrowthRoot hk hs, sum_Icc_one_pow_one (by omega)] at hmono; linarith
/-- For `k = 3` and `s > 3`, `starGrowthRoot 3 s = (s - 1) / 2`. -/
@[simp] theorem starGrowthRoot_three {s : ℝ} (hs : 3 < s) :
    starGrowthRoot 3 s = (s - 1) / 2 := by
  have hs' : 2 * ((3 : ℕ) : ℝ) - 3 < s := by norm_num; exact hs
  refine (eq_starGrowthRoot_of_sum_pow le_rfl hs' (by linarith) ?_).symm
  rw [show (3 - 2 : ℕ) = 1 from rfl, Finset.Icc_self, Finset.sum_singleton, pow_one]
/-- Factored geometric-sum identity `λ * ∑_{j=0}^{k-3} λ^j = (s - 1) / 2`. -/
theorem starGrowthRoot_geom_mul {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) :
    starGrowthRoot k s * ∑ j ∈ Finset.range (k - 2), (starGrowthRoot k s) ^ j = (s - 1) / 2 := by
  rw [← sum_Icc_one_pow_eq_mul_sum_range, sum_pow_starGrowthRoot hk hs]
/-- Telescoping identity `1 + λ * ∑_{j=0}^{m-1} λ^j = ∑_{j=0}^m λ^j` for `starGrowthRoot k s`. -/
theorem starGrowthRoot_one_add_geom_mul (k : ℕ) (s : ℝ) (m : ℕ) :
    1 + starGrowthRoot k s * ∑ j ∈ Finset.range m, (starGrowthRoot k s) ^ j =
      ∑ j ∈ Finset.range (m + 1), (starGrowthRoot k s) ^ j :=
  one_add_mul_sum_range_pow_aux (starGrowthRoot k s) m

/-- Single-arm excursion on `[t₀, t₀ + d]` along arm `i₀` of `starGraph k ℓ hℓ` at speed `s`:
starts at `.vertex none` at `t₀`, travels outward along arm `i₀` up to coordinate
`min (s * (d / 2)) (ℓ i₀)` at `t₀ + d / 2` (clamped at the leaf `some i₀` via `edgeMap`), and
returns to `.vertex none` at `t₀ + d`. -/
noncomputable def starExcursion {k : ℕ} (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (i₀ : Fin k) (s t₀ d : ℝ) (t : ℝ) : (starGraph k ℓ hℓ).Point :=
  (starGraph k ℓ hℓ).edgeMap i₀ (s * min (t - t₀) (t₀ + d - t))
lemma starExcursion_def {k : ℕ} (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (i₀ : Fin k) (s t₀ d t : ℝ) :
    starExcursion ℓ hℓ i₀ s t₀ d t =
      (starGraph k ℓ hℓ).edgeMap i₀ (s * min (t - t₀) (t₀ + d - t)) := rfl

section StarExcursionAPI
variable {k : ℕ} (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i₀ : Fin k)

@[simp] lemma starExcursion_left_of_nonneg {s t₀ d : ℝ} (hd : 0 ≤ d) :
    starExcursion ℓ hℓ i₀ s t₀ d t₀ = .vertex none := by
  rw [starExcursion_def, sub_self, add_sub_cancel_left, min_eq_left hd, mul_zero,
    (starGraph k ℓ hℓ).edgeMap_zero, starGraph_src]
@[simp] lemma starExcursion_right_of_nonneg {s t₀ d : ℝ} (hd : 0 ≤ d) :
    starExcursion ℓ hℓ i₀ s t₀ d (t₀ + d) = .vertex none := by
  rw [starExcursion_def, add_sub_cancel_left, sub_self, min_eq_right hd, mul_zero,
    (starGraph k ℓ hℓ).edgeMap_zero, starGraph_src]
lemma starExcursion_midpoint (s t₀ d : ℝ) :
    starExcursion ℓ hℓ i₀ s t₀ d (t₀ + d / 2) = (starGraph k ℓ hℓ).edgeMap i₀ (s * (d / 2)) := by
  rw [starExcursion_def, show t₀ + d / 2 - t₀ = d / 2 by ring,
    show t₀ + d - (t₀ + d / 2) = d / 2 by ring, min_self]

/-- Distance from the center `.vertex none` to `starExcursion` on `[t₀, t₀ + d]`. -/
theorem dist_center_starExcursion_le {s t₀ d t : ℝ} (hs : 0 ≤ s)
    (ht : t ∈ Set.Icc t₀ (t₀ + d)) :
    dist (Point.vertex none : (starGraph k ℓ hℓ).Point) (starExcursion ℓ hℓ i₀ s t₀ d t) ≤
      s * min (t - t₀) (t₀ + d - t) := by
  have h0 : (starGraph k ℓ hℓ).edgeMap i₀ 0 = .vertex none := by
    rw [(starGraph k ℓ hℓ).edgeMap_zero, starGraph_src]
  rw [starExcursion_def, ← h0]
  have hnn : 0 ≤ s * min (t - t₀) (t₀ + d - t) :=
    mul_nonneg hs (le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))
  simpa [abs_of_nonneg hnn] using
    (starGraph k ℓ hℓ).dist_edgeMap_le i₀ 0 (s * min (t - t₀) (t₀ + d - t))

/-- Pairwise distance bound `dist (starExcursion t₁) (starExcursion t₂) ≤ s * |t₁ - t₂|`. -/
theorem dist_starExcursion_le {s : ℝ} (hs : 0 ≤ s) (t₀ d t₁ t₂ : ℝ) :
    dist (starExcursion ℓ hℓ i₀ s t₀ d t₁) (starExcursion ℓ hℓ i₀ s t₀ d t₂) ≤
      s * |t₁ - t₂| := by
  calc dist ((starGraph k ℓ hℓ).edgeMap i₀ (s * min (t₁ - t₀) (t₀ + d - t₁)))
            ((starGraph k ℓ hℓ).edgeMap i₀ (s * min (t₂ - t₀) (t₀ + d - t₂)))
      ≤ |s * min (t₂ - t₀) (t₀ + d - t₂) - s * min (t₁ - t₀) (t₀ + d - t₁)| :=
        (starGraph k ℓ hℓ).dist_edgeMap_le i₀ _ _
    _ = s * |min (t₂ - t₀) (t₀ + d - t₂) - min (t₁ - t₀) (t₀ + d - t₁)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs]
    _ ≤ s * max |(t₂ - t₀) - (t₁ - t₀)| |(t₀ + d - t₂) - (t₀ + d - t₁)| :=
        mul_le_mul_of_nonneg_left (abs_min_sub_min_le_max _ _ _ _) hs
    _ = s * |t₁ - t₂| := by
        rw [show (t₂ - t₀) - (t₁ - t₀) = -(t₁ - t₂) by ring,
          show (t₀ + d - t₂) - (t₀ + d - t₁) = t₁ - t₂ by ring, abs_neg, max_self]

/-- `starExcursion` is globally `s.toNNReal`-Lipschitz whenever `0 ≤ s`. -/
theorem lipschitzWith_starExcursion {s : ℝ} (hs : 0 ≤ s) (t₀ d : ℝ) :
    LipschitzWith s.toNNReal (starExcursion ℓ hℓ i₀ s t₀ d) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    simpa [Real.coe_toNNReal s hs, Real.dist_eq] using dist_starExcursion_le ℓ hℓ i₀ hs t₀ d t₁ t₂

/-- `starExcursion` is `s.toNNReal`-Lipschitz on `[t₀, t₀ + d]` whenever `0 ≤ s`. -/
theorem lipschitzOnWith_starExcursion {s : ℝ} (hs : 0 ≤ s) (t₀ d : ℝ) :
    LipschitzOnWith s.toNNReal (starExcursion ℓ hℓ i₀ s t₀ d) (Set.Icc t₀ (t₀ + d)) :=
  (lipschitzWith_starExcursion ℓ hℓ i₀ hs t₀ d).lipschitzOnWith

/-- Along any `1`-Lipschitz trajectory `g` on `S`, the coordinate `starArmCoord ℓ hℓ i` can
decrease by at most `b - a` over `a ≤ b` in `S`. -/
theorem starArmCoord_sub_le_of_lipschitzOnWith {S : Set ℝ}
    {g : ℝ → (starGraph k ℓ hℓ).Point} (hg : LipschitzOnWith 1 g S) (i : Fin k) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    starArmCoord ℓ hℓ i (g a) - starArmCoord ℓ hℓ i (g b) ≤ b - a := by
  have hlip : dist (g b) (g a) ≤ |b - a| := by simpa [Real.dist_eq] using hg.dist_le_mul b hb a ha
  have hdiff := abs_starArmCoord_sub_le_dist ℓ hℓ i (g a) (g b)
  rw [dist_comm] at hdiff
  exact (le_abs_self _).trans ((hdiff.trans hlip).trans_eq (abs_of_nonneg (sub_nonneg.mpr hab)))

/-- If a speed-`s > 1` excursion on `[t₀, t₀ + d]` along arm `i₀` misses a `1`-Lipschitz
trajectory `g` starting strictly inside arm `i₀`, then `g` stays strictly on arm `i₀` throughout
`[t₀, t₀ + d]`, `s * (d / 2) < ℓ i₀`, and
`(s - 1) / 2 * d < starArmCoord ℓ hℓ i₀ (g (t₀ + d))`. -/
theorem excursion_outward_stay_and_bound {s t₀ d : ℝ} (hs1 : 1 < s) (hd : 0 < d)
    {f g : ℝ → (starGraph k ℓ hℓ).Point}
    (hf : Set.EqOn f (starExcursion ℓ hℓ i₀ s t₀ d) (Set.Icc t₀ (t₀ + d)))
    (hg : LipschitzOnWith 1 g (Set.Icc t₀ (t₀ + d))) (hg0 : 0 < starArmCoord ℓ hℓ i₀ (g t₀))
    (hmiss : ¬ ∃ t ∈ Set.Icc t₀ (t₀ + d), f t = g t) :
    (∀ t ∈ Set.Icc t₀ (t₀ + d), 0 < starArmCoord ℓ hℓ i₀ (g t)) ∧
      s * (d / 2) < ℓ i₀ ∧ (s - 1) / 2 * d < starArmCoord ℓ hℓ i₀ (g (t₀ + d)) := by
  have hs_pos : 0 < s := by linarith
  let ψ : ℝ → ℝ := fun t ↦
    starArmCoord ℓ hℓ i₀ (g t) - starArmCoord ℓ hℓ i₀ (starExcursion ℓ hℓ i₀ s t₀ d t)
  have hcont_ψ : ContinuousOn ψ (Set.Icc t₀ (t₀ + d)) :=
    ((continuous_starArmCoord ℓ hℓ i₀).comp_continuousOn hg.continuousOn).sub
      (((continuous_starArmCoord ℓ hℓ i₀).comp
        (lipschitzWith_starExcursion ℓ hℓ i₀ hs_pos.le t₀ d).continuous).continuousOn)
  have hψ0 : 0 < ψ t₀ := by
    dsimp only [ψ]; rw [starExcursion_left_of_nonneg ℓ hℓ i₀ hd.le, starArmCoord_center, sub_zero]
    exact hg0
  have hψ_pos_half : ∀ t ∈ Set.Icc t₀ (t₀ + d / 2), 0 < ψ t := by
    intro t₁ ht₁; by_contra! hle
    have hsub : Set.Icc t₀ t₁ ⊆ Set.Icc t₀ (t₀ + d) :=
      Set.Icc_subset_Icc_right (ht₁.2.trans (by linarith))
    obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc' ht₁.1 (hcont_ψ.mono hsub) ⟨hle, hψ0.le⟩
    have ht_gt : t₀ < t := lt_of_le_of_ne ht.1 fun heq ↦ by rw [← heq] at hψt; linarith
    have ht_half : t ≤ t₀ + d / 2 := ht.2.trans ht₁.2
    have hf_coord_pos : 0 < starArmCoord ℓ hℓ i₀ (starExcursion ℓ hℓ i₀ s t₀ d t) := by
      rw [starExcursion_def, min_eq_left (by linarith : t - t₀ ≤ t₀ + d - t),
        starArmCoord_edgeMap_self_clamp]
      exact lt_of_lt_of_le (lt_min (hℓ i₀) (mul_pos hs_pos (sub_pos.mpr ht_gt))) (le_max_right _ _)
    have heq_coord := sub_eq_zero.mp hψt
    have hg_pos : 0 < starArmCoord ℓ hℓ i₀ (g t) := heq_coord ▸ hf_coord_pos
    have hgt_eq : g t = starExcursion ℓ hℓ i₀ s t₀ d t := by
      rw [(eq_edgeMap_starArmCoord_of_pos ℓ hℓ hg_pos).1, heq_coord, starExcursion_def,
        edgeMap_starArmCoord_edgeMap]
    exact hmiss ⟨t, hsub ht, (hf (hsub ht)).trans hgt_eq.symm⟩
  have hmid_mem : t₀ + d / 2 ∈ Set.Icc t₀ (t₀ + d) := ⟨by linarith, by linarith⟩
  have hmid_ψ : 0 < ψ (t₀ + d / 2) := hψ_pos_half (t₀ + d / 2) ⟨by linarith, le_rfl⟩
  dsimp only [ψ] at hmid_ψ
  rw [starExcursion_midpoint, starArmCoord_edgeMap_self_clamp,
    max_eq_right (le_min (hℓ i₀).le (mul_nonneg hs_pos.le (by linarith)))] at hmid_ψ
  have hg_le_len := starArmCoord_le_edgeLen ℓ hℓ i₀ (g (t₀ + d / 2))
  have hslt : s * (d / 2) < ℓ i₀ := by by_contra! hge; rw [min_eq_left hge] at hmid_ψ; linarith
  rw [min_eq_right hslt.le] at hmid_ψ
  have hsecond_half : ∀ t ∈ Set.Icc (t₀ + d / 2) (t₀ + d),
      (s - 1) / 2 * d < starArmCoord ℓ hℓ i₀ (g t) := fun t ht ↦ by
    have hstep := starArmCoord_sub_le_of_lipschitzOnWith ℓ hℓ hg i₀ hmid_mem
      ⟨by linarith [ht.1], ht.2⟩ ht.1
    linarith [ht.2]
  refine ⟨fun t ht ↦ ?_, hslt, hsecond_half (t₀ + d) ⟨by linarith, le_rfl⟩⟩
  rcases le_total t (t₀ + d / 2) with h1 | h2
  · have hψt := hψ_pos_half t ⟨ht.1, h1⟩
    have hnn := starArmCoord_nonneg ℓ hℓ i₀ (starExcursion ℓ hℓ i₀ s t₀ d t)
    dsimp only [ψ] at hψt; linarith
  · linarith [hsecond_half t ⟨h2, ht.2⟩, mul_pos (by linarith : 0 < (s - 1) / 2) hd]

/-- A full-arm speed-`s > 0` excursion of duration `2 * ℓ i₀ / s` along arm `i₀` either captures
a continuous trajectory `g` or leaves `g` off the center and off arm `i₀` at the end of the
excursion. -/
theorem excursion_full_arm_clear_or_capture {s : ℝ} (hs : 0 < s)
    {f g : ℝ → (starGraph k ℓ hℓ).Point}
    (hf : Set.EqOn f (starExcursion ℓ hℓ i₀ s 0 (2 * ℓ i₀ / s)) (Set.Icc 0 (2 * ℓ i₀ / s)))
    (hg : ContinuousOn g (Set.Icc 0 (2 * ℓ i₀ / s)))
    (hmiss : ¬ ∃ t ∈ Set.Icc 0 (2 * ℓ i₀ / s), f t = g t) :
    g (2 * ℓ i₀ / s) ≠ .vertex none ∧ starArmCoord ℓ hℓ i₀ (g (2 * ℓ i₀ / s)) = 0 := by
  let T₁ : ℝ := 2 * ℓ i₀ / s
  have hT₁_pos : 0 < T₁ := div_pos (by linarith [hℓ i₀]) hs
  have hsT₁ : s * T₁ = 2 * ℓ i₀ := mul_div_cancel₀ _ hs.ne'
  have hfT₁ : starExcursion ℓ hℓ i₀ s 0 T₁ T₁ = .vertex none := by
    have h := starExcursion_right_of_nonneg ℓ hℓ i₀ (s := s) (t₀ := 0) hT₁_pos.le
    rwa [zero_add] at h
  refine ⟨fun heq ↦ hmiss ⟨T₁, ⟨hT₁_pos.le, le_rfl⟩,
    (hf ⟨hT₁_pos.le, le_rfl⟩).trans (hfT₁.trans heq.symm)⟩, ?_⟩
  by_contra hne0
  have hgT₁_pos := lt_of_le_of_ne (starArmCoord_nonneg ℓ hℓ i₀ (g T₁)) (Ne.symm hne0)
  let ψ : ℝ → ℝ := fun t ↦
    starArmCoord ℓ hℓ i₀ (g t) - starArmCoord ℓ hℓ i₀ (starExcursion ℓ hℓ i₀ s 0 T₁ t)
  have hsub : Set.Icc (T₁ / 2) T₁ ⊆ Set.Icc 0 T₁ := Set.Icc_subset_Icc_left (by linarith)
  have hcont_ψ : ContinuousOn ψ (Set.Icc (T₁ / 2) T₁) :=
    ((continuous_starArmCoord ℓ hℓ i₀).comp_continuousOn (hg.mono hsub)).sub
      (((continuous_starArmCoord ℓ hℓ i₀).comp
        (lipschitzWith_starExcursion ℓ hℓ i₀ hs.le 0 T₁).continuous).continuousOn)
  have hψ_mid : ψ (T₁ / 2) ≤ 0 := by
    dsimp only [ψ]
    have hmid := starExcursion_midpoint ℓ hℓ i₀ s 0 T₁
    rw [zero_add] at hmid
    have hs_half : s * (T₁ / 2) = (starGraph k ℓ hℓ).edgeLen i₀ := by
      rw [starGraph_edgeLen]; linarith
    rw [hmid, hs_half, (starGraph k ℓ hℓ).edgeMap_edgeLen, starGraph_tgt,
      starArmCoord_vertex_some_self]
    linarith [starArmCoord_le_edgeLen ℓ hℓ i₀ (g (T₁ / 2))]
  have hψ_end : 0 < ψ T₁ := by
    dsimp only [ψ]; rw [hfT₁, starArmCoord_center, sub_zero]; exact hgT₁_pos
  obtain ⟨t, ht, hψt⟩ :=
    intermediate_value_Icc (by linarith : T₁ / 2 ≤ T₁) hcont_ψ ⟨hψ_mid, hψ_end.le⟩
  have ht_lt : t < T₁ := lt_of_le_of_ne ht.2 fun heq ↦
    absurd (heq ▸ hψt : ψ T₁ = 0) hψ_end.ne'
  have hmin_eq : min (t - 0) (0 + T₁ - t) = T₁ - t := by
    have ht1 : T₁ / 2 ≤ t := ht.1
    rw [sub_zero, zero_add]
    exact min_eq_right (by linarith)
  have hparam_mem : s * (T₁ - t) ∈ Set.Icc 0 (ℓ i₀) :=
    ⟨mul_nonneg hs.le (sub_nonneg.mpr ht_lt.le), by
      have ht1 : T₁ / 2 ≤ t := ht.1
      have : s * (T₁ / 2) ≤ s * t := mul_le_mul_of_nonneg_left ht1 hs.le
      have : s * (T₁ - t) = s * T₁ - s * t := mul_sub s T₁ t
      linarith⟩
  have hf_coord : starArmCoord ℓ hℓ i₀ (starExcursion ℓ hℓ i₀ s 0 T₁ t) = s * (T₁ - t) := by
    rw [starExcursion_def, hmin_eq, starArmCoord_edgeMap_self ℓ hℓ i₀ hparam_mem]
  have heq_coord := sub_eq_zero.mp hψt
  have hg_pos : 0 < starArmCoord ℓ hℓ i₀ (g t) := by
    rw [heq_coord, hf_coord]; exact mul_pos hs (sub_pos.mpr ht_lt)
  have hgt_eq : g t = starExcursion ℓ hℓ i₀ s 0 T₁ t := by
    rw [(eq_edgeMap_starArmCoord_of_pos ℓ hℓ hg_pos).1, heq_coord, starExcursion_def,
      edgeMap_starArmCoord_edgeMap]
  exact hmiss ⟨t, hsub ht, (hf (hsub ht)).trans hgt_eq.symm⟩

end StarExcursionAPI
end GrowthRootAndExcursion

end Papers.arxiv_2512_18468
