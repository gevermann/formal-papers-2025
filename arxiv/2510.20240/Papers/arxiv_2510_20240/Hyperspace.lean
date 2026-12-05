module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Compact Hyperspaces, Normal Fuzzy Sets, and Level-Set Partitions

This module develops the topological and metric hyperspace foundations from the first half of
Section 2.2 of *Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni
López-Martínez (`arXiv:2510.20240v2`):
1. **Closed thickenings and Hausdorff distance** (`NonemptyCloseds`, `closedThickening`): closed
   $\varepsilon$-thickening characterizations on `NonemptyCompacts` and `NonemptyCloseds`, a
   bounded counterexample in `ℕ →ᵇ ℝ` at the boundary radius $\delta = 1$ without compactness, and
   binary and finite union subadditivity.
2. **Compact hyperextension** (`singletonCompact`, `hyperMap`): the isometric singleton map and the
   continuous hyperextension $\overline{f} : \mathcal{K}(X) \to \mathcal{K}(Y)$.
3. **Normal fuzzy sets and $\alpha$-level partitions** (`NormalFuzzySet`,
   `NormalFuzzySet.levelSet`, `charFuzzy`, `stepFuzzy`, `exists_strictMono_levelSet_partition`):
   normal upper-semicontinuous fuzzy sets with compact support closure, crisp and step fuzzy sets,
   level-set continuity, and finite $\varepsilon$-level partitions of `[0, 1]`.

## Main declarations

- `NonemptyCloseds`, `closedThickening`,
  `edist_le_ofReal_of_subset_closedThickening`,
  `edist_le_ofReal_iff_forall_gt_subset_closedThickening`,
  `dist_nonemptyCompacts_le_iff`,
  `dist_finset_sup'_nonemptyCompacts_le`
- `singletonCompact`, `Papers.arxiv_2510_20240.hyperMap`,
  `coe_iterate_hyperMap_apply`, `dist_singletonCompact_eq_sSup`,
  `exists_mem_dist_singletonCompact_eq`
- `NormalFuzzySet`, `NormalFuzzySet.levelSet`, `charFuzzy`,
  `stepFuzzy`, `exists_gt_dist_levelSet_lt`,
  `exists_strictMono_levelSet_partition`

## Source correspondence

`arXiv:2510.20240v2` (`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`),
Section 2, Subsection 2.2 (lines 359–385):
- `\label{Pro:Hausdorff}`: `edist_le_ofReal_of_subset_closedThickening`,
  `edist_le_ofReal_iff_forall_gt_subset_closedThickening`, `dist_nonemptyCompacts_le_iff`,
  `nonemptyCloseds_counterexample_edist_eq_one`,
  `not_subset_closedThickening_nonemptyCloseds_counterexample`,
  `edist_sup_closeds_le`, `dist_sup_nonemptyCompacts_le`, `dist_finset_sup'_nonemptyCompacts_le`
- `\label{Lem:eps.pisos}`: `exists_strictMono_levelSet_partition`

## Formalization Notes

In `arXiv:2510.20240v2` (`\label{Pro:Hausdorff}` part (a), lines 367–370), Proposition 2.2(a)
states for arbitrary nonempty closed sets $C_1, C_2 \in \mathcal{C}(X)$ and $\varepsilon \ge 0$
that $d_H(C_1, C_2) \le \varepsilon$ iff $C_1 \subseteq C_2 + \varepsilon$ and
$C_2 \subseteq C_1 + \varepsilon$. Without compactness, only the $\delta > \varepsilon$
characterization (`edist_le_ofReal_iff_forall_gt_subset_closedThickening`) holds in general, whereas
at $\delta = \varepsilon$ the forward inclusion fails on bounded closed sets in `ℕ →ᵇ ℝ`
(`nonemptyCloseds_counterexample_edist_eq_one`,
`not_subset_closedThickening_nonemptyCloseds_counterexample`). On `NonemptyCompacts X`
(`dist_nonemptyCompacts_le_iff`), compactness guarantees the exact $\delta = \varepsilon$
equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open Set Filter TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section HausdorffHyperspace

/-- The hyperspace $\mathcal{C}(X)$ of nonempty closed subsets of a topological space `X`. -/
abbrev NonemptyCloseds (X : Type*) [TopologicalSpace X] : Type _ :=
  {C : Closeds X // (C : Set X).Nonempty}

/-- The closed $\varepsilon$-thickening $\{x \in X : \exists y \in Y,\, \mathrm{dist}(x, y) \le
\varepsilon\}$ of `Y` in a pseudometric space. -/
def closedThickening {X : Type*} [PseudoMetricSpace X] (Y : Set X) (ε : ℝ) : Set X :=
  {x : X | ∃ y ∈ Y, dist x y ≤ ε}

/-- Definitional unfolding of `closedThickening`. -/
lemma closedThickening_def {X : Type*} [PseudoMetricSpace X] (Y : Set X) (ε : ℝ) :
    closedThickening Y ε = {x : X | ∃ y ∈ Y, dist x y ≤ ε} := rfl

@[simp, grind =] lemma mem_closedThickening_iff {X : Type*} [PseudoMetricSpace X] {Y : Set X}
    {ε : ℝ} {x : X} : x ∈ closedThickening Y ε ↔ ∃ y ∈ Y, dist x y ≤ ε := Iff.rfl

/-- Inclusion of a set in its closed $\varepsilon$-thickening for $\varepsilon \ge 0$. -/
lemma self_subset_closedThickening {X : Type*} [PseudoMetricSpace X] (Y : Set X) {ε : ℝ}
    (hε : 0 ≤ ε) : Y ⊆ closedThickening Y ε := fun x hx ↦ ⟨x, hx, by simpa using hε⟩

/-- Monotonicity of closed $\varepsilon$-thickenings under set inclusion. -/
lemma closedThickening_mono {X : Type*} [PseudoMetricSpace X] {Y₁ Y₂ : Set X}
    (h : Y₁ ⊆ Y₂) (ε : ℝ) : closedThickening Y₁ ε ⊆ closedThickening Y₂ ε :=
  fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, h hy, hxy⟩

section MetricCloseds
variable {X : Type*} [MetricSpace X]

/-- Mutual inclusion in closed $\varepsilon$-thickenings implies `edist C₁.1 C₂.1 ≤ ofReal ε`. -/
theorem edist_le_ofReal_of_subset_closedThickening {C₁ C₂ : NonemptyCloseds X} {ε : ℝ}
    (h₁₂ : (C₁.1 : Set X) ⊆ closedThickening C₂.1 ε)
    (h₂₁ : (C₂.1 : Set X) ⊆ closedThickening C₁.1 ε) :
    edist C₁.1 C₂.1 ≤ ENNReal.ofReal ε := by
  rw [Closeds.edist_eq]
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rcases h₁₂ hx with ⟨y, hy, hxy⟩; exact ⟨y, hy, edist_dist x y ▸ ENNReal.ofReal_le_ofReal hxy⟩
  · rcases h₂₁ hy with ⟨x, hx, hyx⟩; exact ⟨x, hx, edist_dist y x ▸ ENNReal.ofReal_le_ofReal hyx⟩

/-- Characterization of Hausdorff extended distance on `NonemptyCloseds X` via closed
$\delta$-thickenings for all $\delta > \varepsilon$. -/
theorem edist_le_ofReal_iff_forall_gt_subset_closedThickening (C₁ C₂ : NonemptyCloseds X)
    {ε : ℝ} (hε : 0 ≤ ε) :
    edist C₁.1 C₂.1 ≤ ENNReal.ofReal ε ↔
      ∀ δ > ε, (C₁.1 : Set X) ⊆ closedThickening C₂.1 δ ∧
        (C₂.1 : Set X) ⊆ closedThickening C₁.1 δ := by
  refine ⟨fun hed δ hδ ↦ ?_, fun h ↦ ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_⟩
  · have hδ0 : 0 < δ := hε.trans_lt hδ
    have hlt : Metric.hausdorffEDist (C₁.1 : Set X) C₂.1 < ENNReal.ofReal δ :=
      hed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ0).mpr hδ)
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rcases Metric.exists_edist_lt_of_hausdorffEDist_lt hx hlt with ⟨y, hy, hxy⟩
      exact ⟨y, hy, ((ENNReal.ofReal_lt_ofReal_iff hδ0).mp (edist_dist x y ▸ hxy)).le⟩
    · rw [Metric.hausdorffEDist_comm] at hlt
      rcases Metric.exists_edist_lt_of_hausdorffEDist_lt hy hlt with ⟨x, hx, hyx⟩
      exact ⟨x, hx, ((ENNReal.ofReal_lt_ofReal_iff hδ0).mp (edist_dist y x ▸ hyx)).le⟩
  · rcases h (ε + (η : ℝ)) (lt_add_of_pos_right ε (NNReal.coe_pos.mpr hη)) with ⟨h₁₂, h₂₁⟩
    have hle := edist_le_ofReal_of_subset_closedThickening h₁₂ h₂₁
    rwa [ENNReal.ofReal_add hε (NNReal.coe_nonneg η), ENNReal.ofReal_coe_nnreal] at hle

/-- Exact Hausdorff distance thickening equivalence on `NonemptyCompacts X` for `0 ≤ ε`. -/
theorem dist_nonemptyCompacts_le_iff (K₁ K₂ : NonemptyCompacts X) {ε : ℝ} (hε : 0 ≤ ε) :
    dist K₁ K₂ ≤ ε ↔
      (K₁ : Set X) ⊆ closedThickening K₂ ε ∧ (K₂ : Set X) ⊆ closedThickening K₁ ε := by
  refine ⟨fun hd ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨h₁₂, h₂₁⟩ ↦
    Metric.hausdorffDist_le_of_mem_dist hε h₁₂ h₂₁⟩
  · rcases K₂.isCompact.exists_infDist_eq_dist K₂.nonempty x with ⟨y, hy, hxy⟩
    exact ⟨y, hy, hxy ▸ (Metric.infDist_le_hausdorffDist_of_mem hx (edist_ne_top K₁ K₂)).trans hd⟩
  · rcases K₁.isCompact.exists_infDist_eq_dist K₁.nonempty y with ⟨x, hx, hyx⟩
    rw [dist_comm] at hd
    exact ⟨x, hx, hyx ▸ (Metric.infDist_le_hausdorffDist_of_mem hy (edist_ne_top K₂ K₁)).trans hd⟩

/-- Sandwich inequality for Hausdorff distance along nested nonempty compacts. -/
lemma dist_nonemptyCompacts_le_of_subset_of_subset {A B C : NonemptyCompacts X}
    (hAB : (A : Set X) ⊆ B) (hBC : (B : Set X) ⊆ C) :
    dist B A ≤ dist C A ∧ dist C B ≤ dist C A := by
  rcases (dist_nonemptyCompacts_le_iff C A dist_nonneg).mp le_rfl with ⟨hCA, -⟩
  exact ⟨(dist_nonemptyCompacts_le_iff B A dist_nonneg).mpr
      ⟨hBC.trans hCA, hAB.trans (self_subset_closedThickening (B : Set X) dist_nonneg)⟩,
    (dist_nonemptyCompacts_le_iff C B dist_nonneg).mpr
      ⟨hCA.trans (closedThickening_mono hAB _),
       hBC.trans (self_subset_closedThickening (C : Set X) dist_nonneg)⟩⟩

/-- Union subadditivity of Hausdorff extended distance on `Closeds X`. -/
theorem edist_sup_closeds_le (C₁ C₂ D₁ D₂ : Closeds X) :
    edist (C₁ ⊔ D₁) (C₂ ⊔ D₂) ≤ max (edist C₁ C₂) (edist D₁ D₂) := Metric.hausdorffEDist_union_le

/-- Union subadditivity of Hausdorff distance on `NonemptyCompacts X`. -/
theorem dist_sup_nonemptyCompacts_le (K₁ K₂ L₁ L₂ : NonemptyCompacts X) :
    dist (K₁ ⊔ K₂) (L₁ ⊔ L₂) ≤ max (dist K₁ L₁) (dist K₂ L₂) := by
  have hfin : max (edist K₁ L₁) (edist K₂ L₂) ≠ ⊤ :=
    (max_lt_iff.mpr ⟨(edist_ne_top K₁ L₁).lt_top, (edist_ne_top K₂ L₂).lt_top⟩).ne
  rw [dist_edist (K₁ ⊔ K₂) (L₁ ⊔ L₂), dist_edist K₁ L₁, dist_edist K₂ L₂,
    ← ENNReal.toReal_max (edist_ne_top K₁ L₁) (edist_ne_top K₂ L₂)]
  exact ENNReal.toReal_mono hfin Metric.hausdorffEDist_union_le

/-- Finite-union subadditivity of Hausdorff distance on `NonemptyCompacts X`. -/
theorem dist_finset_sup'_nonemptyCompacts_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (K L : ι → NonemptyCompacts X) :
    dist (s.sup' hs K) (s.sup' hs L) ≤ s.sup' hs (fun i ↦ dist (K i) (L i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a t _ hne ih =>
    simp only [Finset.sup'_cons hne]
    exact (dist_sup_nonemptyCompacts_le (K a) _ (L a) _).trans (max_le_max le_rfl ih)

end MetricCloseds

/-- Coordinate spike sequence $(1 + (k + 1)^{-1}) e_k$ in `ℕ →ᵇ ℝ`. -/
noncomputable def counterexampleSeq (k : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ ↦ if n = k then 1 + ((k : ℝ) + 1)⁻¹ else 0) (1 + ((k : ℝ) + 1)⁻¹) fun n ↦ by
      split_ifs <;> [rw [Real.norm_of_nonneg (by positivity)]; (rw [norm_zero]; positivity)]

lemma norm_counterexampleSeq (k : ℕ) : ‖counterexampleSeq k‖ = 1 + ((k : ℝ) + 1)⁻¹ := by
  have hc : 0 < 1 + ((k : ℝ) + 1)⁻¹ := by positivity
  refine le_antisymm ((BoundedContinuousFunction.norm_le hc.le).mpr fun n ↦ ?_) ?_
  · change ‖if n = k then 1 + ((k : ℝ) + 1)⁻¹ else (0 : ℝ)‖ ≤ _
    split_ifs <;> [rw [Real.norm_of_nonneg hc.le]; (rw [norm_zero]; exact hc.le)]
  · have hle := BoundedContinuousFunction.norm_coe_le_norm (counterexampleSeq k) k
    change ‖if k = k then 1 + ((k : ℝ) + 1)⁻¹ else (0 : ℝ)‖ ≤ _ at hle
    simp only [↓reduceIte, Real.norm_of_nonneg hc.le] at hle; exact hle

lemma one_lt_dist_counterexampleSeq {j k : ℕ} (hjk : j ≠ k) :
    1 < dist (counterexampleSeq j) (counterexampleSeq k) := by
  rw [dist_eq_norm]
  have hc : 0 < 1 + ((j : ℝ) + 1)⁻¹ := by positivity
  have hle :=
    BoundedContinuousFunction.norm_coe_le_norm (counterexampleSeq j - counterexampleSeq k) j
  have heval : ‖(counterexampleSeq j - counterexampleSeq k) j‖ = 1 + ((j : ℝ) + 1)⁻¹ := by
    rw [sub_apply]
    change ‖(if j = j then 1 + ((j : ℝ) + 1)⁻¹ else 0) -
      (if j = k then 1 + ((k : ℝ) + 1)⁻¹ else 0)‖ = _
    simp only [↓reduceIte, hjk, sub_zero, Real.norm_of_nonneg hc.le]
  have hpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
  linarith

lemma isClosed_of_pairwise_one_le_dist {Y : Type*} [MetricSpace Y] {S : Set Y}
    (hsep : S.Pairwise fun x y ↦ 1 ≤ dist x y) : IsClosed S := by
  rw [← closure_subset_iff_isClosed]; intro x hx; by_contra hxS
  rcases Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num) with ⟨z₁, hz₁S, hxz₁⟩
  rcases Metric.mem_closure_iff.mp hx (min (1 / 2 : ℝ) (dist x z₁))
    (lt_min (by norm_num) (dist_pos.mpr fun h : x = z₁ ↦ hxS (h ▸ hz₁S))) with ⟨z₂, hz₂S, hxz₂⟩
  have hz₁₂_ne : z₁ ≠ z₂ := fun h : z₁ = z₂ ↦ (lt_min_iff.mp (h ▸ hxz₂)).2.false
  linarith [hsep hz₁S hz₂S hz₁₂_ne, dist_triangle z₁ x z₂, dist_comm z₁ x, (lt_min_iff.mp hxz₂).1]

/-- First nonempty closed set $C_1 = \{0\} \cup \{(1 + \frac{1}{k+1}) e_k : k \in \mathbb{N}\}$
in `ℕ →ᵇ ℝ` witnessing that boundary closed-thickening fails without compactness. -/
noncomputable def counterexampleClosedOne : NonemptyCloseds (ℕ →ᵇ ℝ) :=
  ⟨⟨insert 0 (Set.range counterexampleSeq), isClosed_of_pairwise_one_le_dist fun a ha b hb hab ↦ by
      rcases ha with rfl | ⟨j, rfl⟩ <;> rcases hb with rfl | ⟨k, rfl⟩
      · exact (hab rfl).elim
      · rw [dist_zero_left, norm_counterexampleSeq]; exact le_add_of_nonneg_right (by positivity)
      · rw [dist_zero_right, norm_counterexampleSeq]; exact le_add_of_nonneg_right (by positivity)
      · exact (one_lt_dist_counterexampleSeq fun h ↦ hab (congrArg counterexampleSeq h)).le⟩,
    ⟨0, Set.mem_insert 0 _⟩⟩

/-- Second nonempty closed set $C_2 = \{(1 + \frac{1}{k+1}) e_k : k \in \mathbb{N}\}$ in `ℕ →ᵇ ℝ`
witnessing that boundary closed-thickening fails without compactness. -/
noncomputable def counterexampleClosedTwo : NonemptyCloseds (ℕ →ᵇ ℝ) :=
  ⟨⟨Set.range counterexampleSeq, isClosed_of_pairwise_one_le_dist fun a ha b hb hab ↦ by
      rcases ha with ⟨j, rfl⟩; rcases hb with ⟨k, rfl⟩
      exact (one_lt_dist_counterexampleSeq fun h ↦ hab (congrArg counterexampleSeq h)).le⟩,
    ⟨counterexampleSeq 0, ⟨0, rfl⟩⟩⟩

/-- `counterexampleClosedTwo` is bounded in `ℕ →ᵇ ℝ`. -/
theorem isBounded_counterexampleClosedTwo :
    Bornology.IsBounded (counterexampleClosedTwo.1 : Set (ℕ →ᵇ ℝ)) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℕ →ᵇ ℝ)).mpr ⟨2, fun x hx ↦ ?_⟩
  rcases (show x ∈ Set.range counterexampleSeq from hx) with ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_counterexampleSeq]
  linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ (k : ℝ) + 1)]

/-- `counterexampleClosedOne` is bounded in `ℕ →ᵇ ℝ`. -/
theorem isBounded_counterexampleClosedOne :
    Bornology.IsBounded (counterexampleClosedOne.1 : Set (ℕ →ᵇ ℝ)) :=
  isBounded_counterexampleClosedTwo.insert 0

/-- `counterexampleClosedOne` and `counterexampleClosedTwo` have `edist = ENNReal.ofReal 1`. -/
theorem nonemptyCloseds_counterexample_edist_eq_one :
    edist counterexampleClosedOne.1 counterexampleClosedTwo.1 = ENNReal.ofReal 1 := by
  apply le_antisymm
  · rw [edist_le_ofReal_iff_forall_gt_subset_closedThickening counterexampleClosedOne
      counterexampleClosedTwo zero_le_one]
    intro δ hδ; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases (show x ∈ insert (0 : ℕ →ᵇ ℝ) (Set.range counterexampleSeq) from hx) with
        rfl | ⟨k, rfl⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hδ)
        refine ⟨counterexampleSeq k, ⟨k, rfl⟩, ?_⟩
        rw [one_div] at hk; rw [dist_zero_left, norm_counterexampleSeq]; linarith
      · exact ⟨counterexampleSeq k, ⟨k, rfl⟩, by simpa using zero_le_one.trans hδ.le⟩
    · rcases (show x ∈ Set.range counterexampleSeq from hx) with ⟨k, rfl⟩
      exact ⟨counterexampleSeq k, (Set.mem_insert_of_mem 0 ⟨k, rfl⟩ :
        counterexampleSeq k ∈ (counterexampleClosedOne.1 : Set _)),
        by simpa using zero_le_one.trans hδ.le⟩
  · rw [ENNReal.ofReal_one, Closeds.edist_eq]
    refine le_trans ?_ (Metric.infEDist_le_hausdorffEDist_of_mem
      (Set.mem_insert 0 _ : (0 : ℕ →ᵇ ℝ) ∈ (counterexampleClosedOne.1 : Set (ℕ →ᵇ ℝ))))
    rw [Metric.le_infEDist]; intro y hy
    rcases (show y ∈ Set.range counterexampleSeq from hy) with ⟨k, rfl⟩
    rw [edist_dist, dist_zero_left, norm_counterexampleSeq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

/-- The real Hausdorff distance between `counterexampleClosedOne` and `counterexampleClosedTwo`
equals `1`. -/
theorem nonemptyCloseds_counterexample_hausdorffDist_eq_one :
    Metric.hausdorffDist (counterexampleClosedOne.1 : Set (ℕ →ᵇ ℝ))
      (counterexampleClosedTwo.1 : Set (ℕ →ᵇ ℝ)) = 1 := by
  rw [Metric.hausdorffDist, ← Closeds.edist_eq, nonemptyCloseds_counterexample_edist_eq_one,
    ENNReal.toReal_ofReal zero_le_one]

/-- `counterexampleClosedOne` is not contained in `closedThickening counterexampleClosedTwo 1`. -/
theorem not_subset_closedThickening_nonemptyCloseds_counterexample :
    ¬ ((counterexampleClosedOne.1 : Set (ℕ →ᵇ ℝ)) ⊆
      closedThickening counterexampleClosedTwo.1 1) := by
  intro hsub
  rcases hsub (Set.mem_insert 0 _ : (0 : ℕ →ᵇ ℝ) ∈ (counterexampleClosedOne.1 : Set (ℕ →ᵇ ℝ)))
    with ⟨y, hy, hk⟩
  rcases (show y ∈ Set.range counterexampleSeq from hy) with ⟨k, rfl⟩
  rw [dist_zero_left, norm_counterexampleSeq] at hk
  linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]

end HausdorffHyperspace

section HyperMap

section TopologicalHyperMap
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The singleton nonempty compact subset `{x}` associated to `x : X`. -/
def singletonCompact (x : X) : NonemptyCompacts X := {x}

/-- Definitional unfolding of `singletonCompact`. -/
lemma singletonCompact_def (x : X) : singletonCompact x = ({x} : NonemptyCompacts X) := rfl
@[simp, grind =] lemma coe_singletonCompact (x : X) :
    ((singletonCompact x : NonemptyCompacts X) : Set X) = {x} := rfl
@[simp, grind =] lemma mem_singletonCompact_iff {x y : X} : y ∈ singletonCompact x ↔ y = x :=
  Iff.rfl
lemma singletonCompact_injective : Function.Injective (singletonCompact (X := X)) :=
  NonemptyCompacts.singleton_injective

/-- Bundled continuous hyperextension $\overline{f} : \mathcal{K}(X) \to \mathcal{K}(Y)$ sending
each nonempty compact set `K` to `f '' K`. -/
def hyperMap (f : C(X, Y)) : C(NonemptyCompacts X, NonemptyCompacts Y) :=
  ⟨NonemptyCompacts.map f f.continuous, f.continuous.nonemptyCompacts_map⟩

/-- Definitional unfolding of `hyperMap`. -/
lemma hyperMap_def (f : C(X, Y)) :
    hyperMap f = ⟨NonemptyCompacts.map f f.continuous, f.continuous.nonemptyCompacts_map⟩ := rfl
@[simp, grind =] theorem coe_hyperMap_apply (f : C(X, Y)) (K : NonemptyCompacts X) :
    ((hyperMap f K : NonemptyCompacts Y) : Set Y) = f '' (K : Set X) := rfl
@[simp, grind =] theorem hyperMap_singletonCompact (f : C(X, Y)) (x : X) :
    hyperMap f (singletonCompact x) = singletonCompact (f x) := by ext; simp
@[simp, grind =] lemma hyperMap_id :
    hyperMap (ContinuousMap.id X) = ContinuousMap.id (NonemptyCompacts X) := by ext K x; simp

/-- Functoriality of `hyperMap` under composition of continuous maps. -/
theorem hyperMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    hyperMap (g.comp f) = (hyperMap g).comp (hyperMap f) := by ext K z; simp [Set.image_image]

@[simp, grind =] lemma hyperMap_sup (f : C(X, Y)) (K L : NonemptyCompacts X) :
    hyperMap f (K ⊔ L) = hyperMap f K ⊔ hyperMap f L := by ext y; simp [Set.image_union]

/-- Carrier of the `n`-th iterate of `hyperMap f`: `((hyperMap f)^[n] K : Set X) = f^[n] '' K`. -/
theorem coe_iterate_hyperMap_apply (f : C(X, X)) (n : ℕ) (K : NonemptyCompacts X) :
    (((⇑(hyperMap f))^[n] K : NonemptyCompacts X) : Set X) = (⇑f)^[n] '' (K : Set X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_hyperMap_apply, ih, ← Set.image_comp,
      ← Function.iterate_succ']

@[simp, grind =] lemma iterate_hyperMap_singletonCompact (f : C(X, X)) (n : ℕ) (x : X) :
    (⇑(hyperMap f))^[n] (singletonCompact x) = singletonCompact ((⇑f)^[n] x) := by
  ext y
  rw [coe_iterate_hyperMap_apply, coe_singletonCompact, coe_singletonCompact, Set.image_singleton]

end TopologicalHyperMap

/-- The singleton embedding `singletonCompact : X → NonemptyCompacts X` is an isometry. -/
theorem isometry_singletonCompact {X : Type*} [MetricSpace X] :
    Isometry (singletonCompact (X := X)) := NonemptyCompacts.isometry_singleton

@[simp, grind =] lemma dist_singletonCompact {X : Type*} [MetricSpace X] (x y : X) :
    dist (singletonCompact x) (singletonCompact y) = dist x y :=
  isometry_singletonCompact.dist_eq x y

/-- `dist (singletonCompact x) K` equals `sSup ((dist x ·) '' K)`. -/
theorem dist_singletonCompact_eq_sSup {X : Type*} [MetricSpace X] (x : X)
    (K : NonemptyCompacts X) :
    dist (singletonCompact x) K = sSup ((dist x ·) '' (K : Set X)) := by
  have hK_img : IsCompact ((dist x ·) '' (K : Set X)) :=
    K.isCompact.image (continuous_const.dist continuous_id)
  apply le_antisymm
  · rcases K.nonempty with ⟨y₀, hy₀⟩
    refine (dist_nonemptyCompacts_le_iff (singletonCompact x) K
      (dist_nonneg.trans (le_csSup hK_img.bddAbove ⟨y₀, hy₀, rfl⟩))).mpr
      ⟨by rintro _ rfl; exact ⟨y₀, hy₀, le_csSup hK_img.bddAbove ⟨y₀, hy₀, rfl⟩⟩,
       fun y hy ↦ ⟨x, rfl, dist_comm y x ▸ le_csSup hK_img.bddAbove ⟨y, hy, rfl⟩⟩⟩
  · rcases (dist_nonemptyCompacts_le_iff (singletonCompact x) K dist_nonneg).mp le_rfl with
      ⟨_, hKx⟩
    refine csSup_le (K.nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩; rcases hKx hy with ⟨z, rfl, hyz⟩; simpa [dist_comm] using hyz

/-- `dist (singletonCompact x) K` is attained at a point of `K`. -/
theorem exists_mem_dist_singletonCompact_eq {X : Type*} [MetricSpace X] (x : X)
    (K : NonemptyCompacts X) :
    ∃ y ∈ K, dist (singletonCompact x) K = dist x y ∧ ∀ z ∈ K, dist x z ≤ dist x y := by
  have hK_img : IsCompact ((dist x ·) '' (K : Set X)) :=
    K.isCompact.image (continuous_const.dist continuous_id)
  rcases hK_img.sSup_mem (K.nonempty.image _) with ⟨y, hy, hsup⟩
  exact ⟨y, hy, (dist_singletonCompact_eq_sSup x K).trans hsup.symm,
    fun z hz ↦ (le_csSup hK_img.bddAbove ⟨z, hz, rfl⟩).trans_eq hsup.symm⟩

end HyperMap

section NormalFuzzySets

/-- The space $\mathcal{F}(X)$ of normal fuzzy sets on a topological space `X`: upper
semicontinuous functions $u : X \to [0, 1]$ with compact support closure and attaining `1`. -/
@[ext] structure NormalFuzzySet (X : Type*) [TopologicalSpace X] where
  /-- Underlying membership grade function `X → ℝ`. -/ toFun : X → ℝ
  /-- Membership grades are nonnegative everywhere. -/ nonneg : ∀ x : X, 0 ≤ toFun x
  /-- Membership grades are bounded above by `1` everywhere. -/ le_one : ∀ x : X, toFun x ≤ 1
  /-- Upper semicontinuity of the membership function. -/
  upperSemicontinuous : UpperSemicontinuous toFun
  /-- Compactness of the zero-level set $\overline{\{x : u(x) > 0\}}$. -/
  isCompact_closure_support : IsCompact (closure {x : X | 0 < toFun x})
  /-- Normality: the maximum grade `1` is attained at some point of `X`. -/
  exists_eq_one : ∃ x : X, toFun x = 1

namespace NormalFuzzySet
variable {X : Type*} [TopologicalSpace X]

instance instFunLike : FunLike (NormalFuzzySet X) X ℝ where
  coe := toFun
  coe_injective u v h := by cases u; cases v; congr

@[simp, grind =] lemma mk_apply (f : X → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (husc : UpperSemicontinuous f) (hcomp : IsCompact (closure {x | 0 < f x}))
    (hex : ∃ x, f x = 1) (x : X) :
    (⟨f, h0, h1, husc, hcomp, hex⟩ : NormalFuzzySet X) x = f x := rfl
@[simp] lemma toFun_eq_coe (u : NormalFuzzySet X) : u.toFun = ⇑u := rfl

/-- Evaluation of a normal fuzzy set as a point of `unitInterval`. -/
def toUnitInterval (u : NormalFuzzySet X) (x : X) : unitInterval := ⟨u x, u.nonneg x, u.le_one x⟩
@[simp, grind =] lemma coe_toUnitInterval (u : NormalFuzzySet X) (x : X) :
    (u.toUnitInterval x : ℝ) = u x := rfl
lemma isUnitIntervalValued (u : NormalFuzzySet X) : FuzzySet.IsUnitIntervalValued u Set.univ :=
  ⟨fun x _ ↦ ⟨u.nonneg x, u.le_one x⟩⟩
lemma isClosed_superlevel (u : NormalFuzzySet X) (c : ℝ) : IsClosed {x : X | c ≤ u x} :=
  u.upperSemicontinuous.isClosed_preimage c
lemma fuzzySupport_univ_eq (u : NormalFuzzySet X) :
    FuzzySet.fuzzySupport u Set.univ = {x : X | 0 < u x} := by ext x; simp

/-- The $\alpha$-level set $u_\alpha \in \mathcal{K}(X)$ of `u` at level `α : unitInterval`, with
underlying set `FuzzySet.alphaCut u Set.univ (α : ℝ)`. -/
noncomputable def levelSet (u : NormalFuzzySet X) (α : unitInterval) : NonemptyCompacts X where
  carrier := FuzzySet.alphaCut u Set.univ (α : ℝ)
  isCompact' := by
    have hclosed : IsClosed (FuzzySet.alphaCut u Set.univ (α : ℝ)) :=
      FuzzySet.isClosed_alphaCut_of_isClosed_superlevel
        (fun c _ ↦ by simpa using u.isClosed_superlevel c) (α : ℝ)
    have h0 : IsCompact (FuzzySet.alphaCut u Set.univ 0) := by
      rw [FuzzySet.alphaCut_zero, u.fuzzySupport_univ_eq]; exact u.isCompact_closure_support
    exact h0.of_isClosed_subset hclosed (FuzzySet.alphaCut_antitone u Set.univ α.2.1)
  nonempty' := by
    rcases u.exists_eq_one with ⟨x₁, hx₁⟩
    exact ⟨x₁, FuzzySet.alphaCut_antitone u Set.univ α.2.2
      ((FuzzySet.mem_alphaCut_of_pos one_pos).mpr ⟨Set.mem_univ x₁, hx₁.ge⟩)⟩

lemma coe_levelSet (u : NormalFuzzySet X) (α : unitInterval) :
    (u.levelSet α : Set X) = FuzzySet.alphaCut u Set.univ (α : ℝ) := rfl

/-- At `α = 0`, `u.levelSet 0` is `closure {x : X | 0 < u x}`. -/
@[simp, grind =] theorem coe_levelSet_zero (u : NormalFuzzySet X) :
    (u.levelSet 0 : Set X) = closure {x : X | 0 < u x} := by
  change FuzzySet.alphaCut u Set.univ 0 = closure {x : X | 0 < u x}
  rw [FuzzySet.alphaCut_zero, u.fuzzySupport_univ_eq]

/-- For `0 < α`, `u.levelSet α` has carrier `{x : X | (α : ℝ) ≤ u x}`. -/
theorem coe_levelSet_of_pos (u : NormalFuzzySet X) {α : unitInterval} (hα : 0 < α) :
    (u.levelSet α : Set X) = {x : X | (α : ℝ) ≤ u x} := by
  rw [coe_levelSet, FuzzySet.alphaCut_of_pos (show (0 : ℝ) < α from hα)]; ext x; simp

/-- Membership characterization for `u.levelSet α` when `0 < α`. -/
@[simp, grind =] theorem mem_levelSet_iff_of_pos (u : NormalFuzzySet X) {α : unitInterval}
    (hα : 0 < α) {x : X} : x ∈ u.levelSet α ↔ (α : ℝ) ≤ u x := by
  change x ∈ (u.levelSet α : Set X) ↔ (α : ℝ) ≤ u x
  rw [u.coe_levelSet_of_pos hα, Set.mem_ofPred_eq]

/-- Antitonicity of `u.levelSet` with respect to `α : unitInterval`. -/
theorem levelSet_antitone (u : NormalFuzzySet X) : Antitone u.levelSet :=
  fun _ _ h ↦ FuzzySet.alphaCut_antitone u Set.univ h

lemma levelSet_subset_levelSet_zero (u : NormalFuzzySet X) (α : unitInterval) :
    (u.levelSet α : Set X) ⊆ u.levelSet 0 := u.levelSet_antitone unitInterval.nonneg'

/-- Two normal fuzzy sets are equal if and only if all of their $\alpha$-level sets agree. -/
theorem ext_levelSet_iff {u v : NormalFuzzySet X} :
    u = v ↔ ∀ α : unitInterval, u.levelSet α = v.levelSet α := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩; ext x
  have hle : ∀ w₁ w₂ : NormalFuzzySet X,
      (∀ α : unitInterval, w₁.levelSet α = w₂.levelSet α) → w₁ x ≤ w₂ x := fun w₁ w₂ hw ↦ by
    by_cases hx : 0 < w₁ x
    · have hmem : x ∈ w₁.levelSet (w₁.toUnitInterval x) :=
        (w₁.mem_levelSet_iff_of_pos (show (0 : unitInterval) < w₁.toUnitInterval x from hx)).mpr
          le_rfl
      rwa [hw (w₁.toUnitInterval x),
        w₂.mem_levelSet_iff_of_pos (show (0 : unitInterval) < w₁.toUnitInterval x from hx)] at hmem
    · exact (le_antisymm (not_lt.mp hx) (w₁.nonneg x)).trans_le (w₂.nonneg x)
  exact le_antisymm (hle u v h) (hle v u fun α ↦ (h α).symm)

end NormalFuzzySet

section CrispAndStepFuzzySets
variable {X : Type*} [MetricSpace X]

/-- Characteristic normal fuzzy set $\chi_K \in \mathcal{F}(X)$ of `K : NonemptyCompacts X`,
taking value `1` on `K` and `0` outside `K`. -/
noncomputable def charFuzzy (K : NonemptyCompacts X) : NormalFuzzySet X where
  toFun := Set.indicator (K : Set X) (fun _ ↦ (1 : ℝ))
  nonneg x := by by_cases hx : x ∈ (K : Set X) <;> simp [hx]
  le_one x := by by_cases hx : x ∈ (K : Set X) <;> simp [hx]
  upperSemicontinuous := K.isCompact.isClosed.upperSemicontinuous_indicator zero_le_one
  isCompact_closure_support := by
    have hsupp : {x : X | 0 < Set.indicator (K : Set X) (fun _ ↦ (1 : ℝ)) x} = (K : Set X) := by
      ext x; by_cases hx : x ∈ (K : Set X) <;> simp [hx]
    rw [hsupp, K.isCompact.isClosed.closure_eq]; exact K.isCompact
  exists_eq_one := by rcases K.nonempty with ⟨x, hx⟩; exact ⟨x, Set.indicator_of_mem hx _⟩

@[simp, grind =] lemma charFuzzy_apply_of_mem {K : NonemptyCompacts X} {x : X} (hx : x ∈ K) :
    charFuzzy K x = 1 := by
  change Set.indicator (K : Set X) (fun _ ↦ (1 : ℝ)) x = 1; exact Set.indicator_of_mem hx _

@[simp, grind =] lemma charFuzzy_apply_of_notMem {K : NonemptyCompacts X} {x : X} (hx : x ∉ K) :
    charFuzzy K x = 0 := by
  change Set.indicator (K : Set X) (fun _ ↦ (1 : ℝ)) x = 0; exact Set.indicator_of_notMem hx _

/-- Every $\alpha$-level set of `charFuzzy K` equals `K`. -/
@[simp, grind =] theorem levelSet_charFuzzy (K : NonemptyCompacts X) (α : unitInterval) :
    (charFuzzy K).levelSet α = K := by
  ext x; rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with h0 | hpos
  · subst h0; change x ∈ ((charFuzzy K).levelSet 0 : Set X) ↔ x ∈ K
    rw [(charFuzzy K).coe_levelSet_zero]
    have hsupp : {z : X | 0 < charFuzzy K z} = (K : Set X) := by
      ext z; by_cases hz : z ∈ K <;> simp [hz]
    rw [hsupp, K.isCompact.isClosed.closure_eq]; rfl
  · change x ∈ (charFuzzy K).levelSet α ↔ x ∈ K
    rw [(charFuzzy K).mem_levelSet_iff_of_pos hpos]
    by_cases hx : x ∈ K <;> simp [hx, α.2.2, not_le.mpr (show (0 : ℝ) < α from hpos)]

/-- `charFuzzy` is injective on `NonemptyCompacts X`. -/
theorem charFuzzy_injective : Function.Injective (charFuzzy (X := X)) := fun _ _ h ↦ by
  simpa using congrArg (fun u : NormalFuzzySet X ↦ u.levelSet 0) h

lemma stepFuzzy_support_eq {N : ℕ} (K : Fin (N + 1) → NonemptyCompacts X)
    (α : Fin (N + 1) → unitInterval) :
    {x : X | 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun l ↦ (α l : ℝ) * charFuzzy (K l) x)} =
      ⋃ l ∈ {l : Fin (N + 1) | 0 < α l}, (K l : Set X) := by
  ext x; simp only [Set.mem_ofPred_eq, Finset.lt_sup'_iff, Finset.mem_univ, true_and,
    Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun ⟨l, hl, hx⟩ ↦ ?_⟩
  · by_cases hx : x ∈ K l
    · rw [charFuzzy_apply_of_mem hx, mul_one] at hl; exact ⟨l, hl, hx⟩
    · rw [charFuzzy_apply_of_notMem hx, mul_zero] at hl; exact (lt_irrefl 0 hl).elim
  · exact ⟨l, by rw [charFuzzy_apply_of_mem hx, mul_one]; exact hl⟩

/-- Piecewise-constant normal fuzzy set $\max_{0 \le l \le N} \alpha_l \chi_{K_l}$ associated to
`K : Fin (N + 1) → NonemptyCompacts X` and `α : Fin (N + 1) → unitInterval` with
`α (Fin.last N) = 1`. -/
noncomputable def stepFuzzy {N : ℕ} (K : Fin (N + 1) → NonemptyCompacts X)
    (α : Fin (N + 1) → unitInterval) (hα : α (Fin.last N) = 1) : NormalFuzzySet X where
  toFun x := Finset.univ.sup' Finset.univ_nonempty (fun l ↦ (α l : ℝ) * charFuzzy (K l) x)
  nonneg x := (mul_nonneg (α 0).2.1 ((charFuzzy (K 0)).nonneg x)).trans
    (Finset.le_sup' (fun l : Fin (N + 1) ↦ (α l : ℝ) * charFuzzy (K l) x) (Finset.mem_univ 0))
  le_one x := Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
    (mul_le_mul_of_nonneg_left ((charFuzzy (K l)).le_one x) (α l).2.1).trans
      (by simpa using (α l).2.2)
  upperSemicontinuous := by
    rw [upperSemicontinuous_iff_isClosed_preimage]; intro c
    have heq : (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun l ↦ (α l : ℝ) * charFuzzy (K l) x)) ⁻¹' Set.Ici c =
          ⋃ l : Fin (N + 1), Set.indicator (K l : Set X) (fun _ ↦ (α l : ℝ)) ⁻¹' Set.Ici c := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ici, Finset.le_sup'_iff, Finset.mem_univ,
        true_and, Set.mem_iUnion]
      refine exists_congr fun l ↦ ?_
      by_cases hx : x ∈ K l <;> simp [hx]
    rw [heq]
    exact isClosed_iUnion_of_finite fun l ↦
      ((K l).isCompact.isClosed.upperSemicontinuous_indicator (α l).2.1).isClosed_preimage c
  isCompact_closure_support := by
    have hcomp : IsCompact (⋃ l ∈ {l : Fin (N + 1) | 0 < α l}, (K l : Set X)) :=
      (Set.toFinite _).isCompact_biUnion fun l _ ↦ (K l).isCompact
    rw [stepFuzzy_support_eq K α, hcomp.isClosed.closure_eq]; exact hcomp
  exists_eq_one := by
    rcases (K (Fin.last N)).nonempty with ⟨x₀, hx₀⟩
    refine ⟨x₀, le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
      (mul_le_mul_of_nonneg_left ((charFuzzy (K l)).le_one x₀) (α l).2.1).trans
        (by simpa using (α l).2.2)) ?_⟩
    have h1 : (1 : ℝ) = (α (Fin.last N) : ℝ) * charFuzzy (K (Fin.last N)) x₀ := by
      rw [hα, charFuzzy_apply_of_mem hx₀, mul_one]; rfl
    exact h1 ▸ Finset.le_sup' (fun l : Fin (N + 1) ↦ (α l : ℝ) * charFuzzy (K l) x₀)
      (Finset.mem_univ (Fin.last N))

@[simp, grind =] lemma stepFuzzy_apply {N : ℕ} (K : Fin (N + 1) → NonemptyCompacts X)
    (α : Fin (N + 1) → unitInterval) (hα : α (Fin.last N) = 1) (x : X) :
    stepFuzzy K α hα x =
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ (α l : ℝ) * charFuzzy (K l) x) := rfl

/-- Positive $\beta$-level set of `stepFuzzy K α hα`: the union of `K l` over `{l | β ≤ α l}`. -/
theorem coe_levelSet_stepFuzzy_of_pos {N : ℕ} (K : Fin (N + 1) → NonemptyCompacts X)
    (α : Fin (N + 1) → unitInterval) (hα : α (Fin.last N) = 1) {β : unitInterval} (hβ : 0 < β) :
    ((stepFuzzy K α hα).levelSet β : Set X) =
      ⋃ l ∈ {l : Fin (N + 1) | β ≤ α l}, (K l : Set X) := by
  ext x; change x ∈ (stepFuzzy K α hα).levelSet β ↔ _
  rw [(stepFuzzy K α hα).mem_levelSet_iff_of_pos hβ, stepFuzzy_apply, Finset.le_sup'_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun l ↦ ?_
  by_cases hx : x ∈ K l <;> simp [hx, not_le.mpr (show (0 : ℝ) < β from hβ)]

/-- Zero-level set of `stepFuzzy K α hα`: the union of `K l` over `{l | 0 < α l}`. -/
theorem coe_levelSet_stepFuzzy_zero {N : ℕ} (K : Fin (N + 1) → NonemptyCompacts X)
    (α : Fin (N + 1) → unitInterval) (hα : α (Fin.last N) = 1) :
    ((stepFuzzy K α hα).levelSet 0 : Set X) =
      ⋃ l ∈ {l : Fin (N + 1) | 0 < α l}, (K l : Set X) := by
  have hcomp : IsCompact (⋃ l ∈ {l : Fin (N + 1) | 0 < α l}, (K l : Set X)) :=
    (Set.toFinite _).isCompact_biUnion fun l _ ↦ (K l).isCompact
  rw [(stepFuzzy K α hα).coe_levelSet_zero]; simp_rw [stepFuzzy_apply]
  rw [stepFuzzy_support_eq K α, hcomp.isClosed.closure_eq]

/-- Left-continuity of level sets in Hausdorff distance for normal fuzzy sets at $\beta > 0$. -/
theorem exists_lt_dist_levelSet_lt (u : NormalFuzzySet X) {β : unitInterval} (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : unitInterval, γ < β ∧
      ∀ η : unitInterval, γ < η → η ≤ β → dist (u.levelSet η) (u.levelSet β) < ε := by
  let U : Set X := ⋃ y ∈ (u.levelSet β : Set X), Metric.ball y (ε / 2)
  have hU_open : IsOpen U := isOpen_biUnion fun y _ ↦ Metric.isOpen_ball
  have hβ0 : (0 : ℝ) < β := hβ
  let ι := Set.Ioo (0 : unitInterval) β
  have hι_ne : Nonempty ι :=
    ⟨⟨⟨(β : ℝ) / 2, by positivity, by linarith [β.2.2]⟩, ⟨half_pos hβ0, half_lt_self hβ0⟩⟩⟩
  let F : ι → Set X := fun γ ↦ (u.levelSet γ.1 : Set X) ∩ Uᶜ
  have hF_dir : Directed (· ⊇ ·) F := fun γ₁ γ₂ ↦
    ⟨⟨max γ₁.1 γ₂.1, lt_max_of_lt_left γ₁.2.1, max_lt γ₁.2.2 γ₂.2.2⟩,
      fun _ hx ↦ ⟨u.levelSet_antitone (le_max_left _ _) hx.1, hx.2⟩,
      fun _ hx ↦ ⟨u.levelSet_antitone (le_max_right _ _) hx.1, hx.2⟩⟩
  have hF_inter : (⋂ γ : ι, F γ) = ∅ := by
    ext x; simp only [Set.mem_iInter, F, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hxβ : x ∈ u.levelSet β
    · obtain ⟨γ₀⟩ := hι_ne
      exact ⟨γ₀, fun h ↦ h.2 (Set.mem_biUnion hxβ (Metric.mem_ball_self (half_pos hε)))⟩
    · rw [u.mem_levelSet_iff_of_pos hβ, not_le] at hxβ
      have hmid0 : 0 < (max 0 (u x) + (β : ℝ)) / 2 := by linarith [le_max_left 0 (u x)]
      have hmidβ : (max 0 (u x) + (β : ℝ)) / 2 < (β : ℝ) := by linarith [max_lt hβ0 hxβ]
      let γ : unitInterval := ⟨(max 0 (u x) + (β : ℝ)) / 2, hmid0.le, hmidβ.le.trans β.2.2⟩
      refine ⟨⟨γ, hmid0, hmidβ⟩, fun h ↦ ?_⟩
      have hle : (γ : ℝ) ≤ u x := (u.mem_levelSet_iff_of_pos (show 0 < γ from hmid0)).mp h.1
      change (max 0 (u x) + (β : ℝ)) / 2 ≤ u x at hle; linarith [le_max_right 0 (u x)]
  have hex_empty : ∃ γ : ι, F γ = ∅ := by
    by_contra! hne
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hF_dir
      hne (fun γ ↦ (u.levelSet γ.1).isCompact.inter_right hU_open.isClosed_compl)
      (fun γ ↦ (u.levelSet γ.1).isCompact.isClosed.inter hU_open.isClosed_compl)
    rw [hF_inter] at hx; exact hx
  rcases hex_empty with ⟨⟨γ, hγ0, hγβ⟩, hFγ⟩
  have hγ_sub : (u.levelSet γ : Set X) ⊆ closedThickening (u.levelSet β) (ε / 2) := fun x hx ↦ by
    have hxU : x ∈ U := by
      by_contra hxnot; have hmem : x ∈ F ⟨γ, hγ0, hγβ⟩ := ⟨hx, hxnot⟩; rw [hFγ] at hmem; exact hmem
    rcases Set.mem_iUnion₂.mp hxU with ⟨y, hy, hxy⟩; exact ⟨y, hy, (Metric.mem_ball.mp hxy).le⟩
  have hdγ : dist (u.levelSet γ) (u.levelSet β) ≤ ε / 2 :=
    (dist_nonemptyCompacts_le_iff (u.levelSet γ) (u.levelSet β) (half_pos hε).le).mpr
      ⟨hγ_sub, (show (u.levelSet β : Set X) ⊆ u.levelSet γ from u.levelSet_antitone hγβ.le).trans
        (self_subset_closedThickening (u.levelSet γ : Set X) (half_pos hε).le)⟩
  exact ⟨γ, hγβ, fun η hγη hηβ ↦ (dist_nonemptyCompacts_le_of_subset_of_subset
    (u.levelSet_antitone hηβ) (u.levelSet_antitone hγη.le)).1.trans_lt
      (hdγ.trans_lt (half_lt_self hε))⟩

/-- Right-continuity at $0$ and right-neighborhood Hausdorff closeness of level sets. -/
theorem exists_gt_dist_levelSet_lt (u : NormalFuzzySet X) {β : unitInterval} (hβ : β < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : unitInterval, β < δ ∧ (β = 0 → dist (u.levelSet 0) (u.levelSet δ) < ε) ∧
      ∀ η : unitInterval, β < η → η ≤ δ → dist (u.levelSet η) (u.levelSet δ) < ε := by
  let S : Set X := ⋃ γ ∈ Set.Ioi β, (u.levelSet γ : Set X)
  have hS_ne : S.Nonempty := by
    rcases (u.levelSet 1).nonempty with ⟨x₁, hx₁⟩; exact ⟨x₁, Set.mem_biUnion hβ hx₁⟩
  have hcl_comp : IsCompact (closure S) :=
    (u.levelSet 0).isCompact.of_isClosed_subset isClosed_closure
      ((u.levelSet 0).isCompact.isClosed.closure_subset_iff.mpr
        (Set.iUnion₂_subset fun γ _ ↦ u.levelSet_subset_levelSet_zero γ))
  let K : NonemptyCompacts X := ⟨⟨closure S, hcl_comp⟩, hS_ne.closure⟩
  obtain ⟨T, hcov⟩ := hcl_comp.elim_finite_subcover
    (fun x : K ↦ Metric.ball (x : X) (ε / 4)) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by positivity)⟩)
  have hT_ne : T.Nonempty := by
    rcases hS_ne.closure with ⟨z₀, hz₀⟩
    rcases Set.mem_iUnion₂.mp (hcov hz₀) with ⟨x, hxT, -⟩; exact ⟨x, hxT⟩
  have hex : ∀ x : K, ∃ γ : unitInterval, β < γ ∧ ∃ y ∈ u.levelSet γ, dist (x : X) y < ε / 4 :=
    fun x ↦ by
      rcases Metric.mem_closure_iff.mp x.2 (ε / 4) (by positivity) with ⟨y, hyS, hxy⟩
      rcases Set.mem_iUnion₂.mp hyS with ⟨γ, hγ, hyγ⟩; exact ⟨γ, hγ, y, hyγ, hxy⟩
  choose γFn hγFn yFn hyFn hdistFn using hex
  let δ : unitInterval := T.inf' hT_ne γFn
  have hβδ : β < δ := (Finset.lt_inf'_iff hT_ne).mpr fun x _ ↦ hγFn x
  have hK_sub : (K : Set X) ⊆ closedThickening (u.levelSet δ) (ε / 2) := fun z hz ↦ by
    rcases Set.mem_iUnion₂.mp (hcov hz) with ⟨x, hxT, hzx⟩
    refine ⟨yFn x, u.levelSet_antitone (Finset.inf'_le γFn hxT) (hyFn x), ?_⟩
    linarith [dist_triangle z (x : X) (yFn x), Metric.mem_ball.mp hzx, hdistFn x]
  have hdK : dist K (u.levelSet δ) ≤ ε / 2 :=
    (dist_nonemptyCompacts_le_iff K (u.levelSet δ) (by positivity)).mpr ⟨hK_sub,
      ((Set.subset_biUnion_of_mem (u := fun γ ↦ (u.levelSet γ : Set X)) hβδ).trans
        subset_closure).trans (self_subset_closedThickening (K : Set X) (by positivity))⟩
  refine ⟨δ, hβδ, fun h0 ↦ ?_, fun η hβη hηδ ↦ ?_⟩
  · subst h0
    have hS_eq : S = {z : X | 0 < u z} := by
      ext z; simp only [S, Set.mem_iUnion, Set.mem_Ioi, Set.mem_ofPred_eq]
      exact ⟨fun ⟨γ, hγ, hzγ⟩ ↦ (show (0 : ℝ) < γ from hγ).trans_le
          ((u.mem_levelSet_iff_of_pos hγ).mp hzγ),
        fun hz ↦ ⟨u.toUnitInterval z, hz,
          (u.mem_levelSet_iff_of_pos (show 0 < u.toUnitInterval z from hz)).mpr le_rfl⟩⟩
    have hK0 : K = u.levelSet 0 := NonemptyCompacts.ext (by
      change closure S = (u.levelSet 0 : Set X); rw [u.coe_levelSet_zero, hS_eq])
    exact (hK0 ▸ hdK).trans_lt (half_lt_self hε)
  · exact (dist_nonemptyCompacts_le_of_subset_of_subset (u.levelSet_antitone hηδ)
      ((Set.subset_biUnion_of_mem (u := fun γ ↦ (u.levelSet γ : Set X)) hβη).trans
        subset_closure)).1.trans_lt (hdK.trans_lt (half_lt_self hε))

private def HasLevelPartitionUpTo (u : NormalFuzzySet X) (ε : ℝ) (x : unitInterval) : Prop :=
  ∃ (N : ℕ) (hN : 1 ≤ N) (α : Fin (N + 1) → unitInterval),
    StrictMono α ∧ α 0 = 0 ∧ α (Fin.last N) = x ∧
    dist (u.levelSet 0) (u.levelSet (α ⟨1, by omega⟩)) < ε ∧
    ∀ l : Fin N, ∀ β : unitInterval,
      α l.castSucc < β → β ≤ α l.succ → dist (u.levelSet β) (u.levelSet (α l.succ)) < ε

private lemma hasLevelPartitionUpTo_snoc {u : NormalFuzzySet X} {ε : ℝ} {x y : unitInterval}
    (hx : HasLevelPartitionUpTo u ε x) (hxy : x < y)
    (hstep : ∀ β : unitInterval, x < β → β ≤ y → dist (u.levelSet β) (u.levelSet y) < ε) :
    HasLevelPartitionUpTo u ε y := by
  rcases hx with ⟨N, hN, α, hmono, hα0, hαlast, hd0, hαstep⟩
  refine ⟨N + 1, by omega, Fin.snoc α y, ?_, ?_, by simp [Fin.snoc], ?_, ?_⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact (hij.not_ge (Fin.le_last j)).elim
    | cast i₀ =>
      rw [Fin.snoc_castSucc]
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact (hmono.monotone (Fin.le_last i₀)).trans_lt (hαlast ▸ hxy)
      | cast j₀ => rw [Fin.snoc_castSucc]; exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
  · rw [show (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc from rfl, Fin.snoc_castSucc, hα0]
  · rw [show (⟨1, by omega⟩ : Fin (N + 2)) = (⟨1, by omega⟩ : Fin (N + 1)).castSucc from rfl,
      Fin.snoc_castSucc]; exact hd0
  · intro l β hlβ hβl
    induction l using Fin.lastCases with
    | last =>
      rw [show (Fin.last N).castSucc = Fin.castSucc (Fin.last N) from rfl, Fin.snoc_castSucc,
        hαlast] at hlβ
      rw [Fin.succ_last N, Fin.snoc_last] at hβl ⊢; exact hstep β hlβ hβl
    | cast l₀ =>
      rw [Fin.snoc_castSucc] at hlβ; rw [Fin.succ_castSucc l₀, Fin.snoc_castSucc] at hβl ⊢
      exact hαstep l₀ β hlβ hβl

/-- Finite $\varepsilon$-partition lemma for $\alpha$-levels of a normal fuzzy set: for any
`u : NormalFuzzySet X` and `ε > 0`, there exist `N ≥ 1` and strictly increasing levels
`0 = α 0 < α 1 < ... < α N = 1` in `unitInterval` such that `dist (u.levelSet 0) (u.levelSet (α 1))
< ε` and `dist (u.levelSet β) (u.levelSet (α (l + 1))) < ε` whenever `α l < β ≤ α (l + 1)`. -/
theorem exists_strictMono_levelSet_partition (u : NormalFuzzySet X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hN : 1 ≤ N) (α : Fin (N + 1) → unitInterval),
      StrictMono α ∧ α 0 = 0 ∧ α (Fin.last N) = 1 ∧
      dist (u.levelSet 0) (u.levelSet (α ⟨1, by omega⟩)) < ε ∧
      ∀ l : Fin N, ∀ β : unitInterval,
        α l.castSucc < β → β ≤ α l.succ → dist (u.levelSet β) (u.levelSet (α l.succ)) < ε := by
  obtain ⟨δ₀, hδ₀_pos, hd0_fn, hstep0⟩ :=
    exists_gt_dist_levelSet_lt u (show (0 : unitInterval) < 1 from zero_lt_one) hε
  have hbase : HasLevelPartitionUpTo u ε δ₀ :=
    ⟨1, le_rfl, ![0, δ₀], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      rfl, rfl, hd0_fn rfl, fun l β hlβ hβl ↦ by fin_cases l; exact hstep0 β hlβ hβl⟩
  let R : Set unitInterval := {x : unitInterval | δ₀ ≤ x ∧ HasLevelPartitionUpTo u ε x}
  have hR_ne : R.Nonempty := ⟨δ₀, le_rfl, hbase⟩
  have hR_bdd : BddAbove (Subtype.val '' R) := ⟨1, by rintro _ ⟨x, -, rfl⟩; exact x.2.2⟩
  let sVal : ℝ := sSup (Subtype.val '' R)
  have hs_ge : (δ₀ : ℝ) ≤ sVal := le_csSup hR_bdd ⟨δ₀, ⟨le_rfl, hbase⟩, rfl⟩
  let s : unitInterval :=
    ⟨sVal, δ₀.2.1.trans hs_ge, csSup_le (hR_ne.image _) (by rintro _ ⟨x, -, rfl⟩; exact x.2.2)⟩
  have hs_mem : s ∈ R := by
    refine ⟨hs_ge, ?_⟩
    rcases eq_or_lt_of_le (show δ₀ ≤ s from hs_ge) with h_eq | h_lt
    · exact h_eq ▸ hbase
    · obtain ⟨γ, hγs, hγstep⟩ := exists_lt_dist_levelSet_lt u (hδ₀_pos.trans h_lt) hε
      obtain ⟨_, ⟨x, hxR, rfl⟩, hγx⟩ :=
        (lt_csSup_iff hR_bdd (hR_ne.image _)).mp (show (γ : ℝ) < sVal from hγs)
      rcases eq_or_lt_of_le (show x ≤ s from le_csSup hR_bdd ⟨x, hxR, rfl⟩) with rfl | hlt_xs
      · exact hxR.2
      · exact hasLevelPartitionUpTo_snoc hxR.2 hlt_xs fun β hxβ hβs ↦
          hγstep β ((show γ < x from hγx).trans hxβ) hβs
  have hs_eq_one : s = 1 := by
    by_contra hs_ne
    obtain ⟨δ', hsδ', -, hstep'⟩ :=
      exists_gt_dist_levelSet_lt u (lt_of_le_of_ne unitInterval.le_one' hs_ne) hε
    exact hsδ'.not_ge (le_csSup hR_bdd
      ⟨δ', ⟨hs_mem.1.trans hsδ'.le, hasLevelPartitionUpTo_snoc hs_mem.2 hsδ' hstep'⟩, rfl⟩)
  simpa [HasLevelPartitionUpTo, hs_eq_one] using hs_mem.2

end CrispAndStepFuzzySets
end NormalFuzzySets

end Papers.arxiv_2510_20240
