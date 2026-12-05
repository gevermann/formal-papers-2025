module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.Defs

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straightening Planar Drawings and Perturbing Crossings Off Vertex Levels

Formalizes Lemma 2 (`lem:straight`) of Section 3 and the level-perturbation lemma needed for
Section 2.3 of Erin Chambers, Brittany Terese Fasy, Erfan Hosseini Sereshgi, and Maarten Löffler,
*Drawing Reeb Graphs* (`arXiv:2504.21329`, `main.tex`).

## Main results

* `Papers.arxiv_2504_21329.exists_straightLine_planar_of_refined`: every zero-crossing drawing
  of a refined Reeb graph admits a zero-crossing straight-line drawing with the same `x`-order and
  same `y`-coordinates (Lemma `lem:straight`, `main.tex:433-441`).
* `Papers.arxiv_2504_21329.exists_straightLine_planar_of_refined_xyMonotone`: exact verbatim
  specialization for `xy`-monotone planar drawings of refined Reeb graphs.
* `Papers.arxiv_2504_21329.exists_drawing_no_level_crossings`: any finite-crossing Reeb drawing
  can be perturbed without changing its crossing count so that no crossing occurs at any vertex
  height.
-/

public section

namespace Papers.arxiv_2504_21329

open Set

/-! ### Lemma `lem:straight`: Straightening Planar Drawings of Refined Reeb Graphs -/

/-- **Lemma (`lem:straight`, `main.tex:433-441`, generalized):** Given any zero-crossing drawing
`D` of a refined Reeb graph `R`, there exists a zero-crossing straight-line drawing `D'` of `R`
whose vertices lie at the exact same `y`-coordinates (`R.height`) and preserve the `x`-coordinate
order (in fact `D'.xPos = D.xPos`). -/
theorem exists_straightLine_planar_of_refined {V : Type*} (R : ReebGraph V)
    (hRef : R.IsRefined) (D : ReebDrawing R) (hplanar : D.crossingCount = 0) :
    ∃ D' : ReebDrawing R,
      D'.IsStraightLine ∧
      D'.crossingCount = 0 ∧
      (∀ u v : V, D'.xPos u < D'.xPos v ↔ D.xPos u < D.xPos v) ∧
      (∀ u v : V, D'.xPos u = D'.xPos v ↔ D.xPos u = D.xPos v) := by
  have havoid : ∀ ⦃u v : V⦄ (_ : R.graph.Adj u v) (w : V),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (D.xPos u) (R.height u) (D.xPos v) (R.height v) (R.height w) ≠ D.xPos w :=
    fun _ _ hadj w hlo hhi ↦ absurd ⟨hlo, hhi⟩ (hRef.no_height_between hadj w)
  let D' := ReebDrawing.ofStraightLine R D.xPos D.pos_injective havoid
  refine ⟨D', ReebDrawing.ofStraightLine_isStraightLine R D.xPos D.pos_injective havoid, ?_,
    fun u v ↦ by simp [D'], fun u v ↦ by simp [D']⟩
  rw [ReebDrawing.crossingCount_eq_zero_iff] at hplanar ⊢
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne y hlo₁ hhi₁ hlo₂ hhi₂
  -- Because `R` is refined, overlapping edges share the exact same lower and upper levels.
  have hlo_eq : R.lo u₁ v₁ = R.lo u₂ v₂ := by
    rcases lt_trichotomy (R.lo u₁ v₁) (R.lo u₂ v₂) with hlt | heq | hgt
    · exfalso
      rcases le_total (R.height u₂) (R.height v₂) with hle | hle
      · have h2 : R.lo u₂ v₂ = R.height u₂ := ReebGraph.lo_eq_left hle
        rw [h2] at hlt hlo₂
        exact hRef.no_height_between h₁ u₂ ⟨hlt, lt_trans hlo₂ hhi₁⟩
      · have h2 : R.lo u₂ v₂ = R.height v₂ := ReebGraph.lo_eq_right hle
        rw [h2] at hlt hlo₂
        exact hRef.no_height_between h₁ v₂ ⟨hlt, lt_trans hlo₂ hhi₁⟩
    · exact heq
    · exfalso
      rcases le_total (R.height u₁) (R.height v₁) with hle | hle
      · have h1' : R.lo u₁ v₁ = R.height u₁ := ReebGraph.lo_eq_left hle
        rw [h1'] at hgt hlo₁
        exact hRef.no_height_between h₂ u₁ ⟨hgt, lt_trans hlo₁ hhi₂⟩
      · have h1' : R.lo u₁ v₁ = R.height v₁ := ReebGraph.lo_eq_right hle
        rw [h1'] at hgt hlo₁
        exact hRef.no_height_between h₂ v₁ ⟨hgt, lt_trans hlo₁ hhi₂⟩
  have hhi_eq : R.hi u₁ v₁ = R.hi u₂ v₂ := by
    rcases lt_trichotomy (R.hi u₁ v₁) (R.hi u₂ v₂) with hlt | heq | hgt
    · exfalso
      rcases le_total (R.height u₁) (R.height v₁) with hle | hle
      · have h1' : R.hi u₁ v₁ = R.height v₁ := ReebGraph.hi_eq_right hle
        rw [h1'] at hlt hhi₁
        exact hRef.no_height_between h₂ v₁ ⟨lt_trans hlo₂ hhi₁, hlt⟩
      · have h1' : R.hi u₁ v₁ = R.height u₁ := ReebGraph.hi_eq_left hle
        rw [h1'] at hlt hhi₁
        exact hRef.no_height_between h₂ u₁ ⟨lt_trans hlo₂ hhi₁, hlt⟩
    · exact heq
    · exfalso
      rcases le_total (R.height u₂) (R.height v₂) with hle | hle
      · have h2 : R.hi u₂ v₂ = R.height v₂ := ReebGraph.hi_eq_right hle
        rw [h2] at hgt hhi₂
        exact hRef.no_height_between h₁ v₂ ⟨lt_trans hlo₁ hhi₂, hgt⟩
      · have h2 : R.hi u₂ v₂ = R.height u₂ := ReebGraph.hi_eq_left hle
        rw [h2] at hgt hhi₂
        exact hRef.no_height_between h₁ u₂ ⟨lt_trans hlo₁ hhi₂, hgt⟩
  have horient : ∀ ⦃a b : V⦄ (hab : R.graph.Adj a b),
      ∃ p q : V, ∃ _ : R.graph.Adj p q,
        s(p, q) = s(a, b) ∧ R.height p = R.lo a b ∧ R.height q = R.hi a b := by
    intro a b hab
    rcases lt_or_gt_of_ne (R.height_ne_of_adj hab) with hlt | hgt
    · exact ⟨a, b, hab, rfl, (ReebGraph.lo_eq_left hlt.le).symm,
        (ReebGraph.hi_eq_right hlt.le).symm⟩
    · exact ⟨b, a, hab.symm, Sym2.eq_swap, (ReebGraph.lo_eq_right hgt.le).symm,
        (ReebGraph.hi_eq_left hgt.le).symm⟩
  obtain ⟨a₁, b₁, ha₁b₁, heq₁, hha₁, hhb₁⟩ := horient h₁
  obtain ⟨a₂, b₂, ha₂b₂, heq₂, hha₂, hhb₂⟩ := horient h₂
  have hne' : s(a₁, b₁) ≠ s(a₂, b₂) := by rwa [heq₁, heq₂]
  have hha : R.height a₁ = R.height a₂ := by rw [hha₁, hha₂, hlo_eq]
  have hhb : R.height b₁ = R.height b₂ := by rw [hhb₁, hhb₂, hhi_eq]
  have hlo_a : R.lo a₁ b₁ = R.height a₁ := by
    rw [ReebDrawing.lo_eq_of_sym2_eq R heq₁, hha₁]
  have hhi_b : R.hi a₁ b₁ = R.height b₁ := by
    rw [ReebDrawing.hi_eq_of_sym2_eq R heq₁, hhb₁]
  have hlo_a2 : R.lo a₂ b₂ = R.height a₁ := by
    rw [ReebDrawing.lo_eq_of_sym2_eq R heq₂, ← hlo_eq, hha₁]
  have hhi_b2 : R.hi a₂ b₂ = R.height b₁ := by
    rw [ReebDrawing.hi_eq_of_sym2_eq R heq₂, ← hhi_eq, hhb₁]
  have hy_lo : R.height a₁ < y := by rwa [hha₁]
  have hy_hi : y < R.height b₁ := by rwa [hhb₁]
  have hEdge₁ : D'.xEdge h₁ y =
      linearInterp (D.xPos a₁) (R.height a₁) (D.xPos b₁) (R.height b₁) y := by
    rw [D'.xEdge_eq_of_sym2_eq h₁ ha₁b₁ heq₁.symm ⟨hlo₁.le, hhi₁.le⟩]
    exact ReebDrawing.ofStraightLine_xEdge R D.xPos D.pos_injective havoid ha₁b₁ y
  have hEdge₂ : D'.xEdge h₂ y =
      linearInterp (D.xPos a₂) (R.height a₁) (D.xPos b₂) (R.height b₁) y := by
    rw [D'.xEdge_eq_of_sym2_eq h₂ ha₂b₂ heq₂.symm ⟨hlo₂.le, hhi₂.le⟩,
      ReebDrawing.ofStraightLine_xEdge, hha, hhb]
  rw [hEdge₁, hEdge₂]
  have hDne : D.xEdge ha₁b₁ y ≠ D.xEdge ha₂b₂ y :=
    hplanar ha₁b₁ ha₂b₂ hne' y (by rwa [hlo_a]) (by rwa [hhi_b])
      (by rwa [hlo_a2]) (by rwa [hhi_b2])
  have hord : ∀ {p₁ q₁ p₂ q₂ : V} (hp₁ : R.graph.Adj p₁ q₁) (hp₂ : R.graph.Adj p₂ q₂),
      s(p₁, q₁) ≠ s(p₂, q₂) →
      R.height p₁ = R.height a₁ → R.height q₁ = R.height b₁ →
      R.height p₂ = R.height a₁ → R.height q₂ = R.height b₁ →
      D.xEdge hp₁ y < D.xEdge hp₂ y →
      linearInterp (D.xPos p₁) (R.height a₁) (D.xPos q₁) (R.height b₁) y <
        linearInterp (D.xPos p₂) (R.height a₁) (D.xPos q₂) (R.height b₁) y := by
    intro p₁ q₁ p₂ q₂ hp₁ hp₂ hnep h1p h1q h2p h2q hltD
    have hlo1' : R.lo p₁ q₁ = R.height a₁ := by
      rw [ReebGraph.lo_eq_min, h1p, h1q, min_eq_left (lt_trans hy_lo hy_hi).le]
    have hhi1' : R.hi p₁ q₁ = R.height b₁ := by
      rw [ReebGraph.hi_eq_max, h1p, h1q, max_eq_right (lt_trans hy_lo hy_hi).le]
    have hlo2' : R.lo p₂ q₂ = R.height a₁ := by
      rw [ReebGraph.lo_eq_min, h2p, h2q, min_eq_left (lt_trans hy_lo hy_hi).le]
    have hhi2' : R.hi p₂ q₂ = R.height b₁ := by
      rw [ReebGraph.hi_eq_max, h2p, h2q, max_eq_right (lt_trans hy_lo hy_hi).le]
    have hle_p : D.xPos p₁ ≤ D.xPos p₂ := by
      by_contra hgt
      push Not at hgt
      have hgt' : D.xEdge hp₂ (R.height a₁) < D.xEdge hp₁ (R.height a₁) := by
        rwa [← h1p, D.xEdge_left hp₁, h1p, ← h2p, D.xEdge_left hp₂]
      obtain ⟨z, _, hcross⟩ := D.exists_cross_of_xEdge_gt_lt hp₁ hp₂ hnep hy_lo
        (by intro t ht; rw [hlo1', hhi1']; exact ⟨ht.1, le_trans ht.2 hy_hi.le⟩)
        (by intro t ht; rw [hlo2', hhi2']; exact ⟨ht.1, le_trans ht.2 hy_hi.le⟩)
        hgt' hltD
      rw [D.edgeCrossesAt_mk_iff hp₁ hp₂ z] at hcross
      exact hplanar hp₁ hp₂ hnep z hcross.2.1 hcross.2.2.1 hcross.2.2.2.1 hcross.2.2.2.2.1
        hcross.2.2.2.2.2
    have hle_q : D.xPos q₁ ≤ D.xPos q₂ := by
      by_contra hgt
      push Not at hgt
      have hgt' : D.xEdge hp₂ (R.height b₁) < D.xEdge hp₁ (R.height b₁) := by
        rwa [← h1q, D.xEdge_right hp₁, h1q, ← h2q, D.xEdge_right hp₂]
      obtain ⟨z, _, hcross⟩ := D.exists_cross_of_xEdge_lt_gt hp₁ hp₂ hnep hy_hi
        (by intro t ht; rw [hlo1', hhi1']; exact ⟨le_trans hy_lo.le ht.1, ht.2⟩)
        (by intro t ht; rw [hlo2', hhi2']; exact ⟨le_trans hy_lo.le ht.1, ht.2⟩)
        hltD hgt'
      rw [D.edgeCrossesAt_mk_iff hp₁ hp₂ z] at hcross
      exact hplanar hp₁ hp₂ hnep z hcross.2.1 hcross.2.2.1 hcross.2.2.2.1 hcross.2.2.2.2.1
        hcross.2.2.2.2.2
    have hstrict : D.xPos p₁ < D.xPos p₂ ∨ D.xPos q₁ < D.xPos q₂ := by
      by_cases hp_eq : p₁ = p₂
      · right
        have hq_ne : q₁ ≠ q₂ := fun hq_eq ↦ hnep (by rw [hp_eq, hq_eq])
        exact lt_of_le_of_ne hle_q (D.xPos_ne_of_height_eq hq_ne (by rw [h1q, h2q]))
      · left
        exact lt_of_le_of_ne hle_p (D.xPos_ne_of_height_eq hp_eq (by rw [h1p, h2p]))
    exact linearInterp_lt_of_endpoints_le_lt hy_lo hy_hi hle_p hle_q hstrict
  rcases lt_or_gt_of_ne hDne with hlt | hgt
  · exact (hord ha₁b₁ ha₂b₂ hne' rfl rfl hha.symm hhb.symm hlt).ne
  · exact (hord ha₂b₂ ha₁b₁ hne'.symm hha.symm hhb.symm rfl rfl hgt).ne'

/-- Exact verbatim specialization of Lemma `lem:straight` (`main.tex:433-441`) for a planar
`xy`-monotone drawing of a refined Reeb graph. -/
theorem exists_straightLine_planar_of_refined_xyMonotone {V : Type*} (R : ReebGraph V)
    (hRef : R.IsRefined) (D : ReebDrawing R) (_hxy : D.IsXYMonotone)
    (hplanar : D.crossingCount = 0) :
    ∃ D' : ReebDrawing R,
      D'.IsStraightLine ∧
      D'.crossingCount = 0 ∧
      (∀ u v : V, D'.xPos u < D'.xPos v ↔ D.xPos u < D.xPos v) := by
  obtain ⟨D', hs, hp, hlt, _⟩ := exists_straightLine_planar_of_refined R hRef D hplanar
  exact ⟨D', hs, hp, hlt⟩

/-! ### Perturbing Crossings Off Vertex Levels -/

private noncomputable def shiftInv (y₀ ε y : ℝ) : ℝ :=
  if y ≤ y₀ - ε then y
  else if y ≤ y₀ then y₀ - ε + (y - (y₀ - ε)) / 2
  else if y ≤ y₀ + ε then y₀ - ε / 2 + 3 * (y - y₀) / 2
  else y

private noncomputable def shiftFwd (y₀ ε y : ℝ) : ℝ :=
  if y ≤ y₀ - ε then y
  else if y ≤ y₀ - ε / 2 then y₀ - ε + 2 * (y - (y₀ - ε))
  else if y ≤ y₀ + ε then y₀ + 2 * (y - (y₀ - ε / 2)) / 3
  else y

private theorem shiftInv_left_inv {y₀ ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    shiftFwd y₀ ε (shiftInv y₀ ε y) = y := by
  unfold shiftInv shiftFwd
  split_ifs <;> linarith

private theorem shiftInv_right_inv {y₀ ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    shiftInv y₀ ε (shiftFwd y₀ ε y) = y := by
  unfold shiftInv shiftFwd
  split_ifs <;> linarith

private theorem shiftInv_eq_self_of_not_mem {y₀ ε y : ℝ}
    (hy : ¬ (y₀ - ε < y ∧ y < y₀ + ε)) : shiftInv y₀ ε y = y := by
  unfold shiftInv
  rcases not_and_or.mp hy with h1 | h2
  · split_ifs <;> linarith
  · split_ifs <;> linarith

private theorem shiftFwd_eq_self_of_not_mem {y₀ ε y : ℝ}
    (hy : ¬ (y₀ - ε < y ∧ y < y₀ + ε)) : shiftFwd y₀ ε y = y := by
  unfold shiftFwd
  rcases not_and_or.mp hy with h1 | h2
  · split_ifs <;> linarith
  · split_ifs <;> linarith

private theorem shiftInv_mem_Icc {y₀ ε y : ℝ} (hε : 0 < ε)
    (hy : y ∈ Icc (y₀ - ε) (y₀ + ε)) :
    shiftInv y₀ ε y ∈ Icc (y₀ - ε) (y₀ + ε) := by
  unfold shiftInv
  rcases hy with ⟨h1, h2⟩
  split_ifs <;> constructor <;> linarith

private theorem shiftFwd_mem_Ioo {y₀ ε y : ℝ} (hε : 0 < ε)
    (hy : y ∈ Ioo (y₀ - ε) (y₀ + ε)) :
    shiftFwd y₀ ε y ∈ Ioo (y₀ - ε) (y₀ + ε) := by
  unfold shiftFwd
  rcases hy with ⟨h1, h2⟩
  split_ifs <;> constructor <;> linarith

private theorem shiftInv_at_center {y₀ ε : ℝ} (hε : 0 < ε) :
    shiftInv y₀ ε y₀ = y₀ - ε / 2 := by
  unfold shiftInv
  split_ifs <;> linarith

private theorem continuous_shiftInv {y₀ ε : ℝ} (hε : 0 < ε) : Continuous (shiftInv y₀ ε) := by
  have h1 : Continuous (fun y : ℝ ↦ if y ≤ y₀ + ε then y₀ - ε / 2 + 3 * (y - y₀) / 2 else y) :=
    Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const
      (fun y hy ↦ by linarith)
  have h2 : Continuous (fun y : ℝ ↦
      if y ≤ y₀ then y₀ - ε + (y - (y₀ - ε)) / 2
      else if y ≤ y₀ + ε then y₀ - ε / 2 + 3 * (y - y₀) / 2 else y) := by
    refine Continuous.if_le (by fun_prop) h1 continuous_id continuous_const (fun y hy ↦ ?_)
    split_ifs <;> linarith
  unfold shiftInv
  refine Continuous.if_le continuous_id h2 continuous_id continuous_const (fun y hy ↦ ?_)
  split_ifs <;> linarith

/-- Perturb a finite-crossing Reeb drawing `D` in an arbitrarily small strip around `y₀` so that
no crossing occurs at `y₀`, while preserving `crossingCount` and keeping previously cleared vertex
heights free of crossings. -/
private theorem clear_level_crossings {V : Type*} [Finite V] (R : ReebGraph V)
    (D : ReebDrawing R) (hfin : D.crossingSet.Finite) (y₀ : ℝ) :
    ∃ D₁ : ReebDrawing R,
      D₁.xPos = D.xPos ∧
      D₁.crossingCount = D.crossingCount ∧
      (∀ p, ¬ D₁.EdgeCrossesAt p y₀) ∧
      (∀ v : V, R.height v ≠ y₀ →
        (∀ p, ¬ D.EdgeCrossesAt p (R.height v)) → ∀ p, ¬ D₁.EdgeCrossesAt p (R.height v)) := by
  classical
  let Vfin : Fintype V := Fintype.ofFinite V
  let S_vert : Finset ℝ :=
    (Finset.univ.filter fun w : V ↦ R.height w ≠ y₀).image fun w ↦ |R.height w - y₀|
  let C_fin : Finset (Sym2 (Sym2 V) × ℝ) := hfin.toFinset
  let S_cross : Finset ℝ :=
    (C_fin.filter fun q ↦ q.2 < y₀).image fun q ↦ y₀ - q.2
  have hsep : ∃ ε > 0,
      (∀ w : V, R.height w ≠ y₀ → ε < |R.height w - y₀|) ∧
      (∀ q ∈ D.crossingSet, q.2 < y₀ → ε < y₀ - q.2) ∧
      (∀ ⦃u v : V⦄ (h : R.graph.Adj u v), R.lo u v < y₀ → y₀ < R.hi u v →
        ∀ v₀ : V, R.height v₀ = y₀ →
          (∀ y ∈ Icc (y₀ - ε) (y₀ + ε), D.xEdge h y ≠ D.xPos v₀) ∧
          (∀ ⦃u' v' : V⦄ (h' : R.graph.Adj u' v'), (u' = v₀ ∨ v' = v₀) →
            ∀ y₁ ∈ Icc (y₀ - ε) (y₀ + ε), ∀ y₂ ∈ Icc (y₀ - ε) (y₀ + ε),
              y₂ ∈ Icc (R.lo u' v') (R.hi u' v') → D.xEdge h y₁ ≠ D.xEdge h' y₂)) := by
    have hlocal : ∀ (p : V × V) (v₀ : V),
        ∃ ε > 0,
          ∀ (h : R.graph.Adj p.1 p.2), R.lo p.1 p.2 < y₀ → y₀ < R.hi p.1 p.2 →
          R.height v₀ = y₀ →
            (∀ y ∈ Icc (y₀ - ε) (y₀ + ε), D.xEdge h y ≠ D.xPos v₀) ∧
            (∀ ⦃u' v' : V⦄ (h' : R.graph.Adj u' v'), (u' = v₀ ∨ v' = v₀) →
              ∀ y₁ ∈ Icc (y₀ - ε) (y₀ + ε), ∀ y₂ ∈ Icc (y₀ - ε) (y₀ + ε),
                y₂ ∈ Icc (R.lo u' v') (R.hi u' v') → D.xEdge h y₁ ≠ D.xEdge h' y₂) := by
      intro ⟨u, v⟩ v₀
      by_cases hcond : R.graph.Adj u v ∧ R.lo u v < y₀ ∧ y₀ < R.hi u v ∧ R.height v₀ = y₀
      · rcases hcond with ⟨h, hlo, hhi, hv₀⟩
        set δ := |D.xEdge h y₀ - D.xPos v₀| with hδ_def
        have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (by
          rw [← hv₀]; exact D.xEdge_ne_vertex h v₀ (by rwa [hv₀]) (by rwa [hv₀])))
        have hcont_h : ContinuousAt (D.xEdge h) y₀ :=
          (D.xEdge_continuousOn h).continuousAt (Icc_mem_nhds hlo hhi)
        obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.continuousAt_iff.mp hcont_h (δ / 2) (half_pos hδ)
        have hinc_eps : ∀ (p' : V × V), ∃ ε' > 0,
            ∀ (h' : R.graph.Adj p'.1 p'.2), (p'.1 = v₀ ∨ p'.2 = v₀) →
              ∀ y₂ ∈ Icc (y₀ - ε') (y₀ + ε'), y₂ ∈ Icc (R.lo p'.1 p'.2) (R.hi p'.1 p'.2) →
                |D.xEdge h' y₂ - D.xPos v₀| < δ / 2 := by
          intro ⟨u', v'⟩
          by_cases hinc : R.graph.Adj u' v' ∧ (u' = v₀ ∨ v' = v₀)
          · rcases hinc with ⟨h', huv'⟩
            have hy₀_mem : y₀ ∈ Icc (R.lo u' v') (R.hi u' v') := by
              rcases huv' with rfl | rfl
              · rw [← hv₀]; exact R.left_mem_Icc u' v'
              · rw [← hv₀]; exact R.right_mem_Icc u' v'
            have hval : D.xEdge h' y₀ = D.xPos v₀ := by
              rcases huv' with rfl | rfl
              · rw [← hv₀, D.xEdge_left h']
              · rw [← hv₀, D.xEdge_right h']
            obtain ⟨ε', hε', hball'⟩ := Metric.continuousWithinAt_iff.mp
              ((D.xEdge_continuousOn h') y₀ hy₀_mem) (δ / 2) (half_pos hδ)
            refine ⟨ε' / 2, half_pos hε', fun _ _ y₂ hy₂_Icc hy₂_span ↦ ?_⟩
            have hdist : dist y₂ y₀ < ε' := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hy₂_Icc.1], by linarith [hy₂_Icc.2]⟩
            have hres := hball' hy₂_span hdist
            rwa [Real.dist_eq, hval] at hres
          · exact ⟨1, zero_lt_one, fun h'' huv'' ↦ absurd ⟨h'', huv''⟩ hinc⟩
        choose ε_inc hε_inc_pos hε_inc_prop using hinc_eps
        let S_inc : Finset ℝ := Finset.univ.image ε_inc
        let ε := min (ε₀ / 2) (if hne : S_inc.Nonempty then S_inc.min' hne else 1)
        have hε_pos : 0 < ε := by
          refine lt_min (half_pos hε₀) ?_
          split_ifs with hne
          · obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp (Finset.min'_mem S_inc hne)
            rw [← hp']; exact hε_inc_pos p'
          · exact zero_lt_one
        refine ⟨ε, hε_pos, fun h₁ _ _ _ ↦ ?_⟩
        have hball_h : ∀ y₁ ∈ Icc (y₀ - ε) (y₀ + ε), |D.xEdge h₁ y₁ - D.xEdge h₁ y₀| < δ / 2 := by
          intro y₁ hy₁
          have hdist : dist y₁ y₀ < ε₀ := by
            rw [Real.dist_eq, abs_lt]
            have hle : ε ≤ ε₀ / 2 := min_le_left _ _
            exact ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
          simpa [Real.dist_eq] using hball₀ hdist
        constructor
        · intro y₁ hy₁ heq
          have hb := hball_h y₁ hy₁
          rw [heq] at hb
          have hsym : |D.xPos v₀ - D.xEdge h y₀| = δ := abs_sub_comm _ _
          linarith
        · intro u' v' h' huv' y₁ hy₁ y₂ hy₂ hy₂_span heq
          have hle_inc : ε ≤ ε_inc (u', v') := by
            have hmem : ε_inc (u', v') ∈ S_inc :=
              Finset.mem_image.mpr ⟨(u', v'), Finset.mem_univ _, rfl⟩
            have hne : S_inc.Nonempty := ⟨_, hmem⟩
            have hmin :
                (if hne' : S_inc.Nonempty then S_inc.min' hne' else 1) = S_inc.min' hne := by
              simp [hne]
            exact le_trans (min_le_right _ _) (by rw [hmin]; exact Finset.min'_le _ _ hmem)
          have hb₁ := hball_h y₁ hy₁
          have hb₂ := hε_inc_prop (u', v') h' huv' y₂
            ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩ hy₂_span
          rw [heq] at hb₁
          have htri : δ ≤ |D.xEdge h' y₂ - D.xEdge h y₀| + |D.xEdge h' y₂ - D.xPos v₀| := by
            rw [hδ_def]
            calc |D.xEdge h y₀ - D.xPos v₀|
                = |(D.xEdge h y₀ - D.xEdge h' y₂) + (D.xEdge h' y₂ - D.xPos v₀)| := by
                  congr 1; ring
              _ ≤ |D.xEdge h y₀ - D.xEdge h' y₂| + |D.xEdge h' y₂ - D.xPos v₀| :=
                  abs_add_le _ _
              _ = |D.xEdge h' y₂ - D.xEdge h y₀| + |D.xEdge h' y₂ - D.xPos v₀| := by
                  rw [abs_sub_comm]
          linarith
      · exact ⟨1, zero_lt_one, fun h hlo hhi hv₀ ↦ absurd ⟨h, hlo, hhi, hv₀⟩ hcond⟩
    choose ε_loc hε_loc_pos hε_loc_prop using hlocal
    let S_loc : Finset ℝ :=
      (Finset.univ ×ˢ Finset.univ).image fun x : (V × V) × V ↦ ε_loc x.1 x.2
    let S_all : Finset ℝ := {1} ∪ S_vert ∪ S_cross ∪ S_loc
    have hS_ne : S_all.Nonempty := ⟨1, by simp [S_all]⟩
    have hS_pos : ∀ x ∈ S_all, 0 < x := by
      intro x hx
      simp only [S_all, Finset.mem_union, Finset.mem_singleton, S_vert, S_cross, S_loc,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, C_fin,
        Set.Finite.mem_toFinset] at hx
      rcases hx with (((rfl | ⟨w, hw, rfl⟩) | ⟨q, ⟨_, hq⟩, rfl⟩) | ⟨⟨p, v₀⟩, _, rfl⟩)
      · exact zero_lt_one
      · exact abs_pos.mpr (sub_ne_zero.mpr hw)
      · linarith
      · exact hε_loc_pos p v₀
    let ε := S_all.min' hS_ne / 2
    have hε_pos : 0 < ε := half_pos (hS_pos _ (Finset.min'_mem S_all hS_ne))
    have hε_lt : ∀ x ∈ S_all, ε < x := fun x hx ↦ by
      have hle := Finset.min'_le S_all x hx
      have hpos := hS_pos x hx
      dsimp only [ε]; linarith
    refine ⟨ε, hε_pos, ?_, ?_, ?_⟩
    · intro w hw
      exact hε_lt _ (by
        simp only [S_all, Finset.mem_union, S_vert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨w, hw, rfl⟩)))
    · intro q hq hqlt
      exact hε_lt _ (by
        simp only [S_all, Finset.mem_union, S_cross, C_fin, Finset.mem_image, Finset.mem_filter,
          Set.Finite.mem_toFinset]
        exact Or.inl (Or.inr ⟨q, ⟨hq, hqlt⟩, rfl⟩))
    · intro u v h hlo hhi v₀ hv₀
      have hle_loc : ε ≤ ε_loc (u, v) v₀ := (hε_lt _ (by
        simp only [S_all, Finset.mem_union, S_loc, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, and_self, true_and]
        exact Or.inr ⟨((u, v), v₀), rfl⟩)).le
      have hprop := hε_loc_prop (u, v) v₀ h hlo hhi hv₀
      refine ⟨fun y hy ↦ hprop.1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        fun u' v' h' huv' y₁ hy₁ y₂ hy₂ hspan ↦
          hprop.2 h' huv' y₁ ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
            y₂ ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩ hspan⟩
  obtain ⟨ε, hε_pos, hε_vert, hε_cross, hε_sep⟩ := hsep
  have hpass_Icc : ∀ {u v : V}, R.lo u v < y₀ → y₀ < R.hi u v →
      Icc (y₀ - ε) (y₀ + ε) ⊆ Ioo (R.lo u v) (R.hi u v) := by
    intro u v hlo hhi y hy
    have hlo_lt : R.lo u v < y₀ - ε := by
      rcases le_total (R.height u) (R.height v) with hle | hle
      · rw [ReebGraph.lo_eq_left hle] at hlo ⊢
        have hv := hε_vert u hlo.ne
        rw [abs_of_neg (sub_neg.mpr hlo)] at hv; linarith
      · rw [ReebGraph.lo_eq_right hle] at hlo ⊢
        have hv := hε_vert v hlo.ne
        rw [abs_of_neg (sub_neg.mpr hlo)] at hv; linarith
    have hhi_gt : y₀ + ε < R.hi u v := by
      rcases le_total (R.height u) (R.height v) with hle | hle
      · rw [ReebGraph.hi_eq_right hle] at hhi ⊢
        have hv := hε_vert v hhi.ne'
        rw [abs_of_pos (sub_pos.mpr hhi)] at hv; linarith
      · rw [ReebGraph.hi_eq_left hle] at hhi ⊢
        have hv := hε_vert u hhi.ne'
        rw [abs_of_pos (sub_pos.mpr hhi)] at hv; linarith
    exact ⟨lt_of_lt_of_le hlo_lt hy.1, lt_of_le_of_lt hy.2 hhi_gt⟩
  have hnonpass_inc : ∀ {u v : V}, ¬ (R.lo u v < y₀ ∧ y₀ < R.hi u v) →
      ∀ y ∈ Ioo (y₀ - ε) (y₀ + ε), R.lo u v < y → y < R.hi u v →
        ∃ v₀ : V, R.height v₀ = y₀ ∧ (u = v₀ ∨ v = v₀) := by
    intro u v hnp y hy hlo hhi
    by_contra hno
    push Not at hno
    have hu : R.height u ≠ y₀ := fun h ↦ (hno u h).1 rfl
    have hv : R.height v ≠ y₀ := fun h ↦ (hno v h).2 rfl
    have hlo_ne : R.lo u v ≠ y₀ := by
      rcases le_total (R.height u) (R.height v) with hle | hle
      · rwa [ReebGraph.lo_eq_left hle]
      · rwa [ReebGraph.lo_eq_right hle]
    have hhi_ne : R.hi u v ≠ y₀ := by
      rcases le_total (R.height u) (R.height v) with hle | hle
      · rwa [ReebGraph.hi_eq_right hle]
      · rwa [ReebGraph.hi_eq_left hle]
    have hcase : R.hi u v < y₀ ∨ y₀ < R.lo u v := by
      by_contra h'
      push Not at h'
      exact hnp ⟨lt_of_le_of_ne h'.2 hlo_ne, lt_of_le_of_ne h'.1 hhi_ne.symm⟩
    rcases hcase with hhi_lt | hlo_gt
    · have hv_lt : R.hi u v < y₀ - ε := by
        rcases le_total (R.height u) (R.height v) with hle | hle
        · rw [ReebGraph.hi_eq_right hle] at hhi_lt ⊢
          have h1 := hε_vert v hv
          rw [abs_of_neg (sub_neg.mpr hhi_lt)] at h1; linarith
        · rw [ReebGraph.hi_eq_left hle] at hhi_lt ⊢
          have h1 := hε_vert u hu
          rw [abs_of_neg (sub_neg.mpr hhi_lt)] at h1; linarith
      linarith [hy.1]
    · have hv_gt : y₀ + ε < R.lo u v := by
        rcases le_total (R.height u) (R.height v) with hle | hle
        · rw [ReebGraph.lo_eq_left hle] at hlo_gt ⊢
          have h1 := hε_vert u hu
          rw [abs_of_pos (sub_pos.mpr hlo_gt)] at h1; linarith
        · rw [ReebGraph.lo_eq_right hle] at hlo_gt ⊢
          have h1 := hε_vert v hv
          rw [abs_of_pos (sub_pos.mpr hlo_gt)] at h1; linarith
      linarith [hy.2]
  let D₁ : ReebDrawing R :=
    { xPos := D.xPos
      pos_injective := D.pos_injective
      xEdge := fun u v h y ↦
        if R.lo u v < y₀ ∧ y₀ < R.hi u v then D.xEdge h (shiftInv y₀ ε y) else D.xEdge h y
      xEdge_symm := fun u v h y hy ↦ by
        simp only [ReebGraph.lo_symm, ReebGraph.hi_symm]
        split_ifs with hpass
        · have hy' : shiftInv y₀ ε y ∈ Icc (R.lo u v) (R.hi u v) := by
            by_cases hmem : y ∈ Icc (y₀ - ε) (y₀ + ε)
            · have hm := hpass_Icc hpass.1 hpass.2 (shiftInv_mem_Icc hε_pos hmem)
              exact ⟨hm.1.le, hm.2.le⟩
            · rw [shiftInv_eq_self_of_not_mem (fun h' ↦ hmem ⟨h'.1.le, h'.2.le⟩)]
              exact hy
          exact D.xEdge_symm h (shiftInv y₀ ε y) hy'
        · exact D.xEdge_symm h y hy
      xEdge_continuousOn := fun u v h ↦ by
        split_ifs with hpass
        · refine (D.xEdge_continuousOn h).comp (continuous_shiftInv hε_pos).continuousOn ?_
          intro y hy
          by_cases hmem : y ∈ Icc (y₀ - ε) (y₀ + ε)
          · have hm := hpass_Icc hpass.1 hpass.2 (shiftInv_mem_Icc hε_pos hmem)
            exact ⟨hm.1.le, hm.2.le⟩
          · rw [shiftInv_eq_self_of_not_mem (fun h' ↦ hmem ⟨h'.1.le, h'.2.le⟩)]
            exact hy
        · exact D.xEdge_continuousOn h
      xEdge_left := fun u v h ↦ by
        split_ifs with hpass
        · have hout : ¬ (y₀ - ε < R.height u ∧ R.height u < y₀ + ε) := by
            intro h'
            have h1 := hpass_Icc hpass.1 hpass.2 ⟨h'.1.le, h'.2.le⟩
            rcases lt_or_gt_of_ne (R.height_ne_of_adj h) with hlt | hgt
            · rw [ReebGraph.lo_eq_left hlt.le] at h1; linarith [h1.1]
            · rw [ReebGraph.hi_eq_left hgt.le] at h1; linarith [h1.2]
          rw [shiftInv_eq_self_of_not_mem hout, D.xEdge_left h]
        · exact D.xEdge_left h
      xEdge_right := fun u v h ↦ by
        split_ifs with hpass
        · have hout : ¬ (y₀ - ε < R.height v ∧ R.height v < y₀ + ε) := by
            intro h'
            have h1 := hpass_Icc hpass.1 hpass.2 ⟨h'.1.le, h'.2.le⟩
            rcases lt_or_gt_of_ne (R.height_ne_of_adj h) with hlt | hgt
            · rw [ReebGraph.hi_eq_right hlt.le] at h1; linarith [h1.2]
            · rw [ReebGraph.lo_eq_right hgt.le] at h1; linarith [h1.1]
          rw [shiftInv_eq_self_of_not_mem hout, D.xEdge_right h]
        · exact D.xEdge_right h
      xEdge_ne_vertex := fun u v h w hlo hhi ↦ by
        split_ifs with hpass
        · by_cases hw : R.height w = y₀
          · have hmem : shiftInv y₀ ε (R.height w) ∈ Icc (y₀ - ε) (y₀ + ε) :=
              shiftInv_mem_Icc hε_pos (by rw [hw]; exact ⟨by linarith, by linarith⟩)
            exact (hε_sep h hpass.1 hpass.2 w hw).1 _ hmem
          · have hout : ¬ (y₀ - ε < R.height w ∧ R.height w < y₀ + ε) := by
              intro h'
              have hv := hε_vert w hw
              have hlt : |R.height w - y₀| < ε :=
                abs_lt.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩
              linarith
            rw [shiftInv_eq_self_of_not_mem hout]
            exact D.xEdge_ne_vertex h w hlo hhi
        · exact D.xEdge_ne_vertex h w hlo hhi }
  let bothPass (p : Sym2 (Sym2 V)) : Prop :=
    ∃ (u₁ v₁ u₂ v₂ : V), p = s(s(u₁, v₁), s(u₂, v₂)) ∧
      R.lo u₁ v₁ < y₀ ∧ y₀ < R.hi u₁ v₁ ∧ R.lo u₂ v₂ < y₀ ∧ y₀ < R.hi u₂ v₂
  let f : Sym2 (Sym2 V) × ℝ → Sym2 (Sym2 V) × ℝ :=
    fun q ↦ (q.1, if bothPass q.1 then shiftInv y₀ ε q.2 else q.2)
  let g : Sym2 (Sym2 V) × ℝ → Sym2 (Sym2 V) × ℝ :=
    fun q ↦ (q.1, if bothPass q.1 then shiftFwd y₀ ε q.2 else q.2)
  have hbothPass_mk : ∀ {u₁ v₁ u₂ v₂ : V},
      bothPass s(s(u₁, v₁), s(u₂, v₂)) ↔
        (R.lo u₁ v₁ < y₀ ∧ y₀ < R.hi u₁ v₁) ∧ (R.lo u₂ v₂ < y₀ ∧ y₀ < R.hi u₂ v₂) := by
    intro u₁ v₁ u₂ v₂
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, hp, h1, h2, h3, h4⟩
      rcases Sym2.eq_iff.mp hp with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
      · rw [ReebDrawing.lo_eq_of_sym2_eq R he₁, ReebDrawing.hi_eq_of_sym2_eq R he₁,
          ReebDrawing.lo_eq_of_sym2_eq R he₂, ReebDrawing.hi_eq_of_sym2_eq R he₂]
        exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · rw [ReebDrawing.lo_eq_of_sym2_eq R he₁, ReebDrawing.hi_eq_of_sym2_eq R he₁,
          ReebDrawing.lo_eq_of_sym2_eq R he₂, ReebDrawing.hi_eq_of_sym2_eq R he₂]
        exact ⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨u₁, v₁, u₂, v₂, rfl, h1, h2, h3, h4⟩
  have hfg : ∀ q, g (f q) = q := by
    intro ⟨p, y⟩
    simp only [f, g]
    split_ifs
    · exact Prod.ext rfl (shiftInv_left_inv hε_pos y)
    · rfl
  have hgf : ∀ q, f (g q) = q := by
    intro ⟨p, y⟩
    simp only [f, g]
    split_ifs
    · exact Prod.ext rfl (shiftInv_right_inv hε_pos y)
    · rfl
  have hf_maps : ∀ q ∈ D₁.crossingSet, f q ∈ D.crossingSet := by
    rintro ⟨p, y⟩ hq
    rw [ReebDrawing.mem_crossingSet_iff, ReebDrawing.edgeCrossesAt_iff] at hq
    rcases hq with ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    simp only [f, ReebDrawing.mem_crossingSet_iff]
    rw [D.edgeCrossesAt_mk_iff h₁ h₂]
    dsimp only [D₁] at hx
    by_cases hp₁ : R.lo u₁ v₁ < y₀ ∧ y₀ < R.hi u₁ v₁ <;>
      by_cases hp₂ : R.lo u₂ v₂ < y₀ ∧ y₀ < R.hi u₂ v₂
    · have hbp : bothPass s(s(u₁, v₁), s(u₂, v₂)) := hbothPass_mk.mpr ⟨hp₁, hp₂⟩
      simp only [hbp, ↓reduceIte]
      simp only [hp₁, hp₂] at hx
      by_cases hy : y ∈ Ioo (y₀ - ε) (y₀ + ε)
      · have hm₁ := hpass_Icc hp₁.1 hp₁.2 (shiftInv_mem_Icc hε_pos ⟨hy.1.le, hy.2.le⟩)
        have hm₂ := hpass_Icc hp₂.1 hp₂.2 (shiftInv_mem_Icc hε_pos ⟨hy.1.le, hy.2.le⟩)
        exact ⟨hne, hm₁.1, hm₁.2, hm₂.1, hm₂.2, hx⟩
      · rw [shiftInv_eq_self_of_not_mem hy] at hx ⊢
        exact ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    · have hnbp : ¬ bothPass s(s(u₁, v₁), s(u₂, v₂)) := fun h ↦ hp₂ (hbothPass_mk.mp h).2
      simp only [hnbp, ↓reduceIte]
      simp only [hp₁, hp₂, ↓reduceIte] at hx
      by_cases hy : y ∈ Ioo (y₀ - ε) (y₀ + ε)
      · exfalso
        obtain ⟨v₀, hv₀, hinc⟩ := hnonpass_inc hp₂ y hy hlo₂ hhi₂
        exact (hε_sep h₁ hp₁.1 hp₁.2 v₀ hv₀).2 h₂ hinc
          (shiftInv y₀ ε y) (shiftInv_mem_Icc hε_pos ⟨hy.1.le, hy.2.le⟩)
          y ⟨hy.1.le, hy.2.le⟩ ⟨hlo₂.le, hhi₂.le⟩ hx
      · rw [shiftInv_eq_self_of_not_mem hy] at hx
        exact ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    · have hnbp : ¬ bothPass s(s(u₁, v₁), s(u₂, v₂)) := fun h ↦ hp₁ (hbothPass_mk.mp h).1
      simp only [hnbp, ↓reduceIte]
      simp only [hp₁, hp₂, ↓reduceIte] at hx
      by_cases hy : y ∈ Ioo (y₀ - ε) (y₀ + ε)
      · exfalso
        obtain ⟨v₀, hv₀, hinc⟩ := hnonpass_inc hp₁ y hy hlo₁ hhi₁
        exact (hε_sep h₂ hp₂.1 hp₂.2 v₀ hv₀).2 h₁ hinc
          (shiftInv y₀ ε y) (shiftInv_mem_Icc hε_pos ⟨hy.1.le, hy.2.le⟩)
          y ⟨hy.1.le, hy.2.le⟩ ⟨hlo₁.le, hhi₁.le⟩ hx.symm
      · rw [shiftInv_eq_self_of_not_mem hy] at hx
        exact ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    · have hnbp : ¬ bothPass s(s(u₁, v₁), s(u₂, v₂)) := fun h ↦ hp₁ (hbothPass_mk.mp h).1
      simp only [hnbp, ↓reduceIte]
      simp only [hp₁, hp₂, ↓reduceIte] at hx
      exact ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
  have hg_maps : ∀ q ∈ D.crossingSet, g q ∈ D₁.crossingSet := by
    rintro ⟨p, y⟩ hq
    rw [ReebDrawing.mem_crossingSet_iff, ReebDrawing.edgeCrossesAt_iff] at hq
    rcases hq with ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    simp only [g, ReebDrawing.mem_crossingSet_iff]
    rw [D₁.edgeCrossesAt_mk_iff h₁ h₂]
    dsimp only [D₁]
    by_cases hp₁ : R.lo u₁ v₁ < y₀ ∧ y₀ < R.hi u₁ v₁ <;>
      by_cases hp₂ : R.lo u₂ v₂ < y₀ ∧ y₀ < R.hi u₂ v₂
    · have hbp : bothPass s(s(u₁, v₁), s(u₂, v₂)) := hbothPass_mk.mpr ⟨hp₁, hp₂⟩
      simp only [hbp, hp₁, hp₂, ↓reduceIte, shiftInv_right_inv hε_pos]
      by_cases hy : y ∈ Ioo (y₀ - ε) (y₀ + ε)
      · have hm₁ := hpass_Icc hp₁.1 hp₁.2
          ⟨(shiftFwd_mem_Ioo hε_pos hy).1.le, (shiftFwd_mem_Ioo hε_pos hy).2.le⟩
        have hm₂ := hpass_Icc hp₂.1 hp₂.2
          ⟨(shiftFwd_mem_Ioo hε_pos hy).1.le, (shiftFwd_mem_Ioo hε_pos hy).2.le⟩
        exact ⟨hne, hm₁.1, hm₁.2, hm₂.1, hm₂.2, hx⟩
      · rw [shiftFwd_eq_self_of_not_mem hy]
        exact ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    · have hnbp : ¬ bothPass s(s(u₁, v₁), s(u₂, v₂)) := fun h ↦ hp₂ (hbothPass_mk.mp h).2
      simp only [hnbp, hp₁, hp₂, ↓reduceIte]
      by_cases hy : y ∈ Ioo (y₀ - ε) (y₀ + ε)
      · exfalso
        obtain ⟨v₀, hv₀, hinc⟩ := hnonpass_inc hp₂ y hy hlo₂ hhi₂
        exact (hε_sep h₁ hp₁.1 hp₁.2 v₀ hv₀).2 h₂ hinc y ⟨hy.1.le, hy.2.le⟩
          y ⟨hy.1.le, hy.2.le⟩ ⟨hlo₂.le, hhi₂.le⟩ hx
      · rw [shiftInv_eq_self_of_not_mem hy]
        exact ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    · have hnbp : ¬ bothPass s(s(u₁, v₁), s(u₂, v₂)) := fun h ↦ hp₁ (hbothPass_mk.mp h).1
      simp only [hnbp, hp₁, hp₂, ↓reduceIte]
      by_cases hy : y ∈ Ioo (y₀ - ε) (y₀ + ε)
      · exfalso
        obtain ⟨v₀, hv₀, hinc⟩ := hnonpass_inc hp₁ y hy hlo₁ hhi₁
        exact (hε_sep h₂ hp₂.1 hp₂.2 v₀ hv₀).2 h₁ hinc y ⟨hy.1.le, hy.2.le⟩
          y ⟨hy.1.le, hy.2.le⟩ ⟨hlo₁.le, hhi₁.le⟩ hx.symm
      · rw [shiftInv_eq_self_of_not_mem hy]
        exact ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    · have hnbp : ¬ bothPass s(s(u₁, v₁), s(u₂, v₂)) := fun h ↦ hp₁ (hbothPass_mk.mp h).1
      simp only [hnbp, hp₁, hp₂, ↓reduceIte]
      exact ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
  have hcount : D₁.crossingCount = D.crossingCount := by
    refine ReebDrawing.crossingCount_eq_of_equiv D₁ D
      { toFun := fun q ↦ ⟨f q.1, hf_maps q.1 q.2⟩
        invFun := fun q ↦ ⟨g q.1, hg_maps q.1 q.2⟩
        left_inv := fun q ↦ Subtype.ext (hfg q.1)
        right_inv := fun q ↦ Subtype.ext (hgf q.1) }
  refine ⟨D₁, rfl, hcount, ?_, ?_⟩
  · intro p hcross
    have hmemD := hf_maps (p, y₀) (ReebDrawing.mem_crossingSet_iff.mpr hcross)
    rw [ReebDrawing.edgeCrossesAt_iff] at hcross
    rcases hcross with ⟨u₁, v₁, u₂, v₂, _, _, rfl, _, hlo₁, hhi₁, hlo₂, hhi₂, _⟩
    have hbp : bothPass s(s(u₁, v₁), s(u₂, v₂)) := hbothPass_mk.mpr ⟨⟨hlo₁, hhi₁⟩, ⟨hlo₂, hhi₂⟩⟩
    simp only [f, hbp, ↓reduceIte, shiftInv_at_center hε_pos] at hmemD
    have hlt := hε_cross _ hmemD (by linarith)
    dsimp only at hlt
    linarith
  · intro v hne hclear p hcross
    have hmemD := hf_maps (p, R.height v) (ReebDrawing.mem_crossingSet_iff.mpr hcross)
    have hout : ¬ (y₀ - ε < R.height v ∧ R.height v < y₀ + ε) := by
      intro h'
      have hv := hε_vert v hne
      have : |R.height v - y₀| < ε := abs_lt.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩
      linarith
    simp only [f, shiftInv_eq_self_of_not_mem hout, ite_self] at hmemD
    exact hclear p (ReebDrawing.mem_crossingSet_iff.mp hmemD)

/-- Any finite-crossing drawing of a finite Reeb graph can be perturbed without changing its
crossing count so that no crossing occurs at any vertex height. -/
theorem exists_drawing_no_level_crossings {V : Type*} [Finite V] (R : ReebGraph V)
    (D : ReebDrawing R) (hfin : D.crossingCount < ⊤) :
    ∃ D₁ : ReebDrawing R,
      D₁.crossingCount = D.crossingCount ∧
      ∀ v : V, ∀ p : Sym2 (Sym2 V), ¬ D₁.EdgeCrossesAt p (R.height v) := by
  classical
  let Vfin : Fintype V := Fintype.ofFinite V
  suffices h : ∀ S : Finset V, ∃ D₁ : ReebDrawing R,
      D₁.crossingCount = D.crossingCount ∧
      ∀ v ∈ S, ∀ p : Sym2 (Sym2 V), ¬ D₁.EdgeCrossesAt p (R.height v) by
    obtain ⟨D₁, hc, hclr⟩ := h Finset.univ
    exact ⟨D₁, hc, fun v p ↦ hclr v (Finset.mem_univ v) p⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨D, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a S _ ih =>
    obtain ⟨D₀, hc₀, hclr₀⟩ := ih
    have hfin₀ : D₀.crossingSet.Finite :=
      (ReebDrawing.crossingCount_lt_top_iff D₀).mp (by rw [hc₀]; exact hfin)
    obtain ⟨D₁, _, hc₁, hclr_a, hpres⟩ := clear_level_crossings R D₀ hfin₀ (R.height a)
    refine ⟨D₁, hc₁.trans hc₀, fun v hv p ↦ ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact hclr_a p
    · by_cases hh : R.height v = R.height a
      · rw [hh]; exact hclr_a p
      · exact hpres v hh (hclr₀ v hvS) p

end Papers.arxiv_2504_21329
