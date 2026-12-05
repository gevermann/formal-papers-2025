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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Acyclic Reeb Graphs: Paths and Caterpillars (Section 5.1)

This module formalizes Section 5.1 of *Drawing Reeb Graphs* (`main.tex:742-832`):

* Construction `construct:path` (`main.tex:759-764`): any path Reeb graph admits a crossing-free
  straight-line Reeb drawing placing `v_i` at `(i, h(v_i))`.
* Construction `construct:caterpillar` (`main.tex:797-801`): any caterpillar Reeb graph with
  maximum degree at most `3` (in particular, any generic caterpillar Reeb graph) admits a
  crossing-free straight-line Reeb drawing by extending its spine to a maximal path and drawing each
  remaining leg vertically at the `x`-coordinate of its spine neighbor.

## Main definitions

* `IsPathGraph`: predicate stating that a simple graph is isomorphic to a finite path `P_n`.
* `pathDrawing`: explicit straight-line drawing for a labeled path Reeb graph (`construct:path`).
* `IsCaterpillarGraph`: predicate stating that a simple graph is a finite caterpillar (a nonempty
  path spine together with leaves each having a unique neighbor on the spine).

## Main results

* `pathDrawing_isStraightLine`, `pathDrawing_crossingCount_eq_zero`: `pathDrawing` is a
  crossing-free straight-line Reeb drawing.
* `exists_planar_straightLine_drawing_of_isPath`: every path Reeb graph has a crossing-free
  straight-line drawing (`construct:path`).
* `exists_planar_straightLine_drawing_of_isCaterpillar`: every caterpillar Reeb graph of maximum
  degree `≤ 3` has a crossing-free straight-line drawing (`construct:caterpillar`).
* `exists_planar_straightLine_drawing_of_generic_caterpillar`: specialization to generic
  caterpillar Reeb graphs.
-/

open Set

namespace Papers.arxiv_2504_21329

public section

/-- A finite simple graph `G` on `V` is a **path graph** (`P_n`) if its vertices can be enumerated
as `e 0, ..., e (n - 1)` so that edges occur precisely between consecutive indices. -/
def IsPathGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (e : Fin n ≃ V),
    ∀ i j : Fin n, G.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Helper: strict interior interpolation value lies strictly between the endpoint `x`-values. -/
private theorem linearInterp_mem_Ioo_of_lt {x₁ y₁ x₂ y₂ y : ℝ}
    (hx : x₁ < x₂) (hy_ne : y₁ ≠ y₂)
    (hlo : min y₁ y₂ < y) (hhi : y < max y₁ y₂) :
    x₁ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₂ := by
  rcases lt_or_gt_of_ne hy_ne with hlt | hgt
  · rw [min_eq_left hlt.le] at hlo
    rw [max_eq_right hlt.le] at hhi
    have ht0 : 0 < (y - y₁) / (y₂ - y₁) := div_pos (by linarith) (by linarith)
    have ht1 : (y - y₁) / (y₂ - y₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    simp only [linearInterp_eq]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [min_eq_right hgt.le] at hlo
    rw [max_eq_left hgt.le] at hhi
    have ht0 : 0 < (y - y₁) / (y₂ - y₁) :=
      div_pos_of_neg_of_neg (by linarith) (by linarith)
    have ht1 : (y - y₁) / (y₂ - y₁) < 1 := by
      have hrew : (y - y₁) / (y₂ - y₁) = (y₁ - y) / (y₁ - y₂) := by field_simp; ring
      rw [hrew]; exact (div_lt_one (by linarith)).mpr (by linarith)
    simp only [linearInterp_eq]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Helper: `x`-coordinates and heights in `pathDrawing` are jointly injective. -/
private theorem pathDrawing_pos_injective {V : Type*} (R : ReebGraph V) {n : ℕ} (e : Fin n ≃ V) :
    Function.Injective (fun v ↦ (((e.symm v).val : ℝ) + 1, R.height v)) := by
  intro u v h
  have hx : ((e.symm u).val : ℝ) + 1 = ((e.symm v).val : ℝ) + 1 := congrArg Prod.fst h
  have hnat : (e.symm u).val = (e.symm v).val := by
    exact_mod_cast (by linarith : ((e.symm u).val : ℝ) = (e.symm v).val)
  exact e.symm.injective (Fin.ext hnat)

/-- **Construction `construct:path` (`main.tex:759-764`)**: given a path Reeb graph `R` with
consecutive vertex labeling `e : Fin n ≃ V`, place `e i` at `((i.val : ℝ) + 1, R.height (e i))`
and connect adjacent vertices by straight-line segments. -/
noncomputable def pathDrawing {V : Type*} (R : ReebGraph V) {n : ℕ} (e : Fin n ≃ V)
    (he : ∀ i j : Fin n, R.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ReebDrawing R :=
  ReebDrawing.ofStraightLine R (fun v ↦ ((e.symm v).val : ℝ) + 1) (pathDrawing_pos_injective R e)
    (fun u v hadj w hlo hhi hEq ↦ by
      have hadj' : R.graph.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using hadj
      rcases (he (e.symm u) (e.symm v)).mp hadj' with hstep | hstep
      · have hxlt : ((e.symm u).val : ℝ) + 1 < ((e.symm v).val : ℝ) + 1 := by
          have : (e.symm u).val < (e.symm v).val := by omega
          exact_mod_cast (Nat.add_lt_add_right this 1)
        have hb := linearInterp_mem_Ioo_of_lt hxlt (R.height_ne_of_adj hadj) hlo hhi
        rw [hEq] at hb
        have h1 : (e.symm u).val < (e.symm w).val := by
          exact_mod_cast (by linarith : ((e.symm u).val : ℝ) < (e.symm w).val)
        have h2 : (e.symm w).val < (e.symm v).val := by
          exact_mod_cast (by linarith : ((e.symm w).val : ℝ) < (e.symm v).val)
        omega
      · have hxlt : ((e.symm v).val : ℝ) + 1 < ((e.symm u).val : ℝ) + 1 := by
          have : (e.symm v).val < (e.symm u).val := by omega
          exact_mod_cast (Nat.add_lt_add_right this 1)
        rw [← linearInterp_symm (R.height_ne_of_adj hadj)] at hEq
        have hlo' : min (R.height v) (R.height u) < R.height w := by
          simpa [ReebGraph.lo_eq_min, min_comm] using hlo
        have hhi' : R.height w < max (R.height v) (R.height u) := by
          simpa [ReebGraph.hi_eq_max, max_comm] using hhi
        have hb := linearInterp_mem_Ioo_of_lt hxlt (R.height_ne_of_adj hadj).symm hlo' hhi'
        rw [hEq] at hb
        have h1 : (e.symm v).val < (e.symm w).val := by
          exact_mod_cast (by linarith : ((e.symm v).val : ℝ) < (e.symm w).val)
        have h2 : (e.symm w).val < (e.symm u).val := by
          exact_mod_cast (by linarith : ((e.symm w).val : ℝ) < (e.symm u).val)
        omega)

/-- The `x`-coordinate of vertex `e i` in `pathDrawing` is `i + 1` (1-indexed). -/
@[simp] theorem pathDrawing_xPos {V : Type*} (R : ReebGraph V) {n : ℕ} (e : Fin n ≃ V)
    (he : ∀ i j : Fin n, R.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (i : Fin n) :
    (pathDrawing R e he).xPos (e i) = (i.val : ℝ) + 1 := by
  rw [pathDrawing, ReebDrawing.ofStraightLine_xPos]
  simp

/-- `pathDrawing` is a straight-line Reeb drawing. -/
theorem pathDrawing_isStraightLine {V : Type*} (R : ReebGraph V) {n : ℕ} (e : Fin n ≃ V)
    (he : ∀ i j : Fin n, R.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (pathDrawing R e he).IsStraightLine :=
  ReebDrawing.ofStraightLine_isStraightLine _ _ _ _

/-- `pathDrawing` has zero crossings (`main.tex:791-793`). -/
theorem pathDrawing_crossingCount_eq_zero {V : Type*} (R : ReebGraph V) {n : ℕ} (e : Fin n ≃ V)
    (he : ∀ i j : Fin n, R.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (pathDrawing R e he).crossingCount = 0 := by
  rw [ReebDrawing.crossingCount_eq_zero_iff]
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne y hlo₁ hhi₁ hlo₂ hhi₂ hx
  have hslot : ∀ {u v : V} (h : R.graph.Adj u v),
      R.lo u v < y → y < R.hi u v →
      ∃ (k : ℕ) (hk1 : k + 1 < n),
        s(u, v) = s(e ⟨k, by omega⟩, e ⟨k + 1, hk1⟩) ∧
        (k : ℝ) + 1 < (pathDrawing R e he).xEdge h y ∧
        (pathDrawing R e he).xEdge h y < (k : ℝ) + 2 := by
    intro u v h hlo hhi
    have hadj' : R.graph.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using h
    rcases (he (e.symm u) (e.symm v)).mp hadj' with hstep | hstep
    · refine ⟨(e.symm u).val, by have := (e.symm v).isLt; omega, ?_, ?_⟩
      · have hu : e ⟨(e.symm u).val, (e.symm u).isLt⟩ = u := by simp
        have hv : e ⟨(e.symm u).val + 1, by have := (e.symm v).isLt; omega⟩ = v := by
          have : (⟨(e.symm u).val + 1, by have := (e.symm v).isLt; omega⟩ : Fin n) = e.symm v :=
            Fin.ext hstep
          rw [this]; simp
        rw [hu, hv]
      · have hxlt : ((e.symm u).val : ℝ) + 1 < ((e.symm v).val : ℝ) + 1 := by
          have : (e.symm u).val < (e.symm v).val := by omega
          exact_mod_cast (Nat.add_lt_add_right this 1)
        have hb := linearInterp_mem_Ioo_of_lt hxlt (R.height_ne_of_adj h) hlo hhi
        have hv' : ((e.symm v).val : ℝ) + 1 = ((e.symm u).val : ℝ) + 2 := by
          have : ((e.symm v).val : ℝ) = ((e.symm u).val : ℝ) + 1 := by exact_mod_cast hstep.symm
          linarith
        rw [hv'] at hb
        rw [pathDrawing, ReebDrawing.ofStraightLine_xEdge, hv']
        exact hb
    · refine ⟨(e.symm v).val, by have := (e.symm u).isLt; omega, ?_, ?_⟩
      · have hv : e ⟨(e.symm v).val, (e.symm v).isLt⟩ = v := by simp
        have hu : e ⟨(e.symm v).val + 1, by have := (e.symm u).isLt; omega⟩ = u := by
          have : (⟨(e.symm v).val + 1, by have := (e.symm u).isLt; omega⟩ : Fin n) = e.symm u :=
            Fin.ext hstep
          rw [this]; simp
        rw [hv, hu, Sym2.eq_swap]
      · have hxlt : ((e.symm v).val : ℝ) + 1 < ((e.symm u).val : ℝ) + 1 := by
          have : (e.symm v).val < (e.symm u).val := by omega
          exact_mod_cast (Nat.add_lt_add_right this 1)
        have hlo' : min (R.height v) (R.height u) < y := by
          simpa [ReebGraph.lo_eq_min, min_comm] using hlo
        have hhi' : y < max (R.height v) (R.height u) := by
          simpa [ReebGraph.hi_eq_max, max_comm] using hhi
        have hb := linearInterp_mem_Ioo_of_lt hxlt (R.height_ne_of_adj h).symm hlo' hhi'
        rw [linearInterp_symm (R.height_ne_of_adj h)] at hb
        have hu' : ((e.symm u).val : ℝ) + 1 = ((e.symm v).val : ℝ) + 2 := by
          have : ((e.symm u).val : ℝ) = ((e.symm v).val : ℝ) + 1 := by exact_mod_cast hstep.symm
          linarith
        rw [hu'] at hb
        rw [pathDrawing, ReebDrawing.ofStraightLine_xEdge, hu']
        exact hb
  obtain ⟨k₁, _, hs₁, hk₁l, hk₁r⟩ := hslot h₁ hlo₁ hhi₁
  obtain ⟨k₂, _, hs₂, hk₂l, hk₂r⟩ := hslot h₂ hlo₂ hhi₂
  rw [hx] at hk₁l hk₁r
  have hk_eq : k₁ = k₂ := by
    have h1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
    have h2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith
    have h1' : k₁ < k₂ + 1 := by exact_mod_cast h1
    have h2' : k₂ < k₁ + 1 := by exact_mod_cast h2
    omega
  subst hk_eq
  exact hne (hs₁.trans hs₂.symm)

/-- **Construction `construct:path` (`main.tex:759-764`)**: every path Reeb graph admits a
crossing-free straight-line Reeb drawing. -/
theorem exists_planar_straightLine_drawing_of_isPath {V : Type*} (R : ReebGraph V)
    (hP : IsPathGraph R.graph) :
    ∃ D : ReebDrawing R, D.IsStraightLine ∧ D.crossingCount = 0 := by
  obtain ⟨n, e, he⟩ := hP
  exact ⟨pathDrawing R e he, pathDrawing_isStraightLine R e he,
    pathDrawing_crossingCount_eq_zero R e he⟩

/-- Every path Reeb graph has crossing number `0`. -/
theorem crossingNumber_eq_zero_of_isPath {V : Type*} (R : ReebGraph V)
    (hP : IsPathGraph R.graph) : R.crossingNumber = 0 := by
  obtain ⟨D, _, h0⟩ := exists_planar_straightLine_drawing_of_isPath R hP
  exact le_antisymm (h0 ▸ R.crossingNumber_le D) bot_le

/-- A finite simple graph `G` on `V` is a **caterpillar graph** if there exists a nonempty path
(the **spine**) `spine : Fin m ↪ V` (`m ≥ 1`) whose induced edges are consecutive spine edges,
and every vertex outside the spine is a leaf whose unique neighbor in `G` lies on the spine. -/
def IsCaterpillarGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (spine : Fin m ↪ V),
    (∀ i j : Fin m, G.Adj (spine i) (spine j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ v : V, v ∉ Set.range spine →
      (∃! w : V, G.Adj v w) ∧ ∀ w : V, G.Adj v w → w ∈ Set.range spine)

/-- Helper: extend a caterpillar spine at its endpoints so that, under maximum degree `≤ 3`, every
spine vertex has at most one remaining non-spine leaf neighbor. -/
private theorem caterpillar_exists_maximal_spine {V : Type*} [Finite V] (R : ReebGraph V)
    (hCat : IsCaterpillarGraph R.graph) (hdeg3 : ∀ v : V, R.deg v ≤ 3) :
    ∃ (m : ℕ) (_ : 0 < m) (spine : Fin m ↪ V),
      (∀ i j : Fin m, R.graph.Adj (spine i) (spine j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ v : V, v ∉ Set.range spine →
        (∃! w : V, R.graph.Adj v w) ∧ ∀ w : V, R.graph.Adj v w → w ∈ Set.range spine) ∧
      (∀ i : Fin m, ∀ v₁ v₂ : V,
        v₁ ∉ Set.range spine → v₂ ∉ Set.range spine →
        R.graph.Adj (spine i) v₁ → R.graph.Adj (spine i) v₂ → v₁ = v₂) := by
  classical
  obtain ⟨m, hm, spine, hsp_adj, hleaf⟩ := hCat
  -- Helper: bound on the number of non-spine neighbors of a spine vertex.
  have hlegs_le : ∀ (u : V) (s_sp : Finset V),
      (∀ x ∈ s_sp, R.graph.Adj u x) →
      ∀ (s_lg : Finset V), Disjoint s_sp s_lg → (∀ x ∈ s_lg, R.graph.Adj u x) →
      s_sp.card + s_lg.card ≤ 3 := by
    intro u s_sp hsp s_lg hdisj hlg
    have hsub : ((s_sp ∪ s_lg : Finset V) : Set V) ⊆ R.graph.neighborSet u := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hsp x hx
      · exact hlg x hx
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, ← R.deg_eq_ncard] at hle
    exact le_trans hle (hdeg3 u)
  -- Helper: any vertex with `2` spine neighbors has at most `1` non-spine neighbor.
  have hat_most_one_of_two : ∀ (u a b : V), a ≠ b → R.graph.Adj u a → R.graph.Adj u b →
      ∀ (S : Set V), a ∈ S → b ∈ S →
      ∀ v₁ v₂, v₁ ∉ S → v₂ ∉ S → R.graph.Adj u v₁ → R.graph.Adj u v₂ → v₁ = v₂ := by
    intro u a b hab ha hb S haS hbS v₁ v₂ hv₁ hv₂ hadj₁ hadj₂
    by_contra hne
    have hdisj : Disjoint ({a, b} : Finset V) ({v₁, v₂} : Finset V) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
    have hle := hlegs_le u {a, b}
      (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      {v₁, v₂} hdisj
      (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair hab, Finset.card_pair hne] at hle
    omega
  -- Helper: any leaf `ℓ ∉ range spine` has 0 neighbors outside `{its spine parent}` (so 0 remaining
  -- legs).
  have hleaf_unique_adj : ∀ ℓ : V, ℓ ∉ Set.range spine → ∀ x y : V,
      R.graph.Adj ℓ x → R.graph.Adj ℓ y → x = y := by
    intro ℓ hℓ x y hx hy
    obtain ⟨w, _, hw⟩ := (hleaf ℓ hℓ).1
    exact (hw x hx).trans (hw y hy).symm
  -- Helper: prepend a leaf `ℓ ∉ range spine` adjacent to `spine 0` to extend the spine on the left.
  have hprepend : ∀ (m₀ : ℕ) (hm₀ : 0 < m₀) (sp : Fin m₀ ↪ V),
      (∀ i j : Fin m₀, R.graph.Adj (sp i) (sp j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (∀ v : V, v ∉ Set.range sp →
        (∃! w : V, R.graph.Adj v w) ∧ ∀ w : V, R.graph.Adj v w → w ∈ Set.range sp) →
      ∀ ℓ : V, ℓ ∉ Set.range sp → R.graph.Adj (sp ⟨0, hm₀⟩) ℓ →
      ∃ sp' : Fin (m₀ + 1) ↪ V,
        sp' ⟨0, by omega⟩ = ℓ ∧
        (∀ i : Fin m₀, sp' i.succ = sp i) ∧
        (∀ i j : Fin (m₀ + 1), R.graph.Adj (sp' i) (sp' j) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        (∀ v : V, v ∉ Set.range sp' →
          (∃! w : V, R.graph.Adj v w) ∧ ∀ w : V, R.graph.Adj v w → w ∈ Set.range sp') := by
    intro m₀ hm₀ sp hsp hlf ℓ hℓ hℓ_adj
    let f : Fin (m₀ + 1) → V := Fin.cases ℓ sp
    have hf_inj : Function.Injective f := by
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro hij; exfalso; simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
        exact hℓ ⟨j', hij.symm⟩
      · intro hij; exfalso; simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
        exact hℓ ⟨i', hij⟩
      · intro hij; simp only [f, Fin.cases_succ] at hij
        exact congrArg Fin.succ (sp.injective hij)
    refine ⟨⟨f, hf_inj⟩, rfl, fun _ ↦ rfl, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · change R.graph.Adj ℓ ℓ ↔ _; simp
      · change R.graph.Adj ℓ (sp j') ↔ _
        simp only [Fin.val_zero, Fin.val_succ]
        constructor
        · intro hadj
          obtain ⟨w, _, hw⟩ := (hlf ℓ hℓ).1
          have h1 : sp j' = sp ⟨0, hm₀⟩ := (hw _ hadj).trans (hw _ hℓ_adj.symm).symm
          have h2 : j' = ⟨0, hm₀⟩ := sp.injective h1
          left; have h2v : j'.val = 0 := congrArg Fin.val h2; omega
        · rintro (h | h)
          · have h2 : j' = ⟨0, hm₀⟩ := Fin.ext (by change j'.val = 0; omega)
            rw [h2]; exact hℓ_adj.symm
          · omega
      · change R.graph.Adj (sp i') ℓ ↔ _
        simp only [Fin.val_zero, Fin.val_succ]
        constructor
        · intro hadj
          obtain ⟨w, _, hw⟩ := (hlf ℓ hℓ).1
          have h1 : sp i' = sp ⟨0, hm₀⟩ := (hw _ hadj.symm).trans (hw _ hℓ_adj.symm).symm
          have h2 : i' = ⟨0, hm₀⟩ := sp.injective h1
          right; have h2v : i'.val = 0 := congrArg Fin.val h2; omega
        · rintro (h | h)
          · omega
          · have h2 : i' = ⟨0, hm₀⟩ := Fin.ext (by change i'.val = 0; omega)
            rw [h2]; exact hℓ_adj
      · change R.graph.Adj (sp i') (sp j') ↔ _
        simp only [Fin.val_succ]
        rw [hsp i' j']; omega
    · intro v hv
      have hv_not_sp : v ∉ Set.range sp := fun ⟨i, hi⟩ ↦ hv ⟨i.succ, hi⟩
      refine ⟨(hlf v hv_not_sp).1, fun w hw ↦ ?_⟩
      obtain ⟨i, hi⟩ := (hlf v hv_not_sp).2 w hw
      exact ⟨i.succ, hi⟩
  -- Helper: reverse a spine.
  have hrev : ∀ (m₀ : ℕ) (hm₀ : 0 < m₀) (sp : Fin m₀ ↪ V),
      (∀ i j : Fin m₀, R.graph.Adj (sp i) (sp j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (∀ v : V, v ∉ Set.range sp →
        (∃! w : V, R.graph.Adj v w) ∧ ∀ w : V, R.graph.Adj v w → w ∈ Set.range sp) →
      ∃ sp' : Fin m₀ ↪ V,
        (∀ i : Fin m₀, sp' i = sp i.rev) ∧
        (∀ i j : Fin m₀, R.graph.Adj (sp' i) (sp' j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        (∀ v : V, v ∉ Set.range sp' →
          (∃! w : V, R.graph.Adj v w) ∧ ∀ w : V, R.graph.Adj v w → w ∈ Set.range sp') := by
    intro m₀ hm₀ sp hsp hlf
    let sp' : Fin m₀ ↪ V := ⟨fun i ↦ sp i.rev, fun i j h ↦ Fin.rev_injective (sp.injective h)⟩
    have hrange : Set.range sp' = Set.range sp := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.rev, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i.rev, by change sp i.rev.rev = sp i; rw [Fin.rev_rev]⟩
    refine ⟨sp', fun _ ↦ rfl, ?_, fun v hv ↦ ?_⟩
    · intro i j
      change R.graph.Adj (sp i.rev) (sp j.rev) ↔ _
      rw [hsp i.rev j.rev]
      simp only [Fin.val_rev]
      have := i.isLt; have := j.isLt
      omega
    · rw [hrange] at hv ⊢; exact hlf v hv
  -- Step 1: extend left endpoint if it has a leg.
  have hstep1 : ∃ (m₁ : ℕ) (hm₁ : 0 < m₁) (sp₁ : Fin m₁ ↪ V),
      (∀ i j : Fin m₁, R.graph.Adj (sp₁ i) (sp₁ j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ v : V, v ∉ Set.range sp₁ →
        (∃! w : V, R.graph.Adj v w) ∧ ∀ w : V, R.graph.Adj v w → w ∈ Set.range sp₁) ∧
      (∀ i : Fin m₁, i.val + 1 < m₁ → ∀ v₁ v₂ : V,
        v₁ ∉ Set.range sp₁ → v₂ ∉ Set.range sp₁ →
        R.graph.Adj (sp₁ i) v₁ → R.graph.Adj (sp₁ i) v₂ → v₁ = v₂) ∧
      (m₁ = 1 → ∀ v : V, v ∉ Set.range sp₁ → ¬ R.graph.Adj (sp₁ ⟨0, hm₁⟩) v) := by
    by_cases h0 : ∃ ℓ : V, ℓ ∉ Set.range spine ∧ R.graph.Adj (spine ⟨0, hm⟩) ℓ
    · obtain ⟨ℓ, hℓ, hℓ_adj⟩ := h0
      obtain ⟨sp₁, hsp₁0, hsp₁s, hsp₁_adj, hsp₁_leaf⟩ :=
        hprepend m hm spine hsp_adj hleaf ℓ hℓ hℓ_adj
      refine ⟨m + 1, by omega, sp₁, hsp₁_adj, hsp₁_leaf, ?_, fun h1 ↦ by omega⟩
      intro i hi v₁ v₂ hv₁ hv₂ hadj₁ hadj₂
      refine Fin.cases ?_ (fun i' ↦ ?_) i hi hadj₁ hadj₂
      · intro _ hadj₁ _
        have h0eq : (0 : Fin (m + 1)) = ⟨0, by omega⟩ := rfl
        rw [h0eq, hsp₁0] at hadj₁
        have h1 := hleaf_unique_adj ℓ hℓ v₁ (spine ⟨0, hm⟩) hadj₁ hℓ_adj.symm
        exact absurd ⟨Fin.succ ⟨0, hm⟩, by rw [hsp₁s]; exact h1.symm⟩ hv₁
      · intro hi' hadj₁ hadj₂
        have ha_adj : R.graph.Adj (sp₁ i'.succ) (sp₁ i'.castSucc) :=
          (hsp₁_adj _ _).mpr (Or.inr (by simp))
        have hb_adj : R.graph.Adj (sp₁ i'.succ) (sp₁ ⟨i'.val + 2, by simp at hi'; omega⟩) :=
          (hsp₁_adj _ _).mpr (Or.inl (by simp))
        have hne_ab : sp₁ i'.castSucc ≠ sp₁ ⟨i'.val + 2, by simp at hi'; omega⟩ := by
          intro h; have := congrArg Fin.val (sp₁.injective h); simp at this
        exact hat_most_one_of_two _ _ _ hne_ab ha_adj hb_adj (Set.range sp₁)
          ⟨_, rfl⟩ ⟨_, rfl⟩ v₁ v₂ hv₁ hv₂ hadj₁ hadj₂
    · push Not at h0
      refine ⟨m, hm, spine, hsp_adj, hleaf, ?_, fun _ v hv ↦ h0 v hv⟩
      intro i hi v₁ v₂ hv₁ hv₂ hadj₁ hadj₂
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, hm⟩ := Fin.ext hi0
        subst this
        exact absurd hadj₁ (h0 v₁ hv₁)
      · have ha_adj : R.graph.Adj (spine i) (spine ⟨i.val - 1, by omega⟩) :=
          (hsp_adj _ _).mpr (Or.inr (by change i.val - 1 + 1 = i.val; omega))
        have hb_adj : R.graph.Adj (spine i) (spine ⟨i.val + 1, hi⟩) :=
          (hsp_adj _ _).mpr (Or.inl rfl)
        have hne_ab : spine ⟨i.val - 1, by omega⟩ ≠ spine ⟨i.val + 1, hi⟩ := by
          intro h; have h1 := congrArg Fin.val (spine.injective h)
          change i.val - 1 = i.val + 1 at h1; omega
        exact hat_most_one_of_two _ _ _ hne_ab ha_adj hb_adj (Set.range spine)
          ⟨_, rfl⟩ ⟨_, rfl⟩ v₁ v₂ hv₁ hv₂ hadj₁ hadj₂
  -- Step 2: reverse, extend the other endpoint (now index 0!), and we are done!
  obtain ⟨m₁, hm₁, sp₁, hsp₁_adj, hsp₁_leaf, hsp₁_uniq, hsp₁_one⟩ := hstep1
  obtain ⟨sp₂, hsp₂_eq, hsp₂_adj, hsp₂_leaf⟩ := hrev m₁ hm₁ sp₁ hsp₁_adj hsp₁_leaf
  by_cases h0 : ∃ ℓ : V, ℓ ∉ Set.range sp₂ ∧ R.graph.Adj (sp₂ ⟨0, hm₁⟩) ℓ
  · obtain ⟨ℓ, hℓ, hℓ_adj⟩ := h0
    obtain ⟨sp₃, hsp₃0, hsp₃s, hsp₃_adj, hsp₃_leaf⟩ :=
      hprepend m₁ hm₁ sp₂ hsp₂_adj hsp₂_leaf ℓ hℓ hℓ_adj
    refine ⟨m₁ + 1, by omega, sp₃, hsp₃_adj, hsp₃_leaf, ?_⟩
    intro i v₁ v₂ hv₁ hv₂ hadj₁ hadj₂
    refine Fin.cases ?_ (fun i' ↦ ?_) i hadj₁ hadj₂
    · intro hadj₁ _
      have h0eq : (0 : Fin (m₁ + 1)) = ⟨0, by omega⟩ := rfl
      rw [h0eq, hsp₃0] at hadj₁
      obtain ⟨w, _, hw⟩ := (hsp₂_leaf ℓ hℓ).1
      have h1 : v₁ = sp₂ ⟨0, hm₁⟩ := (hw _ hadj₁).trans (hw _ hℓ_adj.symm).symm
      exact absurd ⟨Fin.succ ⟨0, hm₁⟩, by rw [hsp₃s]; exact h1.symm⟩ hv₁
    · intro hadj₁ hadj₂
      by_cases hi_last : i'.val + 1 < m₁
      · -- Internal vertex in `sp₃`: has 2 spine neighbors (`i'.castSucc` and `i'.val + 2`).
        have ha_adj : R.graph.Adj (sp₃ i'.succ) (sp₃ i'.castSucc) :=
          (hsp₃_adj _ _).mpr (Or.inr (by simp))
        have hb_adj : R.graph.Adj (sp₃ i'.succ) (sp₃ ⟨i'.val + 2, by omega⟩) :=
          (hsp₃_adj _ _).mpr (Or.inl (by simp))
        have hne_ab : sp₃ i'.castSucc ≠ sp₃ ⟨i'.val + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val (sp₃.injective h); simp at this
        exact hat_most_one_of_two _ _ _ hne_ab ha_adj hb_adj (Set.range sp₃)
          ⟨_, rfl⟩ ⟨_, rfl⟩ v₁ v₂ hv₁ hv₂ hadj₁ hadj₂
      · -- Rightmost vertex `i'.val = m₁ - 1` of `sp₂` = leftmost vertex `0` of `sp₁`!
        have hv1_sp1 : v₁ ∉ Set.range sp₁ := fun ⟨j, hj⟩ ↦
          hv₁ ⟨j.rev.succ, by rw [hsp₃s, hsp₂_eq, Fin.rev_rev]; exact hj⟩
        have hv2_sp1 : v₂ ∉ Set.range sp₁ := fun ⟨j, hj⟩ ↦
          hv₂ ⟨j.rev.succ, by rw [hsp₃s, hsp₂_eq, Fin.rev_rev]; exact hj⟩
        rw [hsp₃s, hsp₂_eq] at hadj₁ hadj₂
        by_cases hm1_gt : 1 < m₁
        · have hrev_lt : i'.rev.val + 1 < m₁ := by simp [Fin.val_rev]; omega
          exact hsp₁_uniq i'.rev hrev_lt v₁ v₂ hv1_sp1 hv2_sp1 hadj₁ hadj₂
        · exfalso
          have hm1_eq : m₁ = 1 := by omega
          have hrev0 : i'.rev = ⟨0, hm₁⟩ := Fin.ext (by omega)
          rw [hrev0] at hadj₁
          exact hsp₁_one hm1_eq v₁ hv1_sp1 hadj₁
  · push Not at h0
    refine ⟨m₁, hm₁, sp₂, hsp₂_adj, hsp₂_leaf, ?_⟩
    intro i v₁ v₂ hv₁ hv₂ hadj₁ hadj₂
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, hm₁⟩ := Fin.ext hi0
      subst this
      exact absurd hadj₁ (h0 v₁ hv₁)
    · have hrev_lt : i.rev.val + 1 < m₁ := by simp [Fin.val_rev]; omega
      have hv1_sp1 : v₁ ∉ Set.range sp₁ := fun ⟨j, hj⟩ ↦
        hv₁ ⟨j.rev, by rw [hsp₂_eq, Fin.rev_rev]; exact hj⟩
      have hv2_sp1 : v₂ ∉ Set.range sp₁ := fun ⟨j, hj⟩ ↦
        hv₂ ⟨j.rev, by rw [hsp₂_eq, Fin.rev_rev]; exact hj⟩
      rw [hsp₂_eq] at hadj₁ hadj₂
      exact hsp₁_uniq i.rev hrev_lt v₁ v₂ hv1_sp1 hv2_sp1 hadj₁ hadj₂

/-- **Construction `construct:caterpillar` (`main.tex:797-801`)**: every finite caterpillar Reeb
graph with maximum degree at most `3` admits a crossing-free straight-line Reeb drawing. -/
theorem exists_planar_straightLine_drawing_of_isCaterpillar {V : Type*} [Finite V]
    (R : ReebGraph V) (hCat : IsCaterpillarGraph R.graph) (hdeg3 : ∀ v : V, R.deg v ≤ 3) :
    ∃ D : ReebDrawing R, D.IsStraightLine ∧ D.crossingCount = 0 := by
  classical
  obtain ⟨m, hm, spine, hsp_adj, hleaf, huniq_leg⟩ :=
    caterpillar_exists_maximal_spine R hCat hdeg3
  -- Map every vertex `v : V` to its spine index `idx v : Fin m`:
  -- if `v = spine i`, then `i`; if `v` is a leaf, the index of its unique spine neighbor.
  have hidx_ex : ∀ v : V, ∃ i : Fin m, v = spine i ∨ (v ∉ Set.range spine ∧
    R.graph.Adj v (spine i)) := by
    intro v
    by_cases hv : v ∈ Set.range spine
    · obtain ⟨i, hi⟩ := hv; exact ⟨i, Or.inl hi.symm⟩
    · obtain ⟨w, hw, _⟩ := (hleaf v hv).1
      obtain ⟨i, hi⟩ := (hleaf v hv).2 w hw
      exact ⟨i, Or.inr ⟨hv, hi ▸ hw⟩⟩
  choose idx hidx using hidx_ex
  have hidx_spine : ∀ i : Fin m, idx (spine i) = i := by
    intro i
    rcases hidx (spine i) with h | ⟨hnot, _⟩
    · exact spine.injective h.symm
    · exact absurd ⟨i, rfl⟩ hnot
  have hidx_leaf : ∀ v : V, v ∉ Set.range spine → R.graph.Adj v (spine (idx v)) := by
    intro v hv
    rcases hidx v with h | ⟨_, hadj⟩
    · exact absurd ⟨idx v, h.symm⟩ hv
    · exact hadj
  -- Place every vertex `v` at `xPos v = (idx v).val + 1`.
  let xPos : V → ℝ := fun v ↦ ((idx v).val : ℝ) + 1
  have hinj : Function.Injective (fun v ↦ (xPos v, R.height v)) := by
    intro u v h
    have hx : ((idx u).val : ℝ) + 1 = ((idx v).val : ℝ) + 1 := congrArg Prod.fst h
    have hy : R.height u = R.height v := congrArg Prod.snd h
    have hidx_eq : idx u = idx v :=
      Fin.ext (by exact_mod_cast (by linarith : ((idx u).val : ℝ) = (idx v).val))
    by_cases hu : u ∈ Set.range spine <;> by_cases hv : v ∈ Set.range spine
    · obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
      rw [hidx_spine, hidx_spine] at hidx_eq; rw [hidx_eq]
    · obtain ⟨i, rfl⟩ := hu
      rw [hidx_spine] at hidx_eq
      have hadj : R.graph.Adj v (spine i) := hidx_eq ▸ hidx_leaf v hv
      exact absurd hy (R.height_ne_of_adj hadj.symm)
    · obtain ⟨j, rfl⟩ := hv
      rw [hidx_spine] at hidx_eq
      have hadj : R.graph.Adj u (spine j) := hidx_eq.symm ▸ hidx_leaf u hu
      exact absurd hy (R.height_ne_of_adj hadj)
    · have hu_adj : R.graph.Adj (spine (idx u)) u := (hidx_leaf u hu).symm
      have hv_adj : R.graph.Adj (spine (idx u)) v := hidx_eq ▸ (hidx_leaf v hv).symm
      exact huniq_leg (idx u) u v hu hv hu_adj hv_adj
  -- Classify every edge `u ~ v`: either a spine edge (`idx u` and `idx v` consecutive) or a
  -- vertical
  -- leg edge (`idx u = idx v`, one on spine, one leaf).
  have hedge_class : ∀ {u v : V}, R.graph.Adj u v →
      ((idx u).val + 1 = (idx v).val ∨ (idx v).val + 1 = (idx u).val) ∨
      (idx u = idx v ∧
        ((u = spine (idx u) ∧ v ∉ Set.range spine) ∨ (v = spine (idx v) ∧
          u ∉ Set.range spine))) := by
    intro u v hadj
    by_cases hu : u ∈ Set.range spine <;> by_cases hv : v ∈ Set.range spine
    · obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
      left; rw [hidx_spine, hidx_spine]; exact (hsp_adj i j).mp hadj
    · obtain ⟨i, rfl⟩ := hu
      right
      obtain ⟨w, _, hw⟩ := (hleaf v hv).1
      have h1 : spine i = spine (idx v) :=
        (hw _ hadj.symm).trans (hw _ (hidx_leaf v hv)).symm
      have hi : i = idx v := spine.injective h1
      rw [hidx_spine]
      exact ⟨hi, Or.inl ⟨rfl, hv⟩⟩
    · obtain ⟨j, rfl⟩ := hv
      right
      obtain ⟨w, _, hw⟩ := (hleaf u hu).1
      have h1 : spine j = spine (idx u) :=
        (hw _ hadj).trans (hw _ (hidx_leaf u hu)).symm
      have hj : idx u = j := (spine.injective h1).symm
      rw [hidx_spine]
      exact ⟨hj, Or.inr ⟨rfl, hu⟩⟩
    · exfalso
      exact hv ((hleaf u hu).2 v hadj)
  have havoid : ∀ ⦃u v : V⦄ (_ : R.graph.Adj u v) (w : V),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) ≠ xPos w := by
    intro u v hadj w hlo hhi hEq
    rcases hedge_class hadj with (hstep | hstep) | ⟨hidx_eq, hleg⟩
    · have hxlt : xPos u < xPos v := by
        simp only [xPos]
        exact_mod_cast (Nat.add_lt_add_right (by omega : (idx u).val < (idx v).val) 1)
      have hb := linearInterp_mem_Ioo_of_lt hxlt (R.height_ne_of_adj hadj) hlo hhi
      rw [hEq] at hb
      simp only [xPos] at hb
      have h1 : (idx u).val < (idx w).val := by
        exact_mod_cast (by linarith : ((idx u).val : ℝ) < (idx w).val)
      have h2 : (idx w).val < (idx v).val := by
        exact_mod_cast (by linarith : ((idx w).val : ℝ) < (idx v).val)
      omega
    · have hxlt : xPos v < xPos u := by
        simp only [xPos]
        exact_mod_cast (Nat.add_lt_add_right (by omega : (idx v).val < (idx u).val) 1)
      rw [← linearInterp_symm (R.height_ne_of_adj hadj)] at hEq
      have hlo' : min (R.height v) (R.height u) < R.height w := by
        simpa [ReebGraph.lo_eq_min, min_comm] using hlo
      have hhi' : R.height w < max (R.height v) (R.height u) := by
        simpa [ReebGraph.hi_eq_max, max_comm] using hhi
      have hb := linearInterp_mem_Ioo_of_lt hxlt (R.height_ne_of_adj hadj).symm hlo' hhi'
      rw [hEq] at hb
      simp only [xPos] at hb
      have h1 : (idx v).val < (idx w).val := by
        exact_mod_cast (by linarith : ((idx v).val : ℝ) < (idx w).val)
      have h2 : (idx w).val < (idx u).val := by
        exact_mod_cast (by linarith : ((idx w).val : ℝ) < (idx u).val)
      omega
    · -- Vertical leg edge: `xPos u = xPos v = (idx u).val + 1`, so `idx w = idx u`.
      have hxu : xPos v = xPos u := by simp [xPos, hidx_eq]
      have hlin : linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) =
        xPos u := by
        simp [linearInterp_eq, hxu]
      rw [hlin] at hEq
      have hiw : idx w = idx u :=
        Fin.ext (by exact_mod_cast (by linarith [hEq] : ((idx w).val : ℝ) = (idx u).val))
      -- Only `spine (idx u)` and the unique leg can have `idx = idx u`, so `w = u ∨ w = v`.
      have hw_uv : w = u ∨ w = v := by
        by_cases hw : w ∈ Set.range spine
        · obtain ⟨k, rfl⟩ := hw
          rw [hidx_spine] at hiw
          rcases hleg with ⟨hu_eq, _⟩ | ⟨hv_eq, _⟩
          · left; rw [hu_eq, hiw]
          · right; rw [hv_eq, ← hidx_eq, hiw]
        · have hw_adj : R.graph.Adj (spine (idx u)) w := hiw ▸ (hidx_leaf w hw).symm
          rcases hleg with ⟨hu_eq, hv_not⟩ | ⟨hv_eq, hu_not⟩
          · right; exact huniq_leg (idx u) w v hw hv_not hw_adj (hu_eq ▸ hadj)
          · left; exact huniq_leg (idx u) w u hw hu_not hw_adj (hidx_eq ▸ hv_eq ▸ hadj.symm)
      rcases hw_uv with rfl | rfl
      · simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max] at hlo hhi
        rcases le_total (R.height w) (R.height v) with hle | hle
        · rw [min_eq_left hle] at hlo; linarith
        · rw [max_eq_left hle] at hhi; linarith
      · simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max] at hlo hhi
        rcases le_total (R.height u) (R.height w) with hle | hle
        · rw [max_eq_right hle] at hhi; linarith
        · rw [min_eq_right hle] at hlo; linarith
  let D := ReebDrawing.ofStraightLine R xPos hinj havoid
  refine ⟨D, ReebDrawing.ofStraightLine_isStraightLine R xPos hinj havoid, ?_⟩
  rw [ReebDrawing.crossingCount_eq_zero_iff]
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne y hlo₁ hhi₁ hlo₂ hhi₂ hx
  -- Helper: either an edge is vertical at integer `x = k + 1` (unique leg of `k`), or its interior
  -- lies strictly in `(k + 1, k + 2)` (spine edge `{spine k, spine (k+1)}`).
  have hedge_loc : ∀ {u v : V} (h : R.graph.Adj u v), R.lo u v < y → y < R.hi u v →
      (∃ k : ℕ, ∃ hk1 : k + 1 < m,
        s(u, v) = s(spine ⟨k, by omega⟩, spine ⟨k + 1, hk1⟩) ∧
        (k : ℝ) + 1 < D.xEdge h y ∧ D.xEdge h y < (k : ℝ) + 2) ∨
      (∃ k : Fin m, D.xEdge h y = (k.val : ℝ) + 1 ∧
        ((u = spine k ∧ v ∉ Set.range spine ∧ R.graph.Adj (spine k) v) ∨
         (v = spine k ∧ u ∉ Set.range spine ∧ R.graph.Adj (spine k) u))) := by
    intro u v h hlo hhi
    rcases hedge_class h with (hstep | hstep) | ⟨hidx_eq, hleg⟩
    · left
      have hu_sp : u ∈ Set.range spine := by
        by_contra hu
        obtain ⟨w, _, hw⟩ := (hleaf u hu).1
        have h1 : v = spine (idx u) := (hw _ h).trans (hw _ (hidx_leaf u hu)).symm
        have : idx v = idx u := by rw [h1, hidx_spine]
        omega
      have hv_sp : v ∈ Set.range spine := by
        by_contra hv
        obtain ⟨w, _, hw⟩ := (hleaf v hv).1
        have h1 : u = spine (idx v) := (hw _ h.symm).trans (hw _ (hidx_leaf v hv)).symm
        have : idx u = idx v := by rw [h1, hidx_spine]
        omega
      obtain ⟨iu, rfl⟩ := hu_sp; obtain ⟨iv, rfl⟩ := hv_sp
      rw [hidx_spine, hidx_spine] at hstep
      refine ⟨iu.val, by omega, ?_, ?_⟩
      · have h1 : (⟨iu.val + 1, by omega⟩ : Fin m) = iv := Fin.ext hstep
        rw [h1]
      · have hxlt : xPos (spine iu) < xPos (spine iv) := by
          simp only [xPos,
            hidx_spine]; exact_mod_cast (Nat.add_lt_add_right (by omega : iu.val < iv.val) 1)
        have hb := linearInterp_mem_Ioo_of_lt hxlt (R.height_ne_of_adj h) hlo hhi
        simp only [xPos, hidx_spine] at hb
        have hiv : (iv.val : ℝ) + 1 = (iu.val : ℝ) + 2 := by
          have : (iv.val : ℝ) = (iu.val : ℝ) + 1 := by exact_mod_cast hstep.symm
          linarith
        rw [hiv] at hb
        dsimp only [D]
        rw [ReebDrawing.ofStraightLine_xEdge]
        simp only [xPos, hidx_spine]
        rw [hiv]
        exact hb
    · left
      have hu_sp : u ∈ Set.range spine := by
        by_contra hu
        obtain ⟨w, _, hw⟩ := (hleaf u hu).1
        have h1 : v = spine (idx u) := (hw _ h).trans (hw _ (hidx_leaf u hu)).symm
        have : idx v = idx u := by rw [h1, hidx_spine]
        omega
      have hv_sp : v ∈ Set.range spine := by
        by_contra hv
        obtain ⟨w, _, hw⟩ := (hleaf v hv).1
        have h1 : u = spine (idx v) := (hw _ h.symm).trans (hw _ (hidx_leaf v hv)).symm
        have : idx u = idx v := by rw [h1, hidx_spine]
        omega
      obtain ⟨iu, rfl⟩ := hu_sp; obtain ⟨iv, rfl⟩ := hv_sp
      rw [hidx_spine, hidx_spine] at hstep
      refine ⟨iv.val, by omega, ?_, ?_⟩
      · have h1 : (⟨iv.val + 1, by omega⟩ : Fin m) = iu := Fin.ext hstep
        rw [h1, Sym2.eq_swap]
      · have hxlt : xPos (spine iv) < xPos (spine iu) := by
          simp only [xPos, hidx_spine]
          exact_mod_cast (Nat.add_lt_add_right (by omega : iv.val < iu.val) 1)
        have hlo' : min (R.height (spine iv)) (R.height (spine iu)) < y := by
          simpa [ReebGraph.lo_eq_min, min_comm] using hlo
        have hhi' : y < max (R.height (spine iv)) (R.height (spine iu)) := by
          simpa [ReebGraph.hi_eq_max, max_comm] using hhi
        have hb := linearInterp_mem_Ioo_of_lt hxlt (R.height_ne_of_adj h).symm hlo' hhi'
        rw [linearInterp_symm (R.height_ne_of_adj h)] at hb
        simp only [xPos, hidx_spine] at hb
        have hiu : (iu.val : ℝ) + 1 = (iv.val : ℝ) + 2 := by
          have : (iu.val : ℝ) = (iv.val : ℝ) + 1 := by exact_mod_cast hstep.symm
          linarith
        rw [hiu] at hb
        dsimp only [D]
        rw [ReebDrawing.ofStraightLine_xEdge]
        simp only [xPos, hidx_spine]
        rw [hiu]
        exact hb
    · right
      refine ⟨idx u, ?_, ?_⟩
      · have hxu : xPos v = xPos u := by simp [xPos, hidx_eq]
        simp [D, linearInterp_eq, hxu, xPos]
      · rcases hleg with ⟨hu_eq, hv_not⟩ | ⟨hv_eq, hu_not⟩
        · exact Or.inl ⟨hu_eq, hv_not, hu_eq ▸ h⟩
        · exact Or.inr ⟨hidx_eq ▸ hv_eq, hu_not, hidx_eq ▸ hv_eq ▸ h.symm⟩
  rcases hedge_loc h₁ hlo₁ hhi₁ with ⟨k₁, hk₁, hs₁, hl₁, hr₁⟩ | ⟨k₁, hx₁, hleg₁⟩ <;>
    rcases hedge_loc h₂ hlo₂ hhi₂ with ⟨k₂, hk₂, hs₂, hl₂, hr₂⟩ | ⟨k₂, hx₂, hleg₂⟩
  · rw [hx] at hl₁ hr₁
    have hk_eq : k₁ = k₂ := by
      have h1 : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
      have h2 : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
      omega
    subst hk_eq
    exact hne (hs₁.trans hs₂.symm)
  · rw [hx, hx₂] at hl₁ hr₁
    have h1 : k₁ < k₂.val := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂.val : ℝ))
    have h2 : k₂.val < k₁ + 1 := by exact_mod_cast (by linarith : (k₂.val : ℝ) < (k₁ : ℝ) + 1)
    omega
  · rw [← hx, hx₁] at hl₂ hr₂
    have h1 : k₂ < k₁.val := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁.val : ℝ))
    have h2 : k₁.val < k₂ + 1 := by exact_mod_cast (by linarith : (k₁.val : ℝ) < (k₂ : ℝ) + 1)
    omega
  · rw [hx₁, hx₂] at hx
    have hk_eq : k₁ = k₂ := Fin.ext (by exact_mod_cast (by linarith : (k₁.val : ℝ) = (k₂.val : ℝ)))
    subst hk_eq
    rcases hleg₁ with ⟨rfl, hv₁, hadj₁⟩ | ⟨rfl, hu₁, hadj₁⟩ <;>
      rcases hleg₂ with ⟨rfl, hv₂, hadj₂⟩ | ⟨rfl, hu₂, hadj₂⟩
    · rw [huniq_leg k₁ v₁ v₂ hv₁ hv₂ hadj₁ hadj₂] at hne; exact hne rfl
    · rw [huniq_leg k₁ v₁ u₂ hv₁ hu₂ hadj₁ hadj₂, Sym2.eq_swap] at hne; exact hne rfl
    · rw [huniq_leg k₁ u₁ v₂ hu₁ hv₂ hadj₁ hadj₂, Sym2.eq_swap] at hne; exact hne rfl
    · rw [huniq_leg k₁ u₁ u₂ hu₁ hu₂ hadj₁ hadj₂] at hne; exact hne rfl

/-- Specialization of `construct:caterpillar` to generic caterpillar Reeb graphs
(`main.tex:812-815`). -/
theorem exists_planar_straightLine_drawing_of_generic_caterpillar {V : Type*} [Finite V]
    (R : ReebGraph V) (hGen : R.IsGeneric) (hCat : IsCaterpillarGraph R.graph) :
    ∃ D : ReebDrawing R, D.IsStraightLine ∧ D.crossingCount = 0 :=
  exists_planar_straightLine_drawing_of_isCaterpillar R hCat fun v ↦ by
    rcases hGen.deg_eq_one_or_three v with h1 | h3 <;> omega

/-- Every finite caterpillar Reeb graph of maximum degree `≤ 3` has crossing number `0`. -/
theorem crossingNumber_eq_zero_of_isCaterpillar {V : Type*} [Finite V]
    (R : ReebGraph V) (hCat : IsCaterpillarGraph R.graph) (hdeg3 : ∀ v : V, R.deg v ≤ 3) :
    R.crossingNumber = 0 := by
  obtain ⟨D, _, h0⟩ := exists_planar_straightLine_drawing_of_isCaterpillar R hCat hdeg3
  exact le_antisymm (h0 ▸ R.crossingNumber_le D) bot_le

/-- Non-vacuity witness: a 3-vertex path Reeb graph `P_3` with heights `0, 2, 1`. -/
theorem exists_nondegenerate_path_reebGraph :
    ∃ (R : ReebGraph (Fin 3)), IsPathGraph R.graph ∧ R.crossingNumber = 0 := by
  let R : ReebGraph (Fin 3) :=
    { graph :=
        { Adj := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun _ h ↦ by omega⟩ }
      height := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1
      height_ne_of_adj := by
        intro u v h
        fin_cases u <;> fin_cases v <;> simp at h ⊢ }
  have hP : IsPathGraph R.graph := ⟨3, Equiv.refl _, fun _ _ ↦ Iff.rfl⟩
  exact ⟨R, hP, crossingNumber_eq_zero_of_isPath R hP⟩

/-- Non-vacuity witness: the generic 4-vertex star caterpillar `K_{1,3}` with distinct heights
`![1, 0, 2, 3]` (center `0` has `downDeg = 1, upDeg = 2`, 3 legs at a 1-vertex spine). -/
theorem exists_nondegenerate_caterpillar_reebGraph :
    ∃ (R : ReebGraph (Fin 4)), R.IsGeneric ∧ IsCaterpillarGraph R.graph ∧ R.crossingNumber = 0 := by
  let R : ReebGraph (Fin 4) :=
    { graph :=
        { Adj := fun i j ↦ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
      height := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
      height_ne_of_adj := by
        intro u v h
        fin_cases u <;> fin_cases v <;> simp at h ⊢ }
  have hCat : IsCaterpillarGraph R.graph := by
    refine ⟨1, by omega, ⟨fun _ ↦ 0, fun i j _ ↦ Fin.ext (by omega)⟩, ?_, ?_⟩
    · intro i j
      change R.graph.Adj 0 0 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
      simp [R]
    · intro v hv
      have hv0 : v ≠ 0 := fun h ↦ hv ⟨0, h.symm⟩
      refine ⟨⟨0, Or.inr ⟨rfl, hv0⟩, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩
      · rcases hw with ⟨h1, _⟩ | ⟨rfl, _⟩
        · exact absurd h1 hv0
        · rfl
      · rcases hw with ⟨h1, _⟩ | ⟨rfl, _⟩
        · exact absurd h1 hv0
        · exact ⟨0, rfl⟩
  have hGen : R.IsGeneric := by
    rw [ReebGraph.isGeneric_iff]
    refine ⟨?_, ?_, fun v ↦ ⟨?_, ?_⟩⟩
    · intro u v h
      fin_cases u <;> fin_cases v <;> simp [R] at h ⊢
    · intro v
      fin_cases v
      · right
        have hset : R.graph.neighborSet 0 = ({1, 2, 3} : Finset (Fin 4)) := by
          ext w; fin_cases w <;> simp [SimpleGraph.mem_neighborSet, R]
        change R.deg 0 = 3
        rw [R.deg_eq_ncard, hset, Set.ncard_coe_finset]; decide
      · left
        have hset : R.graph.neighborSet 1 = {0} := by
          ext w; fin_cases w <;> simp [SimpleGraph.mem_neighborSet, R]
        change R.deg 1 = 1
        rw [R.deg_eq_ncard, hset]; simp
      · left
        have hset : R.graph.neighborSet 2 = {0} := by
          ext w; fin_cases w <;> simp [SimpleGraph.mem_neighborSet, R]
        change R.deg 2 = 1
        rw [R.deg_eq_ncard, hset]; simp
      · left
        have hset : R.graph.neighborSet 3 = {0} := by
          ext w; fin_cases w <;> simp [SimpleGraph.mem_neighborSet, R]
        change R.deg 3 = 1
        rw [R.deg_eq_ncard, hset]; simp
    · fin_cases v
      · have hset : R.downNeighbors 0 = {1} := by
          ext w; fin_cases w <;> simp [ReebGraph.mem_downNeighbors_iff, R]
        change R.downDeg 0 ≤ 2
        rw [R.downDeg_eq_ncard, hset]; simp
      · have hset : R.downNeighbors 1 = ∅ := by
          ext w; fin_cases w <;> simp [ReebGraph.mem_downNeighbors_iff, R]
        change R.downDeg 1 ≤ 2
        rw [R.downDeg_eq_ncard, hset]; simp
      · have hset : R.downNeighbors 2 = {0} := by
          ext w; fin_cases w <;> simp [ReebGraph.mem_downNeighbors_iff, R]
        change R.downDeg 2 ≤ 2
        rw [R.downDeg_eq_ncard, hset]; simp
      · have hset : R.downNeighbors 3 = {0} := by
          ext w; fin_cases w <;> simp [ReebGraph.mem_downNeighbors_iff, R]
        change R.downDeg 3 ≤ 2
        rw [R.downDeg_eq_ncard, hset]; simp
    · fin_cases v
      · have hset : R.upNeighbors 0 = {2, 3} := by
          ext w; fin_cases w <;> simp [ReebGraph.mem_upNeighbors_iff, R]
        change R.upDeg 0 ≤ 2
        rw [R.upDeg_eq_ncard, hset, Set.ncard_pair (by decide)]
      · have hset : R.upNeighbors 1 = {0} := by
          ext w; fin_cases w <;> simp [ReebGraph.mem_upNeighbors_iff, R]
        change R.upDeg 1 ≤ 2
        rw [R.upDeg_eq_ncard, hset]; simp
      · have hset : R.upNeighbors 2 = ∅ := by
          ext w; fin_cases w <;> simp [ReebGraph.mem_upNeighbors_iff, R]
        change R.upDeg 2 ≤ 2
        rw [R.upDeg_eq_ncard, hset]; simp
      · have hset : R.upNeighbors 3 = ∅ := by
          ext w; fin_cases w <;> simp [ReebGraph.mem_upNeighbors_iff, R]
        change R.upDeg 3 ≤ 2
        rw [R.upDeg_eq_ncard, hset]; simp
  exact ⟨R, hGen, hCat, crossingNumber_eq_zero_of_isCaterpillar R hCat (fun v ↦ by
    rcases hGen.deg_eq_one_or_three v with h1 | h3 <;> omega)⟩

end

end Papers.arxiv_2504_21329
