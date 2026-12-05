module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Level Planarity Characterization, Sequential Order Merging, and `SF-HV-SEG` Equivalence

This module formalizes:
* `levelPlanar_iff_consistent_orders` (`lem:levelPlanarEmbedding`, `main.tex:426-430`, citing
  `rsb-asf-01`), characterizing proper level planarity by per-level linear orders without edge
  inversions, together with its constrained variant `tLevelYes_iff_consistent_orders`.
* `exists_global_order_of_consistent_seq`: constructive extension of pairwise-consistent local
  linear orders on subsets with consecutive appearance to a global linear order.
* `hvSegYes_iff_exists_linearOrder`: exact combinatorial characterization of `SF-HV-SEG`
  yes-instances in terms of a linear order of vertical segments making intersecting segments
  consecutive among active segments on every horizontal layer.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Helper Lemmas on Linear Orders and Ranks -/

/-- Position (rank) of an element in `linearOrderToList σ`. -/
noncomputable def orderRank {α : Type*} [Fintype α] [DecidableEq α] (σ : LinearOrder α)
    (x : α) : ℕ :=
  (linearOrderToList σ).idxOf x

/-- Every element has `orderRank σ x < Fintype.card α`. -/
theorem orderRank_lt_card {α : Type*} [Fintype α] [DecidableEq α] (σ : LinearOrder α) (x : α) :
    orderRank σ x < Fintype.card α := by
  have hlt : (linearOrderToList σ).idxOf x < (linearOrderToList σ).length :=
    List.idxOf_lt_length_of_mem (mem_linearOrderToList σ x)
  rw [length_linearOrderToList σ] at hlt
  exact hlt

/-- `orderRank σ` strictly reflects `σ.le`. -/
theorem orderRank_le_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : LinearOrder α)
    (x y : α) : orderRank σ x ≤ orderRank σ y ↔ σ.le x y := by
  have hx : (linearOrderToList σ).idxOf x < (linearOrderToList σ).length :=
    List.idxOf_lt_length_of_mem (mem_linearOrderToList σ x)
  have hy : (linearOrderToList σ).idxOf y < (linearOrderToList σ).length :=
    List.idxOf_lt_length_of_mem (mem_linearOrderToList σ y)
  have h := linearOrderToList_getElem_le_iff σ hx hy
  rw [List.getElem_idxOf hx, List.getElem_idxOf hy] at h
  exact h.symm

/-- `orderRank σ` strictly reflects `σ.lt`. -/
theorem orderRank_lt_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : LinearOrder α)
    (x y : α) : orderRank σ x < orderRank σ y ↔ σ.lt x y := by
  let _ : LinearOrder α := σ
  constructor
  · intro h
    by_contra hnot
    have hle : y ≤ x := not_lt.mp hnot
    have hr := (orderRank_le_iff σ y x).mpr hle
    omega
  · intro h
    have hle : orderRank σ x ≤ orderRank σ y := (orderRank_le_iff σ x y).mpr (le_of_lt h)
    have hne : orderRank σ x ≠ orderRank σ y := by
      intro heq
      have hge : y ≤ x := (orderRank_le_iff σ y x).mp (le_of_eq heq.symm)
      exact not_lt_of_ge hge h
    omega

/-- `orderRank σ` is injective. -/
theorem orderRank_injective {α : Type*} [Fintype α] [DecidableEq α] (σ : LinearOrder α) :
    Function.Injective (orderRank σ) := by
  intro x y hxy
  exact σ.le_antisymm _ _ ((orderRank_le_iff σ x y).mp (le_of_eq hxy))
    ((orderRank_le_iff σ y x).mp (le_of_eq hxy.symm))

/-! ### Lemma `lem:levelPlanarEmbedding` (`main.tex:426-430`) -/

/-- A family of per-level linear orders `σ` on `ℓ⁻¹(i)` is consistent with a level graph `G` if
disjoint edges between adjacent levels `i` and `i + 1` have their endpoints ordered identically
(`main.tex:428-429`). -/
def ConsistentLevelOrders {V : Type*} (G : LevelGraph V)
    (σ : (i : Fin G.numLevels) → LinearOrder {v : V // G.level v = i.val}) : Prop :=
  ∀ (i : Fin G.numLevels) (hi : i.val + 1 < G.numLevels)
    (a u : {v : V // G.level v = i.val}) (b v : {v : V // G.level v = i.val + 1}),
    G.graph.Adj a.1 b.1 → G.graph.Adj u.1 v.1 → a ≠ u → b ≠ v →
    ((σ i).lt a u ↔ (σ ⟨i.val + 1, hi⟩).lt b v)

/-- Characterization of `ConsistentLevelOrders`. -/
theorem consistentLevelOrders_iff {V : Type*} (G : LevelGraph V)
    (σ : (i : Fin G.numLevels) → LinearOrder {v : V // G.level v = i.val}) :
    ConsistentLevelOrders G σ ↔
      ∀ (i : Fin G.numLevels) (hi : i.val + 1 < G.numLevels)
        (a u : {v : V // G.level v = i.val}) (b v : {v : V // G.level v = i.val + 1}),
        G.graph.Adj a.1 b.1 → G.graph.Adj u.1 v.1 → a ≠ u → b ≠ v →
        ((σ i).lt a u ↔ (σ ⟨i.val + 1, hi⟩).lt b v) := by rfl

/-- A family of per-level linear orders satisfies the consecutivity constraints of a
`TLevelInstance` if every constraint set `A ∈ I.constraints i` is consecutive in `σ i`. -/
def LevelOrdersSatisfyConstraints {V : Type*} [Fintype V] (I : TLevelInstance V)
    (σ : (i : Fin I.lg.numLevels) → LinearOrder {v : V // I.lg.level v = i.val}) : Prop :=
  ∀ (i : Fin I.lg.numLevels), ∀ A ∈ I.constraints i,
    ∀ (x y z : {v : V // I.lg.level v = i.val}),
      x.1 ∈ A → y.1 ∈ A → (σ i).le x z → (σ i).le z y → z.1 ∈ A

/-- Characterization of `LevelOrdersSatisfyConstraints`. -/
theorem levelOrdersSatisfyConstraints_iff {V : Type*} [Fintype V] (I : TLevelInstance V)
    (σ : (i : Fin I.lg.numLevels) → LinearOrder {v : V // I.lg.level v = i.val}) :
    LevelOrdersSatisfyConstraints I σ ↔
      ∀ (i : Fin I.lg.numLevels), ∀ A ∈ I.constraints i,
        ∀ (x y z : {v : V // I.lg.level v = i.val}),
          x.1 ∈ A → y.1 ∈ A → (σ i).le x z → (σ i).le z y → z.1 ∈ A := by rfl

/-- Injectivity of `D.xCoord` restricted to level `i`. -/
private theorem drawing_xCoord_inj {V : Type*} {G : LevelGraph V} (D : LevelPlanarDrawing G)
    (i : Fin G.numLevels) :
    Function.Injective (fun x : {v : V // G.level v = i.val} ↦ D.xCoord x.1) :=
  fun x y hxy ↦ Subtype.ext (D.x_inj_on_level x.1 y.1 (x.2.trans y.2.symm) hxy)

/-- From a `LevelPlanarDrawing`, extract per-level linear orders ordered by `xCoord`. -/
@[instance_reducible]
private noncomputable def drawingLevelOrder {V : Type*} {G : LevelGraph V}
    (D : LevelPlanarDrawing G) (i : Fin G.numLevels) :
    LinearOrder {v : V // G.level v = i.val} :=
  linearOrderOfInj (fun x : {v : V // G.level v = i.val} ↦ D.xCoord x.1) (drawing_xCoord_inj D i)

/-- `≤` in `drawingLevelOrder D i` agrees with `D.xCoord`. -/
private theorem drawingLevelOrder_le_iff {V : Type*} {G : LevelGraph V}
    (D : LevelPlanarDrawing G) (i : Fin G.numLevels) (x y : {v : V // G.level v = i.val}) :
    (drawingLevelOrder D i).le x y ↔ D.xCoord x.1 ≤ D.xCoord y.1 :=
  linearOrderOfInj_le_iff (drawing_xCoord_inj D i) x y

/-- `<` in `drawingLevelOrder D i` agrees with `D.xCoord`. -/
private theorem drawingLevelOrder_lt_iff {V : Type*} {G : LevelGraph V}
    (D : LevelPlanarDrawing G) (i : Fin G.numLevels) (x y : {v : V // G.level v = i.val}) :
    (drawingLevelOrder D i).lt x y ↔ D.xCoord x.1 < D.xCoord y.1 :=
  linearOrderOfInj_lt_iff (drawing_xCoord_inj D i) x y

/-- The level orders extracted from a `LevelPlanarDrawing` satisfy `ConsistentLevelOrders`. -/
private theorem consistentLevelOrders_of_drawing {V : Type*} {G : LevelGraph V}
    (D : LevelPlanarDrawing G) :
    ConsistentLevelOrders G (drawingLevelOrder D) := by
  intro i hi a u b v hab huv hau hbv
  have hba : G.level b.1 = G.level a.1 + 1 := by rw [b.2, a.2]
  have hvu : G.level v.1 = G.level u.1 + 1 := by rw [v.2, u.2]
  have hlt1 : G.level a.1 < G.level b.1 := by omega
  have hlt2 : G.level u.1 < G.level v.1 := by omega
  have hlv : G.level a.1 = G.level u.1 := a.2.trans u.2.symm
  have hlv_b : G.level b.1 = G.level v.1 := b.2.trans v.2.symm
  have hau' : a.1 ≠ u.1 := fun h ↦ hau (Subtype.ext h)
  have hbv' : b.1 ≠ v.1 := fun h ↦ hbv (Subtype.ext h)
  have hav' : a.1 ≠ v.1 := fun h ↦ by rw [h] at hlt1; omega
  have hbu' : b.1 ≠ u.1 := fun h ↦ by rw [h] at hlt1; omega
  have hcast_u : (G.level u.1 : ℝ) = (G.level a.1 : ℝ) := by exact_mod_cast hlv.symm
  have hcast_v : (G.level v.1 : ℝ) = (G.level b.1 : ℝ) := by exact_mod_cast hlv_b.symm
  have hcont_uv : ContinuousOn (D.curve u.1 v.1 huv hlt2)
      (Set.Icc (G.level a.1 : ℝ) (G.level b.1 : ℝ)) := by
    rw [← hcast_u, ← hcast_v]; exact D.curve_continuous u.1 v.1 huv hlt2
  have hcont : ContinuousOn
      (fun y ↦ D.curve u.1 v.1 huv hlt2 y - D.curve a.1 b.1 hab hlt1 y)
      (Set.Icc (G.level a.1 : ℝ) (G.level b.1 : ℝ)) :=
    hcont_uv.sub (D.curve_continuous a.1 b.1 hab hlt1)
  have hne : ∀ y ∈ Set.Icc (G.level a.1 : ℝ) (G.level b.1 : ℝ),
      D.curve u.1 v.1 huv hlt2 y - D.curve a.1 b.1 hab hlt1 y ≠ 0 := by
    intro y hy heq
    have hy2 : y ∈ Set.Icc (G.level u.1 : ℝ) (G.level v.1 : ℝ) := by
      rwa [hcast_u, hcast_v]
    exact D.disjoint_no_cross a.1 b.1 u.1 v.1 hab huv hlt1 hlt2 hau' hav' hbu' hbv' y hy hy2
      (sub_eq_zero.mp heq).symm
  have h0 : D.curve u.1 v.1 huv hlt2 (G.level a.1 : ℝ) -
      D.curve a.1 b.1 hab hlt1 (G.level a.1 : ℝ) = D.xCoord u.1 - D.xCoord a.1 := by
    rw [← hcast_u, D.curve_start, hcast_u, D.curve_start]
  have h1 : D.curve u.1 v.1 huv hlt2 (G.level b.1 : ℝ) -
      D.curve a.1 b.1 hab hlt1 (G.level b.1 : ℝ) = D.xCoord v.1 - D.xCoord b.1 := by
    rw [← hcast_v, D.curve_end, hcast_v, D.curve_end]
  have hle_ab : (G.level a.1 : ℝ) ≤ (G.level b.1 : ℝ) := by exact_mod_cast le_of_lt hlt1
  rw [drawingLevelOrder_lt_iff D i a u, drawingLevelOrder_lt_iff D ⟨i.val + 1, hi⟩ b v]
  constructor
  · intro hlt
    by_contra hnot
    have hxbv_ne : D.xCoord b.1 ≠ D.xCoord v.1 := fun heq ↦
      hbv' (D.x_inj_on_level b.1 v.1 hlv_b heq)
    have hlt2' : D.xCoord v.1 < D.xCoord b.1 := lt_of_le_of_ne (not_lt.mp hnot) hxbv_ne.symm
    have hmem : (0 : ℝ) ∈ Set.Icc
        (D.curve u.1 v.1 huv hlt2 (G.level b.1 : ℝ) -
          D.curve a.1 b.1 hab hlt1 (G.level b.1 : ℝ))
        (D.curve u.1 v.1 huv hlt2 (G.level a.1 : ℝ) -
          D.curve a.1 b.1 hab hlt1 (G.level a.1 : ℝ)) := by
      rw [h0, h1]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hle_ab hcont hmem
    exact hne y hy hyz
  · intro hlt
    by_contra hnot
    have hxau_ne : D.xCoord a.1 ≠ D.xCoord u.1 := fun heq ↦
      hau' (D.x_inj_on_level a.1 u.1 hlv heq)
    have hlt2' : D.xCoord u.1 < D.xCoord a.1 := lt_of_le_of_ne (not_lt.mp hnot) hxau_ne.symm
    have hmem : (0 : ℝ) ∈ Set.Icc
        (D.curve u.1 v.1 huv hlt2 (G.level a.1 : ℝ) -
          D.curve a.1 b.1 hab hlt1 (G.level a.1 : ℝ))
        (D.curve u.1 v.1 huv hlt2 (G.level b.1 : ℝ) -
          D.curve a.1 b.1 hab hlt1 (G.level b.1 : ℝ)) := by
      rw [h0, h1]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc hle_ab hcont hmem
    exact hne y hy hyz

/-- From consistent per-level linear orders `σ` on a proper level graph `G`, build a straight-line
`LevelPlanarDrawing` whose horizontal vertex order on each level `i` matches `σ i`. -/
private noncomputable def drawingOfConsistentOrders {V : Type*} [Fintype V] (G : LevelGraph V)
    (hprop : G.IsProper)
    (σ : (i : Fin G.numLevels) → LinearOrder {v : V // G.level v = i.val})
    (hcons : ConsistentLevelOrders G σ) : LevelPlanarDrawing G := by
  classical
  let xC : V → ℝ := fun v ↦
    (orderRank (σ ⟨G.level v, G.level_lt v⟩) ⟨v, rfl⟩ : ℝ)
  have hrank_eq : ∀ (i : Fin G.numLevels) (x : {v : V // G.level v = i.val}),
      orderRank (σ ⟨G.level x.1, G.level_lt x.1⟩) ⟨x.1, rfl⟩ = orderRank (σ i) x := by
    intro i x
    cases x with | mk xv hx => cases i with | mk iv hi => cases hx; rfl
  have hx_le : ∀ (i : Fin G.numLevels) (x y : {v : V // G.level v = i.val}),
      xC x.1 ≤ xC y.1 ↔ (σ i).le x y := by
    intro i x y
    change (orderRank (σ ⟨G.level x.1, G.level_lt x.1⟩) ⟨x.1, rfl⟩ : ℝ) ≤
      (orderRank (σ ⟨G.level y.1, G.level_lt y.1⟩) ⟨y.1, rfl⟩ : ℝ) ↔ (σ i).le x y
    rw [hrank_eq i x, hrank_eq i y, Nat.cast_le, orderRank_le_iff]
  have hx_lt : ∀ (i : Fin G.numLevels) (x y : {v : V // G.level v = i.val}),
      xC x.1 < xC y.1 ↔ (σ i).lt x y := by
    intro i x y
    change (orderRank (σ ⟨G.level x.1, G.level_lt x.1⟩) ⟨x.1, rfl⟩ : ℝ) <
      (orderRank (σ ⟨G.level y.1, G.level_lt y.1⟩) ⟨y.1, rfl⟩ : ℝ) ↔ (σ i).lt x y
    rw [hrank_eq i x, hrank_eq i y, Nat.cast_lt, orderRank_lt_iff]
  have hx_inj : ∀ u v, G.level u = G.level v → xC u = xC v → u = v := by
    intro u v hlv heq
    let i : Fin G.numLevels := ⟨G.level u, G.level_lt u⟩
    have hle1 : (σ i).le ⟨u, rfl⟩ ⟨v, hlv.symm⟩ :=
      (hx_le i ⟨u, rfl⟩ ⟨v, hlv.symm⟩).mp (le_of_eq heq)
    have hle2 : (σ i).le ⟨v, hlv.symm⟩ ⟨u, rfl⟩ :=
      (hx_le i ⟨v, hlv.symm⟩ ⟨u, rfl⟩).mp (le_of_eq heq.symm)
    exact congrArg Subtype.val ((σ i).le_antisymm _ _ hle1 hle2)
  have hstep : ∀ u v, G.graph.Adj u v → G.level u < G.level v → G.level v = G.level u + 1 := by
    intro u v huv hlt
    rcases (LevelGraph.isProper_iff G).mp hprop u v huv with h | h <;> omega
  have hdisj_same : ∀ a b u v (hab : G.graph.Adj a b) (huv : G.graph.Adj u v)
      (hba : G.level b = G.level a + 1) (hvu : G.level v = G.level u + 1),
      G.level a = G.level u → a ≠ u → b ≠ v →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * xC a + t * xC b ≠ (1 - t) * xC u + t * xC v := by
    intro a b u v hab huv hba hvu hlv hau hbv t ht
    let i : Fin G.numLevels := ⟨G.level a, G.level_lt a⟩
    have hi1 : i.val + 1 < G.numLevels := by
      have hb_lt := G.level_lt b
      dsimp only [i]
      omega
    let a' : {w : V // G.level w = i.val} := ⟨a, rfl⟩
    let u' : {w : V // G.level w = i.val} := ⟨u, hlv.symm⟩
    let b' : {w : V // G.level w = i.val + 1} := ⟨b, hba⟩
    let v' : {w : V // G.level w = i.val + 1} := ⟨v, by dsimp only [i]; omega⟩
    have hau' : a' ≠ u' := fun h ↦ hau (congrArg Subtype.val h)
    have hbv' : b' ≠ v' := fun h ↦ hbv (congrArg Subtype.val h)
    have hiff := hcons i hi1 a' u' b' v' hab huv hau' hbv'
    let _ : LinearOrder {w : V // G.level w = i.val} := σ i
    rcases lt_trichotomy a' u' with hlt | heq | hgt
    · have hlt1 : xC a < xC u := (hx_lt i a' u').mpr hlt
      have hlt2 : xC b < xC v := (hx_lt ⟨i.val + 1, hi1⟩ b' v').mpr (hiff.mp hlt)
      intro hceq
      have h0 : 0 ≤ t := ht.1
      have h1 : t ≤ 1 := ht.2
      rcases eq_or_lt_of_le h0 with rfl | htpos
      · linarith
      · nlinarith
    · exact False.elim (hau' heq)
    · have hgt1 : xC u < xC a := (hx_lt i u' a').mpr hgt
      have hgt2 : xC v < xC b := by
        have hiff' := hcons i hi1 u' a' v' b' huv hab hau'.symm hbv'.symm
        exact (hx_lt ⟨i.val + 1, hi1⟩ v' b').mpr (hiff'.mp hgt)
      intro hceq
      have h0 : 0 ≤ t := ht.1
      have h1 : t ≤ 1 := ht.2
      rcases eq_or_lt_of_le h0 with rfl | htpos
      · linarith
      · nlinarith
  exact {
    xCoord := xC
    x_inj_on_level := hx_inj
    adj_level_ne := fun u v huv ↦ by
      rcases (LevelGraph.isProper_iff G).mp hprop u v huv with h | h <;> omega
    curve := fun u v _ _ y ↦
      (1 - (y - (G.level u : ℝ))) * xC u + (y - (G.level u : ℝ)) * xC v
    curve_continuous := fun u v _ _ ↦ by
      have hc : Continuous
          (fun y : ℝ ↦ (1 - (y - (G.level u : ℝ))) * xC u + (y - (G.level u : ℝ)) * xC v) := by
        fun_prop
      exact hc.continuousOn
    curve_start := fun u v _ _ ↦ by ring
    curve_end := fun u v huv hlt ↦ by
      have h1 : (G.level v : ℝ) = (G.level u : ℝ) + 1 := by exact_mod_cast hstep u v huv hlt
      rw [h1]; ring
    curve_avoids_vert := fun u v huv hlt w h1 h2 ↦ by
      have hs := hstep u v huv hlt; omega
    disjoint_no_cross := fun a b u v hab huv hlt1 hlt2 hau hav hbu hbv y hy1 hy2 ↦ by
      have hba := hstep a b hab hlt1
      have hvu := hstep u v huv hlt2
      have hbaR : (G.level b : ℝ) = (G.level a : ℝ) + 1 := by exact_mod_cast hba
      have hvuR : (G.level v : ℝ) = (G.level u : ℝ) + 1 := by exact_mod_cast hvu
      by_cases hlv : G.level a = G.level u
      · have hlvR : (G.level a : ℝ) = (G.level u : ℝ) := by exact_mod_cast hlv
        rw [← hlvR]
        exact hdisj_same a b u v hab huv hba hvu hlv hau hbv (y - (G.level a : ℝ))
          ⟨by linarith [hy1.1], by linarith [hy1.2, hbaR]⟩
      · by_cases hbu_lv : G.level a + 1 = G.level u
        · have hbuR : (G.level u : ℝ) = (G.level a : ℝ) + 1 := by exact_mod_cast hbu_lv.symm
          have hy_eq : y = (G.level u : ℝ) := le_antisymm (by linarith [hy1.2, hbaR, hbuR]) hy2.1
          rw [hy_eq, hbuR]
          have heq1 : (1 - ((G.level a : ℝ) + 1 - (G.level a : ℝ))) * xC a +
              ((G.level a : ℝ) + 1 - (G.level a : ℝ)) * xC b = xC b := by ring
          have heq2 : (1 - ((G.level a : ℝ) + 1 - ((G.level a : ℝ) + 1))) * xC u +
              ((G.level a : ℝ) + 1 - ((G.level a : ℝ) + 1)) * xC v = xC u := by ring
          rw [heq1, heq2]
          exact fun h ↦ hbu (hx_inj b u (by omega) h)
        · by_cases hav_lv : G.level u + 1 = G.level a
          · have havR : (G.level a : ℝ) = (G.level u : ℝ) + 1 := by exact_mod_cast hav_lv.symm
            have hy_eq : y = (G.level a : ℝ) := le_antisymm (by linarith [hy2.2, hvuR, havR]) hy1.1
            rw [hy_eq, havR]
            have heq1 : (1 - ((G.level u : ℝ) + 1 - ((G.level u : ℝ) + 1))) * xC a +
                ((G.level u : ℝ) + 1 - ((G.level u : ℝ) + 1)) * xC b = xC a := by ring
            have heq2 : (1 - ((G.level u : ℝ) + 1 - (G.level u : ℝ))) * xC u +
                ((G.level u : ℝ) + 1 - (G.level u : ℝ)) * xC v = xC v := by ring
            rw [heq1, heq2]
            exact fun h ↦ hav (hx_inj a v (by omega) h)
          · exfalso
            have hcases : G.level a + 2 ≤ G.level u ∨ G.level u + 2 ≤ G.level a := by omega
            rcases hcases with h | h
            · have hR : (G.level a : ℝ) + 2 ≤ (G.level u : ℝ) := by exact_mod_cast h
              linarith [hy1.2, hy2.1, hbaR]
            · have hR : (G.level u : ℝ) + 2 ≤ (G.level a : ℝ) := by exact_mod_cast h
              linarith [hy2.2, hy1.1, hvuR]
    incident_no_cross := fun a b u v hab huv hlt1 hlt2 hor y hy1 hy2 ↦ by
      have hba := hstep a b hab hlt1
      have hvu := hstep u v huv hlt2
      have hbaR : (G.level b : ℝ) = (G.level a : ℝ) + 1 := by exact_mod_cast hba
      have hvuR : (G.level v : ℝ) = (G.level u : ℝ) + 1 := by exact_mod_cast hvu
      have hlv : G.level a = G.level u := by
        by_contra hne
        have hcases : G.level a + 1 ≤ G.level u ∨ G.level u + 1 ≤ G.level a := by omega
        rcases hcases with h | h
        · have hR : (G.level a : ℝ) + 1 ≤ (G.level u : ℝ) := by exact_mod_cast h
          linarith [hy1.2, hy2.1, hbaR]
        · have hR : (G.level u : ℝ) + 1 ≤ (G.level a : ℝ) := by exact_mod_cast h
          linarith [hy2.2, hy1.1, hvuR]
      have hlvR : (G.level a : ℝ) = (G.level u : ℝ) := by exact_mod_cast hlv
      rw [← hlvR]
      set t : ℝ := y - (G.level a : ℝ)
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy1.1], by linarith [hy1.2, hbaR]⟩
      by_cases hau : a = u
      · subst hau
        have hbv : b ≠ v := hor.resolve_left (not_not.mpr rfl)
        have hne : xC b ≠ xC v := fun h ↦ hbv (hx_inj b v (by omega) h)
        intro heq
        have h0 : 0 < t := ht.1
        have : t * (xC b - xC v) = 0 := by linarith
        rcases mul_eq_zero.mp this with ht0 | hdiff
        · linarith
        · exact hne (sub_eq_zero.mp hdiff)
      · by_cases hbv : b = v
        · subst hbv
          have hne : xC a ≠ xC u := fun h ↦ hau (hx_inj a u hlv h)
          intro heq
          have h1 : t < 1 := ht.2
          have : (1 - t) * (xC a - xC u) = 0 := by linarith
          rcases mul_eq_zero.mp this with ht1 | hdiff
          · linarith
          · exact hne (sub_eq_zero.mp hdiff)
        · exact hdisj_same a b u v hab huv hba hvu hlv hau hbv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  }

/-- **Lemma (`lem:levelPlanarEmbedding`, `main.tex:426-430`, citing `rsb-asf-01`)**:
A proper level graph `(G, ℓ)` on `k` levels is level planar iff there exist per-level linear
orders `σ_i` on `ℓ⁻¹(i)` such that every pair of disjoint edges `(a, b), (u, v)` between levels
`i` and `i + 1` satisfies `a <_{σ_i} u ↔ b <_{σ_{i+1}} v`. -/
theorem levelPlanar_iff_consistent_orders {V : Type*} [Finite V] (G : LevelGraph V)
    (hprop : G.IsProper) :
    G.IsLevelPlanar ↔
      ∃ σ : (i : Fin G.numLevels) → LinearOrder {v : V // G.level v = i.val},
        ConsistentLevelOrders G σ := by
  let _ := Fintype.ofFinite V
  rw [LevelGraph.isLevelPlanar_iff]
  constructor
  · rintro ⟨D⟩
    exact ⟨drawingLevelOrder D, consistentLevelOrders_of_drawing D⟩
  · rintro ⟨σ, hcons⟩
    exact ⟨drawingOfConsistentOrders G hprop σ hcons⟩

/-- Constrained level planarity characterization: a `TLevelInstance I` is a yes-instance iff
there exist consistent per-level linear orders satisfying all consecutivity constraints. -/
theorem tLevelYes_iff_consistent_orders {V : Type*} [Fintype V] (I : TLevelInstance V) :
    I.IsYes ↔
      ∃ σ : (i : Fin I.lg.numLevels) → LinearOrder {v : V // I.lg.level v = i.val},
        ConsistentLevelOrders I.lg σ ∧ LevelOrdersSatisfyConstraints I σ := by
  classical
  rw [TLevelInstance.isYes_iff]
  constructor
  · rintro ⟨D, hsat⟩
    rw [TLevelInstance.drawingSatisfies_iff] at hsat
    refine ⟨drawingLevelOrder D, consistentLevelOrders_of_drawing D, ?_⟩
    intro i A hA x y z hx hy hxz hzy
    rw [drawingLevelOrder_le_iff] at hxz hzy
    exact hsat i A hA x.1 hx y.1 hy z.1 ((LevelGraph.mem_levelSet I.lg i z.1).mpr z.2) hxz hzy
  · rintro ⟨σ, hcons, hsat⟩
    refine ⟨drawingOfConsistentOrders I.lg I.proper σ hcons, ?_⟩
    rw [TLevelInstance.drawingSatisfies_iff]
    intro i A hA x hx y hy z hz hxz hzy
    have hx_lv : I.lg.level x = i.val :=
      (LevelGraph.mem_levelSet I.lg i x).mp (I.subset_level i A hA hx)
    have hy_lv : I.lg.level y = i.val :=
      (LevelGraph.mem_levelSet I.lg i y).mp (I.subset_level i A hA hy)
    have hz_lv : I.lg.level z = i.val := (LevelGraph.mem_levelSet I.lg i z).mp hz
    have hle_equiv : ∀ (a b : {v : V // I.lg.level v = i.val}),
        (drawingOfConsistentOrders I.lg I.proper σ hcons).xCoord a.1 ≤
          (drawingOfConsistentOrders I.lg I.proper σ hcons).xCoord b.1 → (σ i).le a b := by
      intro a b hle
      change (orderRank (σ ⟨I.lg.level a.1, I.lg.level_lt a.1⟩) ⟨a.1, rfl⟩ : ℝ) ≤
        (orderRank (σ ⟨I.lg.level b.1, I.lg.level_lt b.1⟩) ⟨b.1, rfl⟩ : ℝ) at hle
      have hra : orderRank (σ ⟨I.lg.level a.1, I.lg.level_lt a.1⟩) ⟨a.1, rfl⟩ =
          orderRank (σ i) a := by
        cases a with | mk av ha => cases i with | mk iv hi => cases ha; rfl
      have hrb : orderRank (σ ⟨I.lg.level b.1, I.lg.level_lt b.1⟩) ⟨b.1, rfl⟩ =
          orderRank (σ i) b := by
        cases b with | mk bv hb => cases i with | mk iv hi => cases hb; rfl
      rw [hra, hrb, Nat.cast_le, orderRank_le_iff] at hle
      exact hle
    exact hsat i A hA ⟨x, hx_lv⟩ ⟨y, hy_lv⟩ ⟨z, hz_lv⟩ hx hy
      (hle_equiv ⟨x, hx_lv⟩ ⟨z, hz_lv⟩ hxz) (hle_equiv ⟨z, hz_lv⟩ ⟨y, hy_lv⟩ hzy)

/-- Concrete combinatorial characterization of `TLevelFin.IsYes` directly in terms of `I.level`,
`I.edges`, and `I.trees`. -/
theorem tLevelFin_isYes_iff_orders (I : TLevelFin) :
    I.IsYes ↔
      ∃ σ : (i : Fin I.numLevels) → LinearOrder {v : Fin I.numVerts // (I.level v).val = i.val},
        (∀ (i : Fin I.numLevels) (hi : i.val + 1 < I.numLevels)
          (a u : {v : Fin I.numVerts // (I.level v).val = i.val})
          (b v : {v : Fin I.numVerts // (I.level v).val = i.val + 1}),
          ((a.1, b.1) ∈ I.edges ∨ (b.1, a.1) ∈ I.edges) →
          ((u.1, v.1) ∈ I.edges ∨ (v.1, u.1) ∈ I.edges) →
          a ≠ u → b ≠ v → ((σ i).lt a u ↔ (σ ⟨i.val + 1, hi⟩).lt b v)) ∧
        (∀ (i : Fin I.numLevels), ∀ A ∈ (I.trees i).constraintSets,
          ∀ (x y z : {v : Fin I.numVerts // (I.level v).val = i.val}),
            x.1 ∈ A → y.1 ∈ A → (σ i).le x z → (σ i).le z y → z.1 ∈ A) := by
  rw [TLevelFin.isYes_iff, tLevelYes_iff_consistent_orders]
  exact exists_congr fun σ ↦ and_congr (consistentLevelOrders_iff I.toLevelGraph σ)
    (levelOrdersSatisfyConstraints_iff I.toInstance σ)

/-! ### Constructive Merging of Sequential Consistent Linear Orders -/

/-- Merge two linear orders on finite subsets `A` and `B` that agree on `A ∩ B` into a single
linear order on `A ∪ B` extending both. -/
theorem exists_merge_two_linearOrders {X : Type*} [DecidableEq X] (A B : Finset X)
    (σA : LinearOrder {x : X // x ∈ A}) (σB : LinearOrder {x : X // x ∈ B})
    (hagree : ∀ (x y : X) (hxA : x ∈ A) (hxB : x ∈ B) (hyA : y ∈ A) (hyB : y ∈ B),
      (σA.le ⟨x, hxA⟩ ⟨y, hyA⟩ ↔ σB.le ⟨x, hxB⟩ ⟨y, hyB⟩)) :
    ∃ σAB : LinearOrder {x : X // x ∈ A ∪ B},
      (∀ (x y : X) (hx : x ∈ A) (hy : y ∈ A),
        σAB.le ⟨x, Finset.mem_union_left B hx⟩ ⟨y, Finset.mem_union_left B hy⟩ ↔
          σA.le ⟨x, hx⟩ ⟨y, hy⟩) ∧
      (∀ (x y : X) (hx : x ∈ B) (hy : y ∈ B),
        σAB.le ⟨x, Finset.mem_union_right A hx⟩ ⟨y, Finset.mem_union_right A hy⟩ ↔
          σB.le ⟨x, hx⟩ ⟨y, hy⟩) := by
  classical
  let C : Finset X := A ∩ B
  let injCA : {x : X // x ∈ C} → {x : X // x ∈ A} := fun c ↦ ⟨c.1, (Finset.mem_inter.mp c.2).1⟩
  have hinjCA : Function.Injective injCA := fun c₁ c₂ h ↦ by
    have hv : c₁.1 = c₂.1 := congrArg (fun p : {x : X // x ∈ A} ↦ p.1) h
    exact Subtype.ext hv
  let σC : LinearOrder {x : X // x ∈ C} := @linearOrderOfInj _ _ σA injCA hinjCA
  have hC_A : ∀ (c₁ c₂ : {x : X // x ∈ C}),
      σC.lt c₁ c₂ ↔ σA.lt ⟨c₁.1, (Finset.mem_inter.mp c₁.2).1⟩
        ⟨c₂.1, (Finset.mem_inter.mp c₂.2).1⟩ := fun c₁ c₂ ↦
    @linearOrderOfInj_lt_iff _ _ σA injCA hinjCA c₁ c₂
  have hC_B : ∀ (c₁ c₂ : {x : X // x ∈ C}),
      σC.lt c₁ c₂ ↔ σB.lt ⟨c₁.1, (Finset.mem_inter.mp c₁.2).2⟩
        ⟨c₂.1, (Finset.mem_inter.mp c₂.2).2⟩ := by
    intro c₁ c₂
    let _ : LinearOrder {x : X // x ∈ A} := σA
    let _ : LinearOrder {x : X // x ∈ B} := σB
    let _ : LinearOrder {x : X // x ∈ C} := σC
    have hle : σC.le c₁ c₂ ↔ σB.le ⟨c₁.1, (Finset.mem_inter.mp c₁.2).2⟩
        ⟨c₂.1, (Finset.mem_inter.mp c₂.2).2⟩ := by
      rw [@linearOrderOfInj_le_iff _ _ σA injCA hinjCA]
      exact hagree c₁.1 c₂.1 (Finset.mem_inter.mp c₁.2).1 (Finset.mem_inter.mp c₁.2).2
        (Finset.mem_inter.mp c₂.2).1 (Finset.mem_inter.mp c₂.2).2
    have hle' : σC.le c₂ c₁ ↔ σB.le ⟨c₂.1, (Finset.mem_inter.mp c₂.2).2⟩
        ⟨c₁.1, (Finset.mem_inter.mp c₁.2).2⟩ := by
      rw [@linearOrderOfInj_le_iff _ _ σA injCA hinjCA]
      exact hagree c₂.1 c₁.1 (Finset.mem_inter.mp c₂.2).1 (Finset.mem_inter.mp c₂.2).2
        (Finset.mem_inter.mp c₁.2).1 (Finset.mem_inter.mp c₁.2).2
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle']
  let rC : {x : X // x ∈ C} → ℕ := orderRank σC
  let rA : {x : X // x ∈ A} → ℕ := orderRank σA
  let rB : {x : X // x ∈ B} → ℕ := orderRank σB
  let N : ℕ := (A ∪ B).card + 1
  have hrA_lt : ∀ x : {x : X // x ∈ A}, rA x < N := by
    intro x
    have h1 := orderRank_lt_card σA x
    have h2 : Fintype.card {x : X // x ∈ A} = A.card := Fintype.card_coe A
    have h3 : A.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_left
    dsimp only [rA, N]; omega
  have hrB_lt : ∀ x : {x : X // x ∈ B}, rB x < N := by
    intro x
    have h1 := orderRank_lt_card σB x
    have h2 : Fintype.card {x : X // x ∈ B} = B.card := Fintype.card_coe B
    have h3 : B.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_right
    dsimp only [rB, N]; omega
  have hrC_lt : ∀ c : {x : X // x ∈ C}, rC c < C.card := by
    intro c
    have h1 := orderRank_lt_card σC c
    have h2 : Fintype.card {x : X // x ∈ C} = C.card := Fintype.card_coe C
    dsimp only [rC]; omega
  let nextC : {x : X // x ∈ A ∪ B} → ℕ := fun x ↦
    if hxC : x.1 ∈ C then rC ⟨x.1, hxC⟩
    else if hxA : x.1 ∈ A then
      let S := (Finset.univ.filter fun c : {y : X // y ∈ C} ↦
        σA.lt ⟨x.1, hxA⟩ ⟨c.1, (Finset.mem_inter.mp c.2).1⟩).image rC
      if hS : S.Nonempty then S.min' hS else C.card
    else
      have hxB : x.1 ∈ B := (Finset.mem_union.mp x.2).resolve_left hxA
      let S := (Finset.univ.filter fun c : {y : X // y ∈ C} ↦
        σB.lt ⟨x.1, hxB⟩ ⟨c.1, (Finset.mem_inter.mp c.2).2⟩).image rC
      if hS : S.Nonempty then S.min' hS else C.card
  let tag : {x : X // x ∈ A ∪ B} → ℕ := fun x ↦
    if x.1 ∈ C then 2 else if x.1 ∈ A then 0 else 1
  let tie : {x : X // x ∈ A ∪ B} → ℕ := fun x ↦
    if hxA : x.1 ∈ A then rA ⟨x.1, hxA⟩
    else rB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxA⟩
  let key : {x : X // x ∈ A ∪ B} → ℕ := fun x ↦
    N * (nextC x * 3 + tag x) + tie x
  have htie_lt : ∀ x, tie x < N := by
    intro x; dsimp only [tie]; split_ifs with hxA
    · exact hrA_lt _
    · exact hrB_lt _
  have htag_lt : ∀ x, tag x < 3 := by
    intro x; dsimp only [tag]; split_ifs <;> omega
  have hkey_lt_of : ∀ x y,
      (nextC x < nextC y) ∨
      (nextC x = nextC y ∧ tag x < tag y) ∨
      (nextC x = nextC y ∧ tag x = tag y ∧ tie x < tie y) →
      key x < key y := by
    intro x y h
    have hxN := htie_lt x
    have hyN := htie_lt y
    have hxt := htag_lt x
    have hyt := htag_lt y
    dsimp only [key]
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have : nextC x * 3 + tag x + 1 ≤ nextC y * 3 + tag y := by omega
      have hmul := Nat.mul_le_mul_left N this
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have : nextC x * 3 + tag x + 1 ≤ nextC y * 3 + tag y := by omega
      have hmul := Nat.mul_le_mul_left N this
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · rw [h1, h2]; omega
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    have hxN := htie_lt x
    have hyN := htie_lt y
    have hxt := htag_lt x
    have hyt := htag_lt y
    have hNpos : 0 < N := Nat.succ_pos _
    have hdiv : (key x) / N = (key y) / N := congrArg (· / N) hxy
    have hmod : (key x) % N = (key y) % N := congrArg (· % N) hxy
    dsimp only [key] at hdiv hmod
    rw [Nat.mul_add_div hNpos, Nat.div_eq_of_lt hxN, Nat.add_zero,
      Nat.mul_add_div hNpos, Nat.div_eq_of_lt hyN, Nat.add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hxN, Nat.mul_add_mod, Nat.mod_eq_of_lt hyN] at hmod
    have htag_eq : tag x = tag y := by omega
    by_cases hxA : x.1 ∈ A
    · have hyA : y.1 ∈ A := by
        by_contra hyA
        have hyC : y.1 ∉ C := fun h ↦ hyA (Finset.mem_inter.mp h).1
        dsimp only [tag] at htag_eq
        simp only [hyC, hyA, ↓reduceIte] at htag_eq
        split_ifs at htag_eq
        omega
      dsimp only [tie] at hmod
      simp only [hxA, hyA, ↓reduceDIte] at hmod
      have heq := orderRank_injective σA hmod
      exact Subtype.ext (congrArg (fun p : {z : X // z ∈ A} ↦ p.1) heq)
    · have hyA : y.1 ∉ A := by
        intro hyA
        have hxC : x.1 ∉ C := fun h ↦ hxA (Finset.mem_inter.mp h).1
        dsimp only [tag] at htag_eq
        simp only [hxC, hxA, ↓reduceIte] at htag_eq
        split_ifs at htag_eq
        omega
      dsimp only [tie] at hmod
      simp only [hxA, hyA, ↓reduceDIte] at hmod
      have heq := orderRank_injective σB hmod
      exact Subtype.ext (congrArg (fun p : {z : X // z ∈ B} ↦ p.1) heq)
  let σAB : LinearOrder {x : X // x ∈ A ∪ B} := linearOrderOfInj key hkey_inj
  have hA_lt : ∀ (x y : X) (hx : x ∈ A) (hy : y ∈ A),
      σA.lt ⟨x, hx⟩ ⟨y, hy⟩ →
        key ⟨x, Finset.mem_union_left B hx⟩ < key ⟨y, Finset.mem_union_left B hy⟩ := by
    let _ : LinearOrder {z : X // z ∈ A} := σA
    intro x y hx hy hlt
    let x' : {z : X // z ∈ A ∪ B} := ⟨x, Finset.mem_union_left B hx⟩
    let y' : {z : X // z ∈ A ∪ B} := ⟨y, Finset.mem_union_left B hy⟩
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · apply hkey_lt_of; left
      dsimp only [nextC, x', y']
      simp only [hxC, hyC, ↓reduceDIte]
      exact (orderRank_lt_iff σC _ _).mpr ((hC_A ⟨x, hxC⟩ ⟨y, hyC⟩).mpr hlt)
    · apply hkey_lt_of; left
      dsimp only [nextC, x', y']
      simp only [hxC, hyC, hy, ↓reduceDIte]
      split_ifs with hS
      · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp (Finset.min'_mem _ hS)
        rw [← hce]
        have hlt_yc : σA.lt ⟨y, hy⟩ ⟨c.1, (Finset.mem_inter.mp c.2).1⟩ :=
          (Finset.mem_filter.mp hc).2
        exact (orderRank_lt_iff σC _ _).mpr
          ((hC_A ⟨x, hxC⟩ c).mpr (lt_trans hlt hlt_yc))
      · exact hrC_lt ⟨x, hxC⟩
    · apply hkey_lt_of
      have hle : nextC x' ≤ nextC y' := by
        dsimp only [nextC, x', y']
        simp only [hxC, hyC, hx, ↓reduceDIte]
        have hmem : rC ⟨y, hyC⟩ ∈ (Finset.univ.filter fun c : {z : X // z ∈ C} ↦
            σA.lt ⟨x, hx⟩ ⟨c.1, (Finset.mem_inter.mp c.2).1⟩).image rC :=
          Finset.mem_image.mpr ⟨⟨y, hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        have hne : ((Finset.univ.filter fun c : {z : X // z ∈ C} ↦
            σA.lt ⟨x, hx⟩ ⟨c.1, (Finset.mem_inter.mp c.2).1⟩).image rC).Nonempty := ⟨_, hmem⟩
        simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ hmem
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact Or.inl hlt'
      · right; left
        refine ⟨heq', ?_⟩
        dsimp only [tag, x', y']
        simp only [hxC, hyC, hx, ↓reduceIte]
        omega
    · apply hkey_lt_of
      have hle : nextC x' ≤ nextC y' := by
        dsimp only [nextC, x', y']
        simp only [hxC, hyC, hx, hy, ↓reduceDIte]
        set Sx := (Finset.univ.filter fun c : {z : X // z ∈ C} ↦
          σA.lt ⟨x, hx⟩ ⟨c.1, (Finset.mem_inter.mp c.2).1⟩).image rC
        set Sy := (Finset.univ.filter fun c : {z : X // z ∈ C} ↦
          σA.lt ⟨y, hy⟩ ⟨c.1, (Finset.mem_inter.mp c.2).1⟩).image rC
        have hsub : Sy ⊆ Sx := by
          intro k hk
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_trans hlt (Finset.mem_filter.mp hc).2⟩, rfl⟩
        split_ifs with hSx hSy hSy
        · exact Finset.min'_le _ _ (hsub (Finset.min'_mem _ hSy))
        · obtain ⟨c, _, hce⟩ := Finset.mem_image.mp (Finset.min'_mem _ hSx)
          exact le_of_lt (hce ▸ hrC_lt c)
        · exact False.elim (hSx (hSy.mono hsub))
        · exact le_refl _
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact Or.inl hlt'
      · right; right
        refine ⟨heq', ?_, ?_⟩
        · dsimp only [tag, x', y']; simp only [hxC, hyC, hx, hy, ↓reduceIte]
        · dsimp only [tie, x', y']; simp only [hx, hy, ↓reduceDIte]
          exact (orderRank_lt_iff σA _ _).mpr hlt
  have hB_lt : ∀ (x y : X) (hx : x ∈ B) (hy : y ∈ B),
      σB.lt ⟨x, hx⟩ ⟨y, hy⟩ →
        key ⟨x, Finset.mem_union_right A hx⟩ < key ⟨y, Finset.mem_union_right A hy⟩ := by
    let _ : LinearOrder {z : X // z ∈ B} := σB
    intro x y hx hy hlt
    let x' : {z : X // z ∈ A ∪ B} := ⟨x, Finset.mem_union_right A hx⟩
    let y' : {z : X // z ∈ A ∪ B} := ⟨y, Finset.mem_union_right A hy⟩
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · apply hkey_lt_of; left
      dsimp only [nextC, x', y']
      simp only [hxC, hyC, ↓reduceDIte]
      exact (orderRank_lt_iff σC _ _).mpr ((hC_B ⟨x, hxC⟩ ⟨y, hyC⟩).mpr hlt)
    · apply hkey_lt_of; left
      have hyA : y ∉ A := fun h ↦ hyC (Finset.mem_inter.mpr ⟨h, hy⟩)
      dsimp only [nextC, x', y']
      simp only [hxC, hyC, hyA, ↓reduceDIte]
      split_ifs with hS
      · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp (Finset.min'_mem _ hS)
        rw [← hce]
        have hlt_yc : σB.lt ⟨y, hy⟩ ⟨c.1, (Finset.mem_inter.mp c.2).2⟩ :=
          (Finset.mem_filter.mp hc).2
        exact (orderRank_lt_iff σC _ _).mpr
          ((hC_B ⟨x, hxC⟩ c).mpr (lt_trans hlt hlt_yc))
      · exact hrC_lt ⟨x, hxC⟩
    · apply hkey_lt_of
      have hxA : x ∉ A := fun h ↦ hxC (Finset.mem_inter.mpr ⟨h, hx⟩)
      have hle : nextC x' ≤ nextC y' := by
        dsimp only [nextC, x', y']
        simp only [hxC, hyC, hxA, ↓reduceDIte]
        have hmem : rC ⟨y, hyC⟩ ∈ (Finset.univ.filter fun c : {z : X // z ∈ C} ↦
            σB.lt ⟨x, hx⟩ ⟨c.1, (Finset.mem_inter.mp c.2).2⟩).image rC :=
          Finset.mem_image.mpr ⟨⟨y, hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        have hne : ((Finset.univ.filter fun c : {z : X // z ∈ C} ↦
            σB.lt ⟨x, hx⟩ ⟨c.1, (Finset.mem_inter.mp c.2).2⟩).image rC).Nonempty := ⟨_, hmem⟩
        simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ hmem
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact Or.inl hlt'
      · right; left
        refine ⟨heq', ?_⟩
        dsimp only [tag, x', y']
        simp only [hxC, hyC, hxA, ↓reduceIte]
        omega
    · apply hkey_lt_of
      have hxA : x ∉ A := fun h ↦ hxC (Finset.mem_inter.mpr ⟨h, hx⟩)
      have hyA : y ∉ A := fun h ↦ hyC (Finset.mem_inter.mpr ⟨h, hy⟩)
      have hle : nextC x' ≤ nextC y' := by
        dsimp only [nextC, x', y']
        simp only [hxC, hyC, hxA, hyA, ↓reduceDIte]
        set Sx := (Finset.univ.filter fun c : {z : X // z ∈ C} ↦
          σB.lt ⟨x, hx⟩ ⟨c.1, (Finset.mem_inter.mp c.2).2⟩).image rC
        set Sy := (Finset.univ.filter fun c : {z : X // z ∈ C} ↦
          σB.lt ⟨y, hy⟩ ⟨c.1, (Finset.mem_inter.mp c.2).2⟩).image rC
        have hsub : Sy ⊆ Sx := by
          intro k hk
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_trans hlt (Finset.mem_filter.mp hc).2⟩, rfl⟩
        split_ifs with hSx hSy hSy
        · exact Finset.min'_le _ _ (hsub (Finset.min'_mem _ hSy))
        · obtain ⟨c, _, hce⟩ := Finset.mem_image.mp (Finset.min'_mem _ hSx)
          exact le_of_lt (hce ▸ hrC_lt c)
        · exact False.elim (hSx (hSy.mono hsub))
        · exact le_refl _
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact Or.inl hlt'
      · right; right
        refine ⟨heq', ?_, ?_⟩
        · dsimp only [tag, x', y']; simp only [hxC, hyC, hxA, hyA, ↓reduceIte]
        · dsimp only [tie, x', y']; simp only [hxA, hyA, ↓reduceDIte]
          exact (orderRank_lt_iff σB _ _).mpr hlt
  refine ⟨σAB, ?_, ?_⟩
  · let _ : LinearOrder {z : X // z ∈ A} := σA
    intro x y hx hy
    rw [linearOrderOfInj_le_iff]
    constructor
    · intro hle
      by_contra hnot
      have hgt : σA.lt ⟨y, hy⟩ ⟨x, hx⟩ := lt_of_not_ge hnot
      have := hA_lt y x hy hx hgt
      omega
    · intro hle
      by_cases hxy : x = y
      · subst hxy; exact le_refl _
      · exact le_of_lt (hA_lt x y hx hy
          (lt_of_le_of_ne hle (fun h ↦ hxy (congrArg Subtype.val h))))
  · let _ : LinearOrder {z : X // z ∈ B} := σB
    intro x y hx hy
    rw [linearOrderOfInj_le_iff]
    constructor
    · intro hle
      by_contra hnot
      have hgt : σB.lt ⟨y, hy⟩ ⟨x, hx⟩ := lt_of_not_ge hnot
      have := hB_lt y x hy hx hgt
      omega
    · intro hle
      by_cases hxy : x = y
      · subst hxy; exact le_refl _
      · exact le_of_lt (hB_lt x y hx hy
          (lt_of_le_of_ne hle (fun h ↦ hxy (congrArg Subtype.val h))))

/-- Extend a linear order on a subset `U : Finset X` to a global linear order on `X`. -/
theorem exists_extend_linearOrder {X : Type*} [Finite X] (U : Finset X)
    (σU : LinearOrder {x : X // x ∈ U}) :
    ∃ σX : LinearOrder X, ∀ (x y : X) (hx : x ∈ U) (hy : y ∈ U),
      (σX.le x y ↔ σU.le ⟨x, hx⟩ ⟨y, hy⟩) := by
  classical
  let _ := Fintype.ofFinite X
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let N : ℕ := Fintype.card X + 1
  let key : X → ℕ := fun x ↦
    if hx : x ∈ U then orderRank σU ⟨x, hx⟩ else N + (e x).val
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    dsimp only [key] at hxy
    split_ifs at hxy with hx hy hy
    · exact congrArg Subtype.val (orderRank_injective σU hxy)
    · have h1 := orderRank_lt_card σU ⟨x, hx⟩
      have h2 : Fintype.card {z : X // z ∈ U} = U.card := Fintype.card_coe U
      have h3 : U.card ≤ Fintype.card X := Finset.card_le_univ U
      omega
    · have h1 := orderRank_lt_card σU ⟨y, hy⟩
      have h2 : Fintype.card {z : X // z ∈ U} = U.card := Fintype.card_coe U
      have h3 : U.card ≤ Fintype.card X := Finset.card_le_univ U
      omega
    · exact e.injective (Fin.ext (by omega))
  refine ⟨linearOrderOfInj key hkey_inj, fun x y hx hy ↦ ?_⟩
  rw [linearOrderOfInj_le_iff]
  dsimp only [key]
  simp only [hx, hy, ↓reduceDIte, orderRank_le_iff]

/-- Given a sequence of subsets `D : Fin k → Finset X` with consecutive appearance and local linear
orders `σ i` on `D i` that agree on adjacent overlaps `D i ∩ D (i + 1)`, there exists a global
linear order `σX : LinearOrder X` extending every `σ i`. -/
theorem exists_global_order_of_consistent_seq {X : Type*} [Finite X] :
    ∀ (k : ℕ) (D : Fin k → Finset X),
      (∀ (x : X) (i j m : Fin k), i ≤ j → j ≤ m → x ∈ D i → x ∈ D m → x ∈ D j) →
      ∀ (σ : (i : Fin k) → LinearOrder {x : X // x ∈ D i}),
      (∀ (i : Fin k) (hi : i.val + 1 < k) (x y : X)
        (hx1 : x ∈ D i) (hx2 : x ∈ D ⟨i.val + 1, hi⟩)
        (hy1 : y ∈ D i) (hy2 : y ∈ D ⟨i.val + 1, hi⟩),
        (σ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (σ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩) →
      ∃ σX : LinearOrder X, ∀ (i : Fin k) (x y : X) (hx : x ∈ D i) (hy : y ∈ D i),
        (σX.le x y ↔ (σ i).le ⟨x, hx⟩ ⟨y, hy⟩)
  | 0, _, _, _, _ => by
    classical
    let _ := Fintype.ofFinite X
    let e := Fintype.equivFin X
    exact ⟨linearOrderOfInj (fun x ↦ e x) e.injective, fun i ↦ Fin.elim0 i⟩
  | k + 1, D, hcons_app, σ, hadj => by
    classical
    let D' : Fin k → Finset X := fun i ↦ D i.castSucc
    let σ' : (i : Fin k) → LinearOrder {x : X // x ∈ D' i} := fun i ↦ σ i.castSucc
    have hcons' : ∀ (x : X) (i j m : Fin k), i ≤ j → j ≤ m → x ∈ D' i → x ∈ D' m → x ∈ D' j :=
      fun x i j m hij hjm hi hm ↦ hcons_app x i.castSucc j.castSucc m.castSucc hij hjm hi hm
    have hadj' : ∀ (i : Fin k) (hi : i.val + 1 < k) (x y : X)
        (hx1 : x ∈ D' i) (hx2 : x ∈ D' ⟨i.val + 1, hi⟩)
        (hy1 : y ∈ D' i) (hy2 : y ∈ D' ⟨i.val + 1, hi⟩),
        (σ' i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (σ' ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩ := by
      intro i hi x y hx1 hx2 hy1 hy2
      exact hadj i.castSucc (Nat.lt_succ_of_lt hi) x y hx1 hx2 hy1 hy2
    obtain ⟨σPrevGlobal, hPrev⟩ :=
      exists_global_order_of_consistent_seq k D' hcons' σ' hadj'
    let U : Finset X := Finset.univ.biUnion D'
    have hval_inj : Function.Injective (fun x : {x : X // x ∈ U} ↦ x.1) :=
      fun _ _ h ↦ Subtype.ext h
    let σU : LinearOrder {x : X // x ∈ U} := @linearOrderOfInj _ _ σPrevGlobal _ hval_inj
    let B : Finset X := D (Fin.last k)
    let σB : LinearOrder {x : X // x ∈ B} := σ (Fin.last k)
    have hagree : ∀ (x y : X) (hxU : x ∈ U) (hxB : x ∈ B) (hyU : y ∈ U) (hyB : y ∈ B),
        σU.le ⟨x, hxU⟩ ⟨y, hyU⟩ ↔ σB.le ⟨x, hxB⟩ ⟨y, hyB⟩ := by
      intro x y hxU hxB hyU hyB
      obtain ⟨ix, _, hxin⟩ := Finset.mem_biUnion.mp hxU
      obtain ⟨iy, _, hyin⟩ := Finset.mem_biUnion.mp hyU
      cases k with
      | zero => exact Fin.elim0 ix
      | succ k' =>
        let lastPrev : Fin (k' + 1) := Fin.last k'
        have hx_lp : x ∈ D lastPrev.castSucc :=
          hcons_app x ix.castSucc lastPrev.castSucc (Fin.last (k' + 1))
            (Nat.le_of_lt_succ ix.isLt) (Nat.le_succ k') hxin hxB
        have hy_lp : y ∈ D lastPrev.castSucc :=
          hcons_app y iy.castSucc lastPrev.castSucc (Fin.last (k' + 1))
            (Nat.le_of_lt_succ iy.isLt) (Nat.le_succ k') hyin hyB
        rw [@linearOrderOfInj_le_iff _ _ σPrevGlobal _ hval_inj]
        rw [hPrev lastPrev x y hx_lp hy_lp]
        exact hadj lastPrev.castSucc (Nat.lt_succ_self (k' + 1)) x y hx_lp hxB hy_lp hyB
    obtain ⟨σUB, hUB_left, hUB_right⟩ := exists_merge_two_linearOrders U B σU σB hagree
    have hmem_l : ∀ z, z ∈ U → z ∈ U ∪ B := fun _ hz ↦ Finset.mem_union_left B hz
    have hmem_r : ∀ z, z ∈ B → z ∈ U ∪ B := fun _ hz ↦ Finset.mem_union_right U hz
    have hmem_U : ∀ (j : Fin k) (z : X), z ∈ D' j → z ∈ U :=
      fun j _ hz ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hz⟩
    obtain ⟨σX, hX⟩ := exists_extend_linearOrder (U ∪ B) σUB
    refine ⟨σX, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro x y hx hy
      rw [hX x y (hmem_r x hx) (hmem_r y hy)]
      exact hUB_right x y hx hy
    · intro x y hx hy
      have hxU : x ∈ U := hmem_U j x hx
      have hyU : y ∈ U := hmem_U j y hy
      rw [hX x y (hmem_l x hxU) (hmem_l y hyU), hUB_left x y hxU hyU]
      rw [@linearOrderOfInj_le_iff _ _ σPrevGlobal _ hval_inj]
      exact hPrev j x y hx hy

/-! ### Combinatorial Characterization of `SF-HV-SEG` -/

/-- A vertical segment `v` is active at horizontal segment `h` (`v ∈ A(h)`, `main.tex:224`) if `h`
lies in the lifespan `[min N(v), max N(v)]` of `v` under `I.σH`. -/
def isActive {H V : Type*} (I : HVSegInstance H V) (h : H) (v : V) : Prop :=
  (∃ h₁ : H, I.adj h₁ v ∧ I.σH.le h₁ h) ∧ (∃ h₂ : H, I.adj h₂ v ∧ I.σH.le h h₂)

/-- Characterization of `isActive`. -/
theorem isActive_iff {H V : Type*} (I : HVSegInstance H V) (h : H) (v : V) :
    isActive I h v ↔
      (∃ h₁ : H, I.adj h₁ v ∧ I.σH.le h₁ h) ∧ (∃ h₂ : H, I.adj h₂ v ∧ I.σH.le h h₂) := by rfl

/-- **Combinatorial characterization of `SF-HV-SEG`**: an `HVSegInstance` admits a geometric
`HVSegmentRep` iff there exists a linear order `σV` of `V` such that on every horizontal layer `h`,
the intersecting segments `{v | I.adj h v}` are consecutive among the active segments at `h`. -/
theorem hvSegYes_iff_exists_linearOrder {H V : Type*} [Finite H] [Finite V]
    (I : HVSegInstance H V) :
    I.IsYes ↔
      ∃ σV : LinearOrder V,
        ∀ (h : H) (v₁ v₂ w : V),
          I.adj h v₁ → I.adj h v₂ → isActive I h w →
          σV.le v₁ w → σV.le w v₂ → I.adj h w := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite V
  rw [HVSegInstance.isYes_iff]
  constructor
  · rintro ⟨R⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let f : V → ℝ ×ₗ ℕ := fun v ↦ toLex (R.vX v, (e v).val)
    have hf : Function.Injective f := by
      intro v₁ v₂ h
      have hpair : (R.vX v₁, (e v₁).val) = (R.vX v₂, (e v₂).val) :=
        congrArg ofLex h
      exact e.injective (Fin.ext (congrArg Prod.snd hpair))
    refine ⟨linearOrderOfInj f hf, fun h v₁ v₂ w hv₁ hv₂ hact hle1 hle2 ↦ ?_⟩
    rw [linearOrderOfInj_le_iff] at hle1 hle2
    have hx1 : R.vX v₁ ≤ R.vX w := by
      rcases Prod.Lex.le_iff.mp hle1 with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hx2 : R.vX w ≤ R.vX v₂ := by
      rcases Prod.Lex.le_iff.mp hle2 with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hint1 := (hSeg_inter_vSeg_nonempty_iff (le_of_lt (R.h_len_pos h))
      (le_of_lt (R.v_len_pos v₁))).mp ((R.inter_iff_adj h v₁).mpr hv₁)
    have hint2 := (hSeg_inter_vSeg_nonempty_iff (le_of_lt (R.h_len_pos h))
      (le_of_lt (R.v_len_pos v₂))).mp ((R.inter_iff_adj h v₂).mpr hv₂)
    obtain ⟨⟨h₁, hadj1, hle_h1⟩, ⟨h₂, hadj2, hle_h2⟩⟩ := hact
    have hmono : ∀ a b : H, I.σH.le a b → R.hY a ≤ R.hY b := by
      let _ : LinearOrder H := I.σH
      intro a b hab
      by_cases heq : a = b
      · subst heq; exact le_refl _
      · exact le_of_lt (R.h_order a b (lt_of_le_of_ne hab heq))
    have hy1 := (hSeg_inter_vSeg_nonempty_iff (le_of_lt (R.h_len_pos h₁))
      (le_of_lt (R.v_len_pos w))).mp ((R.inter_iff_adj h₁ w).mpr hadj1)
    have hy2 := (hSeg_inter_vSeg_nonempty_iff (le_of_lt (R.h_len_pos h₂))
      (le_of_lt (R.v_len_pos w))).mp ((R.inter_iff_adj h₂ w).mpr hadj2)
    have hw_x : R.vX w ∈ Set.Icc (R.hLeft h) (R.hRight h) :=
      ⟨le_trans hint1.1.1 hx1, le_trans hx2 hint2.1.2⟩
    have hw_y : R.hY h ∈ Set.Icc (R.vBot w) (R.vTop w) :=
      ⟨le_trans hy1.2.1 (hmono h₁ h hle_h1), le_trans (hmono h h₂ hle_h2) hy2.2.2⟩
    exact (R.inter_iff_adj h w).mp ((hSeg_inter_vSeg_nonempty_iff (le_of_lt (R.h_len_pos h))
      (le_of_lt (R.v_len_pos w))).mpr ⟨hw_x, hw_y⟩)
  · rintro ⟨σV, hcons⟩
    let rH : H → ℕ := orderRank I.σH
    let rV : V → ℕ := orderRank σV
    let nV : H → Finset ℕ := fun h ↦ (Finset.univ.filter fun v ↦ I.adj h v).image rV
    let nH : V → Finset ℕ := fun v ↦ (Finset.univ.filter fun h ↦ I.adj h v).image rH
    let hL : H → ℝ := fun h ↦ if hn : (nV h).Nonempty then ((nV h).min' hn : ℝ) - 1 / 4 else -3 / 4
    let hR : H → ℝ := fun h ↦ if hn : (nV h).Nonempty then ((nV h).max' hn : ℝ) + 1 / 4 else -1 / 2
    let vB : V → ℝ := fun v ↦ if hn : (nH v).Nonempty then ((nH v).min' hn : ℝ) - 1 / 4 else -3 / 4
    let vT : V → ℝ := fun v ↦ if hn : (nH v).Nonempty then ((nH v).max' hn : ℝ) + 1 / 4 else -1 / 2
    refine ⟨{
      hLeft := hL
      hRight := hR
      hY := fun h ↦ (rH h : ℝ)
      h_len_pos := fun h ↦ by
        dsimp only [hL, hR]
        split_ifs with hn
        · have hle : ((nV h).min' hn : ℝ) ≤ ((nV h).max' hn : ℝ) :=
            Nat.cast_le.mpr (Finset.min'_le_max' _ hn)
          linarith
        · norm_num
      h_order := fun h₁ h₂ hlt ↦ Nat.cast_lt.mpr ((orderRank_lt_iff I.σH h₁ h₂).mpr hlt)
      vX := fun v ↦ (rV v : ℝ)
      vBot := vB
      vTop := vT
      v_len_pos := fun v ↦ by
        dsimp only [vB, vT]
        split_ifs with hn
        · have hle : ((nH v).min' hn : ℝ) ≤ ((nH v).max' hn : ℝ) :=
            Nat.cast_le.mpr (Finset.min'_le_max' _ hn)
          linarith
        · norm_num
      v_disjoint := fun v₁ v₂ hne ↦ by
        have hbt1 : vB v₁ ≤ vT v₁ := by
          dsimp only [vB, vT]
          split_ifs with hn
          · have hle : ((nH v₁).min' hn : ℝ) ≤ ((nH v₁).max' hn : ℝ) :=
              Nat.cast_le.mpr (Finset.min'_le_max' _ hn)
            linarith
          · norm_num
        have hbt2 : vB v₂ ≤ vT v₂ := by
          dsimp only [vB, vT]
          split_ifs with hn
          · have hle : ((nH v₂).min' hn : ℝ) ≤ ((nH v₂).max' hn : ℝ) :=
              Nat.cast_le.mpr (Finset.min'_le_max' _ hn)
            linarith
          · norm_num
        exact vSeg_disjoint_of_x_ne hbt1 hbt2 fun hx ↦
          hne (orderRank_injective σV (Nat.cast_injective hx))
      inter_iff_adj := fun h v ↦ by
        have hlr : hL h ≤ hR h := by
          dsimp only [hL, hR]
          split_ifs with hn
          · have hle : ((nV h).min' hn : ℝ) ≤ ((nV h).max' hn : ℝ) :=
              Nat.cast_le.mpr (Finset.min'_le_max' _ hn)
            linarith
          · norm_num
        have hbt : vB v ≤ vT v := by
          dsimp only [vB, vT]
          split_ifs with hn
          · have hle : ((nH v).min' hn : ℝ) ≤ ((nH v).max' hn : ℝ) :=
              Nat.cast_le.mpr (Finset.min'_le_max' _ hn)
            linarith
          · norm_num
        rw [hSeg_inter_vSeg_nonempty_iff hlr hbt]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
          have hnV : (nV h).Nonempty := by
            by_contra hemp
            dsimp only [hR] at hx2
            simp only [hemp, ↓reduceDIte] at hx2
            have h0 : (0 : ℝ) ≤ (rV v : ℝ) := Nat.cast_nonneg _
            linarith
          have hnH : (nH v).Nonempty := by
            by_contra hemp
            dsimp only [vT] at hy2
            simp only [hemp, ↓reduceDIte] at hy2
            have h0 : (0 : ℝ) ≤ (rH h : ℝ) := Nat.cast_nonneg _
            linarith
          dsimp only [hL, hR] at hx1 hx2
          simp only [hnV, ↓reduceDIte] at hx1 hx2
          dsimp only [vB, vT] at hy1 hy2
          simp only [hnH, ↓reduceDIte] at hy1 hy2
          obtain ⟨v₁, hv₁, hv₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hnV)
          obtain ⟨v₂, hv₂, hv₂_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hnV)
          obtain ⟨h₁, hh₁, hh₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hnH)
          obtain ⟨h₂, hh₂, hh₂_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hnH)
          have hle_nat : ∀ a b : ℕ, (a : ℝ) - 1 / 4 ≤ (b : ℝ) → a ≤ b := by
            intro a b hab
            by_contra hlt
            have : (b + 1 : ℕ) ≤ a := by omega
            have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
            linarith
          have hle_nat2 : ∀ a b : ℕ, (a : ℝ) ≤ (b : ℝ) + 1 / 4 → a ≤ b := by
            intro a b hab
            by_contra hlt
            have : (b + 1 : ℕ) ≤ a := by omega
            have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
            linarith
          have hv1_le : σV.le v₁ v := (orderRank_le_iff σV v₁ v).mp
            (hle_nat (rV v₁) (rV v) (by rwa [hv₁_eq]))
          have hv2_le : σV.le v v₂ := (orderRank_le_iff σV v v₂).mp
            (hle_nat2 (rV v) (rV v₂) (by rwa [hv₂_eq]))
          have hh1_le : I.σH.le h₁ h := (orderRank_le_iff I.σH h₁ h).mp
            (hle_nat (rH h₁) (rH h) (by rwa [hh₁_eq]))
          have hh2_le : I.σH.le h h₂ := (orderRank_le_iff I.σH h h₂).mp
            (hle_nat2 (rH h) (rH h₂) (by rwa [hh₂_eq]))
          exact hcons h v₁ v₂ v (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
            ⟨⟨h₁, (Finset.mem_filter.mp hh₁).2, hh1_le⟩,
              ⟨h₂, (Finset.mem_filter.mp hh₂).2, hh2_le⟩⟩ hv1_le hv2_le
        · intro hadj
          have hmemV : rV v ∈ nV h :=
            Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          have hmemH : rH h ∈ nH v :=
            Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          have hnV : (nV h).Nonempty := ⟨_, hmemV⟩
          have hnH : (nH v).Nonempty := ⟨_, hmemH⟩
          dsimp only [hL, hR, vB, vT]
          simp only [hnV, hnH, ↓reduceDIte]
          have hv_lo : ((nV h).min' hnV : ℝ) ≤ (rV v : ℝ) :=
            Nat.cast_le.mpr (Finset.min'_le _ _ hmemV)
          have hv_hi : (rV v : ℝ) ≤ ((nV h).max' hnV : ℝ) :=
            Nat.cast_le.mpr (Finset.le_max' _ _ hmemV)
          have hh_lo : ((nH v).min' hnH : ℝ) ≤ (rH h : ℝ) :=
            Nat.cast_le.mpr (Finset.min'_le _ _ hmemH)
          have hh_hi : (rH h : ℝ) ≤ ((nH v).max' hnH : ℝ) :=
            Nat.cast_le.mpr (Finset.le_max' _ _ hmemH)
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    }⟩

end Papers.arxiv_2502_16621
