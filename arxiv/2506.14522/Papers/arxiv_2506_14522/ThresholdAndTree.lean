module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaipattana Juntarapomdach, Teeradej
   Kittipassorn, "Transparent Rectangle Visibility Graphs", arXiv:2506.14522,
   https://arxiv.org/abs/2506.14522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdCreation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2506_14522.Defs

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold Graphs and Trees as Transparent Rectangle Visibility Graphs

Formalizes Sections 2 and 3 of `arXiv:2506.14522` (`TRVGs.tex`),
proving under standard Lean axioms that every finite threshold graph, every finite tree, and every
finite acyclic graph (forest) is a transparent rectangle visibility graph (TRVG), together with
monotone coordinate compression and the unbounded single-vertex gluing criterion.

## Main declarations

- `isTRVG_of_isIsolated_induce_compl`, `isTRVG_of_isUniversal_induce_compl`,
  `isTRVG_of_isThresholdGraph`: isolated/universal-vertex extensions and threshold-graph TRVGs.
- `PlaneRect.mapStrictMono`, `SeesNoneInOneDir`, `seesNoneInOneDir_of_subsingleton_adj`,
  `isTRVG_sup_of_inter_eq_singleton`: monotone coordinate maps and single-vertex TRVG gluing.
- `exists_trvgGraph_starGraph`, `isTRVG_starGraph`, `isTRVG_of_isTree`,
  `isTRVG_of_forall_not_adj_compl`, `isTRVG_of_isAcyclic`: star, tree, and finite-forest TRVGs.

## Source correspondence

- `TRVGs.tex`:
  - Section 2 (`\label{secthreshold}`, lines 194–240):
    `isTRVG_of_isIsolated_induce_compl`, `isTRVG_of_isUniversal_induce_compl`,
    `isTRVG_of_isThresholdGraph` (`\label{thm:istrvg}` (i)).
  - Section 3 (`\label{sectree}`, lines 242–415): `PlaneRect.mapStrictMono`, `SeesNoneInOneDir`,
    `isTRVG_sup_of_inter_eq_singleton`,
    `seesNoneInOneDir_of_subsingleton_adj`, `exists_trvgGraph_starGraph`, `isTRVG_starGraph`,
    `isTRVG_of_isTree` (`\label{thm:istrvg}` (ii)), `isTRVG_of_isAcyclic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14522

open SimpleGraph

/-! ### Section 2: Isolated-vertex and universal-vertex extensions and threshold graphs -/

private def unitSquare : PlaneRect := ⟨0, 1, 0, 1, zero_lt_one, zero_lt_one⟩

private lemma isTRVG_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    IsTRVG G := by
  rw [isTRVG_def]
  refine ⟨fun _ ↦ unitSquare, fun a b hab ↦ absurd (Subsingleton.elim a b) hab, ?_⟩
  ext a b; exact ⟨fun h ↦ absurd (Subsingleton.elim a b) h.ne,
    fun h ↦ absurd (Subsingleton.elim a b) (trvgGraph_adj.mp h).1⟩

private lemma isTRVG_of_extend_outside_boundingBox {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} (hG' : IsTRVG (G.induce {v}ᶜ))
    (hrv : ∀ (rect₀ : ↑({v}ᶜ : Set V) → PlaneRect) (B : PlaneRect),
      IsBoundingBox rect₀ Set.univ B →
      ∃ rv : PlaneRect, B.xMax ≤ rv.xMin ∧ ∀ u : ↑({v}ᶜ : Set V), G.Adj v u.1 ↔ rv.See (rect₀ u)) :
    IsTRVG G := by
  classical
  by_cases hne : Nonempty ↑({v}ᶜ : Set V)
  · rw [isTRVG_def] at hG' ⊢; rcases hG' with ⟨rect₀, hno₀, heq₀⟩
    obtain ⟨B, hB⟩ := exists_isBoundingBox_univ_of_finite rect₀
    obtain ⟨rv, hrv_x, hrv_see⟩ := hrv rect₀ B hB
    rw [isBoundingBox_def] at hB
    let rect : V → PlaneRect := fun u ↦ if hu : u = v then rv else rect₀ ⟨u, hu⟩
    have hx_le : ∀ u : ↑({v}ᶜ : Set V), (rect₀ u).xMax ≤ rv.xMin := fun u ↦
      ((PlaneRect.covers_iff B (rect₀ u)).mp (hB.1 u (Set.mem_univ u))).2.1.trans hrv_x
    refine ⟨rect, fun a b hab ↦ ?_, ?_⟩
    · dsimp only [rect]; split_ifs with ha hb hb
      · exact absurd (ha.trans hb.symm) hab
      · exact (PlaneRect.nonOverlapping_iff _ _).mpr (Or.inr (Or.inl (hx_le ⟨b, hb⟩)))
      · exact (PlaneRect.nonOverlapping_iff _ _).mpr (Or.inl (hx_le ⟨a, ha⟩))
      · exact hno₀ (Subtype.coe_ne_coe.mp hab)
    · ext a b; rw [trvgGraph_adj]; dsimp only [rect]; split_ifs with ha hb hb
      · subst ha; subst hb; simp
      · rw [ha]; exact ⟨fun h ↦ ⟨Ne.symm hb, (hrv_see ⟨b, hb⟩).mp h⟩,
          fun ⟨_, h⟩ ↦ (hrv_see ⟨b, hb⟩).mpr h⟩
      · rw [hb]; exact ⟨fun h ↦ ⟨ha, ((hrv_see ⟨a, ha⟩).mp h.symm).symm⟩,
          fun ⟨_, h⟩ ↦ ((hrv_see ⟨a, ha⟩).mpr h.symm).symm⟩
      · have hind : G.Adj a b ↔ (G.induce {v}ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Iff.rfl
        rw [hind, heq₀, trvgGraph_adj]; simp [Subtype.ext_iff]
  · have : Subsingleton V := ⟨fun a b ↦ by
      by_contra hab; exact if ha : a = v then hne ⟨⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩⟩
        else hne ⟨⟨a, ha⟩⟩⟩
    exact isTRVG_of_subsingleton G

/-- Extending a finite TRVG by an isolated vertex `v` yields a TRVG, realized by placing the
rectangle of `v` diagonally outside a bounding box of the remaining vertices. -/
theorem isTRVG_of_isIsolated_induce_compl {V : Type*} [Finite V] {G : SimpleGraph V} {v : V}
    (hv : G.IsIsolated v) (hG' : IsTRVG (G.induce {v}ᶜ)) : IsTRVG G :=
  isTRVG_of_extend_outside_boundingBox hG' fun rect₀ B hB ↦ by
    rw [isBoundingBox_def] at hB
    refine ⟨⟨B.xMax, B.xMax + 1, B.yMax, B.yMax + 1, by linarith, by linarith⟩, le_rfl, fun u ↦ ?_⟩
    have hc := (PlaneRect.covers_iff B (rect₀ u)).mp (hB.1 u (Set.mem_univ u))
    rw [PlaneRect.see_iff]; exact ⟨fun h ↦ absurd h (hv u.1), fun h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> linarith⟩

/-- Extending a finite TRVG by a universal vertex `v` yields a TRVG, realized by placing the
rectangle of `v` along one full vertical side `[B.xMax, B.xMax + 1] × [B.yMin, B.yMax]` of a
bounding box `B` of the remaining vertices. -/
theorem isTRVG_of_isUniversal_induce_compl {V : Type*} [Finite V] {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) (hG' : IsTRVG (G.induce {v}ᶜ)) : IsTRVG G :=
  isTRVG_of_extend_outside_boundingBox hG' fun rect₀ B hB ↦ by
    rw [isBoundingBox_def] at hB
    refine ⟨⟨B.xMax, B.xMax + 1, B.yMin, B.yMax, by linarith, B.hy⟩, le_rfl, fun u ↦ ?_⟩
    have hc := (PlaneRect.covers_iff B (rect₀ u)).mp (hB.1 u (Set.mem_univ u))
    have huh := (rect₀ u).hy; rw [PlaneRect.see_iff]
    exact ⟨fun _ ↦ Or.inl ⟨by dsimp; linarith, by dsimp; linarith⟩, fun _ ↦ hv (Ne.symm u.2)⟩

private lemma isTRVG_of_isThresholdGraph_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V ≤ n → G.IsThresholdGraph → IsTRVG G
  | 0, V, _, G, hn, _ => by
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      exact isTRVG_of_subsingleton G
  | n + 1, V, _, G, hn, hG => by
      classical
      by_cases hempty : IsEmpty V
      · exact isTRVG_of_subsingleton G
      · have : Nonempty V := not_isEmpty_iff.mp hempty
        obtain ⟨hP4, hC4, h2K2⟩ := isThresholdGraph_iff_isEmpty_forbidden.mp hG
        obtain ⟨v, hv⟩ := exists_isolated_or_isUniversal_of_isEmpty_forbidden hP4 hC4 h2K2
        have hlt : Fintype.card ↑({v}ᶜ : Set V) < Fintype.card V :=
          Fintype.card_subtype_lt (show ¬ (v ∈ ({v}ᶜ : Set V)) by simp)
        have hG' := isTRVG_of_isThresholdGraph_aux n (by omega) (hG.induce {v}ᶜ)
        exact hv.elim (fun hiso ↦ isTRVG_of_isIsolated_induce_compl hiso hG')
          (fun huniv ↦ isTRVG_of_isUniversal_induce_compl huniv hG')

/-- Every finite threshold graph is a transparent rectangle visibility graph. -/
theorem isTRVG_of_isThresholdGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) : IsTRVG G := by
  cases nonempty_fintype V; exact isTRVG_of_isThresholdGraph_aux (Fintype.card V) le_rfl hG

/-! ### Section 3: Strictly monotone coordinate compression and single-vertex gluing -/

namespace PlaneRect

/-- Coordinatewise transformation of a plane rectangle under strictly monotone horizontal and
vertical functions `fx, fy : ℝ → ℝ`. -/
def mapStrictMono (fx fy : ℝ → ℝ) (hfx : StrictMono fx) (hfy : StrictMono fy)
    (R : PlaneRect) : PlaneRect :=
  ⟨fx R.xMin, fx R.xMax, fy R.yMin, fy R.yMax, hfx R.hx, hfy R.hy⟩

@[simp] lemma mapStrictMono_xMin (fx fy : ℝ → ℝ) (hfx : StrictMono fx) (hfy : StrictMono fy)
    (R : PlaneRect) : (R.mapStrictMono fx fy hfx hfy).xMin = fx R.xMin := by rfl

@[simp] lemma mapStrictMono_xMax (fx fy : ℝ → ℝ) (hfx : StrictMono fx) (hfy : StrictMono fy)
    (R : PlaneRect) : (R.mapStrictMono fx fy hfx hfy).xMax = fx R.xMax := by rfl

@[simp] lemma mapStrictMono_yMin (fx fy : ℝ → ℝ) (hfx : StrictMono fx) (hfy : StrictMono fy)
    (R : PlaneRect) : (R.mapStrictMono fx fy hfx hfy).yMin = fy R.yMin := by rfl

@[simp] lemma mapStrictMono_yMax (fx fy : ℝ → ℝ) (hfx : StrictMono fx) (hfy : StrictMono fy)
    (R : PlaneRect) : (R.mapStrictMono fx fy hfx hfy).yMax = fy R.yMax := by rfl

/-- Strictly monotone coordinatewise maps preserve `PlaneRect.NonOverlapping`. -/
theorem nonOverlapping_mapStrictMono_iff {fx fy : ℝ → ℝ} (hfx : StrictMono fx)
    (hfy : StrictMono fy) (R S : PlaneRect) :
    (R.mapStrictMono fx fy hfx hfy).NonOverlapping (S.mapStrictMono fx fy hfx hfy) ↔
      R.NonOverlapping S := by
  simp only [nonOverlapping_iff, mapStrictMono_xMin, mapStrictMono_xMax, mapStrictMono_yMin,
    mapStrictMono_yMax, hfx.le_iff_le, hfy.le_iff_le]

/-- Strictly monotone coordinatewise maps preserve `PlaneRect.SeeHoriz`. -/
theorem seeHoriz_mapStrictMono_iff {fx fy : ℝ → ℝ} (hfx : StrictMono fx)
    (hfy : StrictMono fy) (R S : PlaneRect) :
    (R.mapStrictMono fx fy hfx hfy).SeeHoriz (S.mapStrictMono fx fy hfx hfy) ↔ R.SeeHoriz S := by
  simp only [seeHoriz_iff, mapStrictMono_yMin, mapStrictMono_yMax, hfy.lt_iff_lt]

/-- Strictly monotone coordinatewise maps preserve `PlaneRect.SeeVert`. -/
theorem seeVert_mapStrictMono_iff {fx fy : ℝ → ℝ} (hfx : StrictMono fx)
    (hfy : StrictMono fy) (R S : PlaneRect) :
    (R.mapStrictMono fx fy hfx hfy).SeeVert (S.mapStrictMono fx fy hfx hfy) ↔ R.SeeVert S := by
  simp only [seeVert_iff, mapStrictMono_xMin, mapStrictMono_xMax, hfx.lt_iff_lt]

/-- Strictly monotone coordinatewise maps preserve `PlaneRect.See`. -/
theorem see_mapStrictMono_iff {fx fy : ℝ → ℝ} (hfx : StrictMono fx)
    (hfy : StrictMono fy) (R S : PlaneRect) :
    (R.mapStrictMono fx fy hfx hfy).See (S.mapStrictMono fx fy hfx hfy) ↔ R.See S := by
  rw [see_def, see_def, seeHoriz_mapStrictMono_iff, seeVert_mapStrictMono_iff]

end PlaneRect

private noncomputable def unitCompress (t : ℝ) : ℝ := t / (|t| + 1)

private lemma strictMono_unitCompress : StrictMono unitCompress := by
  intro a b hab; dsimp only [unitCompress]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 a with ha0 | ha0 <;> rcases le_total 0 b with hb0 | hb0
  · rw [abs_of_nonneg ha0, abs_of_nonneg hb0]; linarith
  · linarith
  · linarith [mul_nonpos_of_nonpos_of_nonneg ha0 (abs_nonneg b), mul_nonneg hb0 (abs_nonneg a)]
  · rw [abs_of_nonpos ha0, abs_of_nonpos hb0]; linarith

private lemma unitCompress_mem_Ioo (t : ℝ) :
    -1 < unitCompress t ∧ unitCompress t < 1 := by
  dsimp only [unitCompress]; have ht : 0 < |t| + 1 := by positivity
  exact ⟨(lt_div_iff₀ ht).mpr (by linarith [neg_abs_le t]),
    (div_lt_iff₀ ht).mpr (by linarith [le_abs_self t])⟩

/-- In a plane rectangle family `rect`, vertex `v` sees no other vertex of `U` in at least one
coordinate direction (either horizontally or vertically). -/
def SeesNoneInOneDir {V : Type*} (rect : V → PlaneRect) (U : Set V) (v : V) : Prop :=
  (∀ u ∈ U, u ≠ v → ¬ (rect v).SeeHoriz (rect u)) ∨
    (∀ u ∈ U, u ≠ v → ¬ (rect v).SeeVert (rect u))

/-- Definitional unfolding of `SeesNoneInOneDir`. -/
lemma seesNoneInOneDir_def {V : Type*} (rect : V → PlaneRect) (U : Set V) (v : V) :
    SeesNoneInOneDir rect U v =
      ((∀ u ∈ U, u ≠ v → ¬ (rect v).SeeHoriz (rect u)) ∨
        (∀ u ∈ U, u ≠ v → ¬ (rect v).SeeVert (rect u))) := by rfl

@[simp] theorem seesNoneInOneDir_iff {V : Type*} {rect : V → PlaneRect} {U : Set V} {v : V} :
    SeesNoneInOneDir rect U v ↔
      (∀ u ∈ U, u ≠ v → ¬ (rect v).SeeHoriz (rect u)) ∨
        (∀ u ∈ U, u ≠ v → ¬ (rect v).SeeVert (rect u)) := by rfl

/-- If `v` is adjacent in `trvgGraph rect` to at most one vertex of `U` under a pairwise
non-overlapping rectangle representation `rect`, then `rect v` sees no other rectangle of `U` in
at least one direction. -/
theorem seesNoneInOneDir_of_subsingleton_adj {V : Type*} {rect : V → PlaneRect}
    (hno : Pairwise (fun a b ↦ (rect a).NonOverlapping (rect b))) {U : Set V} {v : V}
    (hsub : ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      (trvgGraph rect).Adj v u₁ → (trvgGraph rect).Adj v u₂ → u₁ = u₂) :
    SeesNoneInOneDir rect U v := by
  rw [seesNoneInOneDir_iff]
  by_cases hex : ∃ u₀ ∈ U, (trvgGraph rect).Adj v u₀
  · rcases hex with ⟨u₀, hu₀U, hadj₀⟩
    have hvne : v ≠ u₀ := (trvgGraph_adj.mp hadj₀).1
    by_cases hh : (rect v).SeeHoriz (rect u₀)
    · right; intro u huU huv hvu
      have hu_eq := hsub u huU u₀ hu₀U
        (trvgGraph_adj.mpr ⟨huv.symm, (PlaneRect.see_def _ _).mpr (Or.inr hvu)⟩) hadj₀
      exact PlaneRect.not_seeVert_of_nonOverlapping_of_seeHoriz (hno hvne) hh (hu_eq ▸ hvu)
    · left; intro u huU huv hhu
      have hu_eq := hsub u huU u₀ hu₀U
        (trvgGraph_adj.mpr ⟨huv.symm, (PlaneRect.see_def _ _).mpr (Or.inl hhu)⟩) hadj₀
      exact hh (hu_eq ▸ hhu)
  · push Not at hex; exact Or.inl fun u huU huv hhu ↦
      hex u huU (trvgGraph_adj.mpr ⟨huv.symm, (PlaneRect.see_def _ _).mpr (Or.inl hhu)⟩)

private lemma inv_sub_mul_end {a b : ℝ} (h : a < b) :
    1 / (b - a) * b + -(1 / (b - a)) * a = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
  rw [show 1 / (b - a) * b + -(1 / (b - a)) * a = (b - a) / (b - a) by ring, div_self hne]

private lemma affine_unitCompress_le {a c : ℝ} (ha : 0 < a) (b : ℝ) (hc : 0 ≤ c) (t : ℝ) :
    -(a + |b| + c) ≤ a * unitCompress t + b ∧ a * unitCompress t + b ≤ a + |b| + c := by
  have h := unitCompress_mem_Ioo t; have hb1 := neg_abs_le b; have hb2 := le_abs_self b
  exact ⟨by nlinarith, by nlinarith⟩

private lemma normalize_noSeeHoriz {W : Type*} {rect : W → PlaneRect}
    (hno : Pairwise (fun a b ↦ (rect a).NonOverlapping (rect b))) {w₀ : W}
    (hdir : SeesNoneInOneDir rect Set.univ w₀) :
    ∃ (r : W → PlaneRect) (M : ℝ), 0 ≤ M ∧
      Pairwise (fun a b ↦ (r a).NonOverlapping (r b)) ∧ trvgGraph r = trvgGraph rect ∧
      r w₀ = unitSquare ∧ (∀ w : W, w ≠ w₀ → ¬ (r w₀).SeeHoriz (r w)) ∧
      (∀ w : W, -M ≤ (r w).xMin ∧ (r w).xMax ≤ M ∧ -M ≤ (r w).yMin ∧ (r w).yMax ≤ M) := by
  rw [seesNoneInOneDir_iff] at hdir
  obtain ⟨r₁, hno₁, hgr₁, hh₁⟩ :
      ∃ r₁ : W → PlaneRect, Pairwise (fun a b ↦ (r₁ a).NonOverlapping (r₁ b)) ∧
        trvgGraph r₁ = trvgGraph rect ∧ ∀ w : W, w ≠ w₀ → ¬ (r₁ w₀).SeeHoriz (r₁ w) := by
    rcases hdir with hh | hv
    · exact ⟨rect, hno, rfl, fun w hw ↦ hh w (Set.mem_univ w) hw⟩
    · refine ⟨fun w ↦ (rect w).rot90,
        fun a b hab ↦ (PlaneRect.nonOverlapping_rot90_iff _ _).mpr (hno hab),
        by ext a b; simp [PlaneRect.see_rot90_iff], fun w hw ↦ ?_⟩
      rw [PlaneRect.seeHoriz_rot90_iff]; exact hv w (Set.mem_univ w) hw
  let r₂ : W → PlaneRect := fun w ↦
    (r₁ w).mapStrictMono unitCompress unitCompress strictMono_unitCompress strictMono_unitCompress
  let ax : ℝ := 1 / ((r₂ w₀).xMax - (r₂ w₀).xMin); let bx : ℝ := -ax * (r₂ w₀).xMin
  let ay : ℝ := 1 / ((r₂ w₀).yMax - (r₂ w₀).yMin); let by_ : ℝ := -ay * (r₂ w₀).yMin
  have hax : 0 < ax := div_pos zero_lt_one (sub_pos.mpr (r₂ w₀).hx)
  have hay : 0 < ay := div_pos zero_lt_one (sub_pos.mpr (r₂ w₀).hy)
  let r₃ : W → PlaneRect := fun w ↦ (r₂ w).affine ax bx ay by_ hax hay
  let M : ℝ := ax + |bx| + (ay + |by_|)
  refine ⟨r₃, M, by positivity, fun a b hab ↦ ?_, ?_, ?_, fun w hw ↦ ?_, fun w ↦ ?_⟩
  · simpa only [r₃, r₂, PlaneRect.nonOverlapping_affine_iff,
      PlaneRect.nonOverlapping_mapStrictMono_iff] using hno₁ hab
  · rw [← hgr₁]; ext a b
    simp only [trvgGraph_adj, r₃, r₂, PlaneRect.see_affine_iff, PlaneRect.see_mapStrictMono_iff]
  · ext
    · simp only [r₃, bx, unitSquare, PlaneRect.affine_xMin]; ring
    · simp only [r₃, ax, bx, unitSquare, PlaneRect.affine_xMax]; exact inv_sub_mul_end (r₂ w₀).hx
    · simp only [r₃, by_, unitSquare, PlaneRect.affine_yMin]; ring
    · simp only [r₃, ay, by_, unitSquare, PlaneRect.affine_yMax]; exact inv_sub_mul_end (r₂ w₀).hy
  · simpa only [r₃, r₂, PlaneRect.seeHoriz_affine_iff, PlaneRect.seeHoriz_mapStrictMono_iff]
      using hh₁ w hw
  · have hx1 := affine_unitCompress_le hax bx (by positivity : 0 ≤ ay + |by_|) (r₁ w).xMin
    have hx2 := affine_unitCompress_le hax bx (by positivity : 0 ≤ ay + |by_|) (r₁ w).xMax
    have hy1 := affine_unitCompress_le hay by_ (by positivity : 0 ≤ ax + |bx|) (r₁ w).yMin
    have hy2 := affine_unitCompress_le hay by_ (by positivity : 0 ≤ ax + |bx|) (r₁ w).yMax
    simp only [r₃, r₂, M, PlaneRect.affine_xMin, PlaneRect.affine_xMax, PlaneRect.affine_yMin,
      PlaneRect.affine_yMax, PlaneRect.mapStrictMono_xMin, PlaneRect.mapStrictMono_xMax,
      PlaneRect.mapStrictMono_yMin, PlaneRect.mapStrictMono_yMax]
    exact ⟨hx1.1, hx2.2, by linarith [hy1.1], by linarith [hy2.2]⟩

private noncomputable def vertOffset {W : Type*} [DecidableEq W] (w₀ : W) (S : ℝ)
    (r : W → PlaneRect) (w : W) : ℝ :=
  if w = w₀ then 0 else if (r w).yMax ≤ 0 then -S else S

private noncomputable def shiftVertFam {W : Type*} [DecidableEq W] (w₀ : W) (S : ℝ)
    (r : W → PlaneRect) (w : W) : PlaneRect :=
  (r w).affine 1 0 1 (vertOffset w₀ S r w) zero_lt_one zero_lt_one

private noncomputable def rot90Unit (R : PlaneRect) : PlaneRect :=
  R.rot90.affine 1 1 1 0 zero_lt_one zero_lt_one

private lemma one_le_yMin_of_not_yMax_le_zero {R : PlaneRect} (h : ¬ unitSquare.SeeHoriz R)
    (hy : ¬ R.yMax ≤ 0) : 1 ≤ R.yMin := by
  rw [PlaneRect.seeHoriz_iff] at h; dsimp only [unitSquare] at h; push Not at h
  exact h (lt_of_not_ge hy)

private lemma yMax_le_yMin_of_vertOffset_lt {W : Type*} [DecidableEq W] {r : W → PlaneRect}
    {w₀ : W} (hw₀ : r w₀ = unitSquare) (hh : ∀ w : W, w ≠ w₀ → ¬ (r w₀).SeeHoriz (r w))
    {S : ℝ} (hS : 0 < S) {a b : W} (hlt : vertOffset w₀ S r a < vertOffset w₀ S r b) :
    (r a).yMax ≤ (r b).yMin := by
  have hh' : ∀ w : W, w ≠ w₀ → ¬ unitSquare.SeeHoriz (r w) := fun w hw ↦ hw₀ ▸ hh w hw
  by_cases ha : a = w₀ <;> by_cases hb : b = w₀
  · subst ha; subst hb; simp [vertOffset] at hlt
  · subst ha; simp only [vertOffset, ↓reduceIte, hb] at hlt; split_ifs at hlt with hyb
    · linarith
    · rw [hw₀]; exact one_le_yMin_of_not_yMax_le_zero (hh' b hb) hyb
  · subst hb; simp only [vertOffset, ↓reduceIte, ha] at hlt; split_ifs at hlt with hya
    · rw [hw₀]; exact hya
    · linarith
  · simp only [vertOffset, ha, hb, ↓reduceIte] at hlt
    split_ifs at hlt with hya hyb hyb <;> try linarith
    linarith [one_le_yMin_of_not_yMax_le_zero (hh' b hb) hyb]

private lemma shiftVertFam_preserves {W : Type*} [DecidableEq W] {r : W → PlaneRect}
    {w₀ : W} (hw₀ : r w₀ = unitSquare) (hh : ∀ w : W, w ≠ w₀ → ¬ (r w₀).SeeHoriz (r w))
    {S : ℝ} (hS : 0 < S) (a b : W) :
    ((shiftVertFam w₀ S r a).NonOverlapping (shiftVertFam w₀ S r b) ↔
        (r a).NonOverlapping (r b)) ∧
      ((shiftVertFam w₀ S r a).See (shiftVertFam w₀ S r b) ↔ (r a).See (r b)) := by
  have hvert : (shiftVertFam w₀ S r a).SeeVert (shiftVertFam w₀ S r b) ↔ (r a).SeeVert (r b) := by
    simp [shiftVertFam, PlaneRect.seeVert_iff]
  suffices hmain : ((shiftVertFam w₀ S r a).NonOverlapping (shiftVertFam w₀ S r b) ↔
        (r a).NonOverlapping (r b)) ∧
      ((shiftVertFam w₀ S r a).SeeHoriz (shiftVertFam w₀ S r b) ↔ (r a).SeeHoriz (r b)) from
    ⟨hmain.1, by rw [PlaneRect.see_def, PlaneRect.see_def, hmain.2, hvert]⟩
  rcases lt_trichotomy (vertOffset w₀ S r a) (vertOffset w₀ S r b) with hlt | heq | hgt
  · have hle := yMax_le_yMin_of_vertOffset_lt hw₀ hh hS hlt
    simp only [PlaneRect.nonOverlapping_iff, PlaneRect.seeHoriz_iff, shiftVertFam,
      PlaneRect.affine_yMin, PlaneRect.affine_yMax, one_mul]
    exact ⟨⟨fun _ ↦ Or.inr (Or.inr (Or.inl hle)), fun _ ↦ Or.inr (Or.inr (Or.inl (by linarith)))⟩,
      ⟨fun ⟨_, h2⟩ ↦ by linarith, fun ⟨_, h2⟩ ↦ by linarith⟩⟩
  · dsimp only [shiftVertFam]; rw [heq]
    exact ⟨PlaneRect.nonOverlapping_affine_iff zero_lt_one zero_lt_one _ _,
      PlaneRect.seeHoriz_affine_iff zero_lt_one zero_lt_one _ _⟩
  · have hle := yMax_le_yMin_of_vertOffset_lt hw₀ hh hS hgt
    simp only [PlaneRect.nonOverlapping_iff, PlaneRect.seeHoriz_iff, shiftVertFam,
      PlaneRect.affine_yMin, PlaneRect.affine_yMax, one_mul]
    exact ⟨⟨fun _ ↦ Or.inr (Or.inr (Or.inr hle)), fun _ ↦ Or.inr (Or.inr (Or.inr (by linarith)))⟩,
      ⟨fun ⟨h1, _⟩ ↦ by linarith, fun ⟨h1, _⟩ ↦ by linarith⟩⟩

/-- Single-vertex TRVG gluing criterion: if `V₁ ∪ V₂ = Set.univ`, `V₁ ∩ V₂ = {v}`, `G₁` and `G₂`
are supported on `V₁` and `V₂` respectively, and both `G₁.induce V₁` and `G₂.induce V₂` admit TRVG
representations in which `v` sees no other vertex in at least one coordinate direction, then
`G₁ ⊔ G₂` is a TRVG (without requiring `V` to be finite). -/
theorem isTRVG_sup_of_inter_eq_singleton {V : Type*} {G₁ G₂ : SimpleGraph V}
    {V₁ V₂ : Set V} {v : V}
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {v})
    (hsupp₁ : ∀ a b, G₁.Adj a b → a ∈ V₁ ∧ b ∈ V₁)
    (hsupp₂ : ∀ a b, G₂.Adj a b → a ∈ V₂ ∧ b ∈ V₂)
    (h₁ : ∃ rect₁ : ↑V₁ → PlaneRect,
      Pairwise (fun a b ↦ (rect₁ a).NonOverlapping (rect₁ b)) ∧ G₁.induce V₁ = trvgGraph rect₁ ∧
      ∀ v₁ : ↑V₁, v₁.1 = v → SeesNoneInOneDir rect₁ Set.univ v₁)
    (h₂ : ∃ rect₂ : ↑V₂ → PlaneRect,
      Pairwise (fun a b ↦ (rect₂ a).NonOverlapping (rect₂ b)) ∧ G₂.induce V₂ = trvgGraph rect₂ ∧
      ∀ v₂ : ↑V₂, v₂.1 = v → SeesNoneInOneDir rect₂ Set.univ v₂) :
    IsTRVG (G₁ ⊔ G₂) := by
  classical
  have hv_mem : v ∈ V₁ ∩ V₂ := hinter ▸ Set.mem_singleton v
  have hv₁ : v ∈ V₁ := hv_mem.1; have hv₂ : v ∈ V₂ := hv_mem.2
  have heq_v : ∀ u : V, u ∈ V₁ → u ∈ V₂ → u = v := fun u hu₁ hu₂ ↦
    Set.mem_singleton_iff.mp (hinter ▸ ⟨hu₁, hu₂⟩)
  have hmem₂_of_not₁ : ∀ u : V, u ∉ V₁ → u ∈ V₂ := fun u hu ↦
    (hunion ▸ Set.mem_univ u : u ∈ V₁ ∪ V₂).resolve_left hu
  rcases h₁ with ⟨rect₁₀, hno₁₀, heq₁₀, hdir₁₀⟩; rcases h₂ with ⟨rect₂₀, hno₂₀, heq₂₀, hdir₂₀⟩
  obtain ⟨r₁, M₁, hM₁, hno₁, hgr₁, hw₁, hh₁, hbnd₁⟩ :=
    normalize_noSeeHoriz hno₁₀ (hdir₁₀ ⟨v, hv₁⟩ rfl)
  obtain ⟨r₂, M₂, hM₂, hno₂, hgr₂, hw₂, hh₂, hbnd₂⟩ :=
    normalize_noSeeHoriz hno₂₀ (hdir₂₀ ⟨v, hv₂⟩ rfl)
  let S₁ : ℝ := M₁ + 2; let S₂ : ℝ := M₂ + 2
  have hS₁ : 0 < S₁ := by linarith
  have hS₂ : 0 < S₂ := by linarith
  let f₁ : ↑V₁ → PlaneRect := shiftVertFam ⟨v, hv₁⟩ S₂ r₁
  let f₂ : ↑V₂ → PlaneRect := shiftVertFam ⟨v, hv₂⟩ S₁ r₂
  let rect : V → PlaneRect := fun u ↦
    if hu₁ : u ∈ V₁ then f₁ ⟨u, hu₁⟩ else rot90Unit (f₂ ⟨u, hmem₂_of_not₁ u hu₁⟩)
  have hrect_V₁ : ∀ u (hu : u ∈ V₁), rect u = f₁ ⟨u, hu⟩ := fun u hu ↦ by simp [rect, hu]
  have hrect_V₂ : ∀ u (hu : u ∈ V₂), rect u = rot90Unit (f₂ ⟨u, hu⟩) := by
    intro u hu; dsimp only [rect]; split_ifs with hu₁
    · have huv : u = v := heq_v u hu₁ hu
      rw [show (⟨u, hu₁⟩ : ↑V₁) = ⟨v, hv₁⟩ from Subtype.ext huv,
        show (⟨u, hu⟩ : ↑V₂) = ⟨v, hv₂⟩ from Subtype.ext huv]
      ext <;> simp [rot90Unit, f₁, f₂, shiftVertFam, vertOffset, hw₁, hw₂, unitSquare]
    · rfl
  have hcross : ∀ a (ha : a ∈ V₁), a ∉ V₂ → ∀ b (hb : b ∈ V₂), b ∉ V₁ →
      (rect a).NonOverlapping (rect b) ∧ ((G₁ ⊔ G₂).Adj a b ↔ (rect a).See (rect b)) := by
    intro a ha ha₂ b hb hb₁
    have ha_ne : (⟨a, ha⟩ : ↑V₁) ≠ ⟨v, hv₁⟩ := fun h ↦ by
      have heq : a = v := Subtype.ext_iff.mp h; exact ha₂ (heq ▸ hv₂)
    have hb_ne : (⟨b, hb⟩ : ↑V₂) ≠ ⟨v, hv₂⟩ := fun h ↦ by
      have heq : b = v := Subtype.ext_iff.mp h; exact hb₁ (heq ▸ hv₁)
    have hn₁ : ¬ G₁.Adj a b := fun h ↦ hb₁ (hsupp₁ a b h).2
    have hn₂ : ¬ G₂.Adj a b := fun h ↦ ha₂ (hsupp₂ a b h).1
    obtain ⟨hba1, hba2, _, _⟩ := hbnd₁ ⟨a, ha⟩; obtain ⟨hbb1, hbb2, _, _⟩ := hbnd₂ ⟨b, hb⟩
    suffices hsep : (rect a).NonOverlapping (rect b) ∧ ¬ (rect a).See (rect b) from
      ⟨hsep.1, by simp [sup_adj, hn₁, hn₂, hsep.2]⟩
    rw [hrect_V₁ a ha, hrect_V₂ b hb, PlaneRect.nonOverlapping_iff, PlaneRect.see_iff]
    simp only [rot90Unit, f₁, f₂, shiftVertFam, vertOffset, ha_ne, hb_ne, ↓reduceIte,
      PlaneRect.affine_xMin, PlaneRect.affine_xMax, PlaneRect.affine_yMin, PlaneRect.affine_yMax,
      PlaneRect.rot90_xMin, PlaneRect.rot90_xMax, PlaneRect.rot90_yMin, PlaneRect.rot90_yMax,
      one_mul, add_zero, S₁, S₂]
    by_cases hya : (r₁ ⟨a, ha⟩).yMax ≤ 0 <;> by_cases hyb : (r₂ ⟨b, hb⟩).yMax ≤ 0 <;>
      simp only [hya, hyb, ↓reduceIte]
    · exact ⟨Or.inr (Or.inr (Or.inl (by linarith))), by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith⟩
    · have := one_le_yMin_of_not_yMax_le_zero (hw₂ ▸ hh₂ ⟨b, hb⟩ hb_ne) hyb
      exact ⟨Or.inr (Or.inr (Or.inl (by linarith))), by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith⟩
    · have := one_le_yMin_of_not_yMax_le_zero (hw₁ ▸ hh₁ ⟨a, ha⟩ ha_ne) hya
      exact ⟨Or.inr (Or.inr (Or.inr (by linarith))), by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith⟩
    · have := one_le_yMin_of_not_yMax_le_zero (hw₁ ▸ hh₁ ⟨a, ha⟩ ha_ne) hya
      have := one_le_yMin_of_not_yMax_le_zero (hw₂ ▸ hh₂ ⟨b, hb⟩ hb_ne) hyb
      exact ⟨Or.inr (Or.inr (Or.inr (by linarith))), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith⟩
  have hpair : ∀ a b : V, a ≠ b →
      (rect a).NonOverlapping (rect b) ∧ ((G₁ ⊔ G₂).Adj a b ↔ (rect a).See (rect b)) := by
    intro a b hab
    by_cases hboth₁ : a ∈ V₁ ∧ b ∈ V₁
    · rcases hboth₁ with ⟨ha₁, hb₁⟩
      have hab' : (⟨a, ha₁⟩ : ↑V₁) ≠ ⟨b, hb₁⟩ := Subtype.coe_ne_coe.mp hab
      have hp := shiftVertFam_preserves hw₁ hh₁ hS₂ ⟨a, ha₁⟩ ⟨b, hb₁⟩
      have hn₂ : ¬ G₂.Adj a b := fun h ↦
        hab ((heq_v a ha₁ (hsupp₂ a b h).1).trans (heq_v b hb₁ (hsupp₂ a b h).2).symm)
      have hind : G₁.Adj a b ↔ (G₁.induce V₁).Adj ⟨a, ha₁⟩ ⟨b, hb₁⟩ := Iff.rfl
      rw [hrect_V₁ a ha₁, hrect_V₁ b hb₁, sup_adj, hind, heq₁₀, ← hgr₁, trvgGraph_adj]
      exact ⟨hp.1.mpr (hno₁ hab'), by simp [hn₂, hab', f₁, hp.2]⟩
    · by_cases hboth₂ : a ∈ V₂ ∧ b ∈ V₂
      · rcases hboth₂ with ⟨ha₂, hb₂⟩
        have hab' : (⟨a, ha₂⟩ : ↑V₂) ≠ ⟨b, hb₂⟩ := Subtype.coe_ne_coe.mp hab
        have hp := shiftVertFam_preserves hw₂ hh₂ hS₁ ⟨a, ha₂⟩ ⟨b, hb₂⟩
        have hn₁ : ¬ G₁.Adj a b := fun h ↦
          hab ((heq_v a (hsupp₁ a b h).1 ha₂).trans (heq_v b (hsupp₁ a b h).2 hb₂).symm)
        have hind : G₂.Adj a b ↔ (G₂.induce V₂).Adj ⟨a, ha₂⟩ ⟨b, hb₂⟩ := Iff.rfl
        rw [hrect_V₂ a ha₂, hrect_V₂ b hb₂, sup_adj, hind, heq₂₀, ← hgr₂, trvgGraph_adj]
        dsimp only [rot90Unit, f₂]
        rw [PlaneRect.nonOverlapping_affine_iff, PlaneRect.nonOverlapping_rot90_iff,
          PlaneRect.see_affine_iff, PlaneRect.see_rot90_iff]
        exact ⟨hp.1.mpr (hno₂ hab'), by simp [hn₁, hab', hp.2]⟩
      · by_cases ha₁ : a ∈ V₁
        · have hb₁ : b ∉ V₁ := fun hb₁ ↦ hboth₁ ⟨ha₁, hb₁⟩
          have hb₂ : b ∈ V₂ := hmem₂_of_not₁ b hb₁
          exact hcross a ha₁ (fun ha₂ ↦ hboth₂ ⟨ha₂, hb₂⟩) b hb₂ hb₁
        · have ha₂ : a ∈ V₂ := hmem₂_of_not₁ a ha₁
          have hb₂ : b ∉ V₂ := fun hb₂ ↦ hboth₂ ⟨ha₂, hb₂⟩
          have hb₁ : b ∈ V₁ := by by_contra h; exact hb₂ (hmem₂_of_not₁ b h)
          obtain ⟨hc1, hc2⟩ := hcross b hb₁ hb₂ a ha₂ ha₁
          exact ⟨hc1.symm, ⟨fun h ↦ (hc2.mp h.symm).symm, fun h ↦ (hc2.mpr h.symm).symm⟩⟩
  rw [isTRVG_def]; refine ⟨rect, fun a b hab ↦ (hpair a b hab).1, ?_⟩
  ext a b; by_cases hab : a = b
  · subst hab; simp
  · simp [trvgGraph_adj, hab, (hpair a b hab).2]

/-! ### Section 3: Star representations, trees, and finite forests -/

/-- Every finite star graph `starGraph r` admits a TRVG representation in which no two distinct
rectangles see each other vertically (the center sees leaves only horizontally, and leaves are
placed strictly diagonally outside the center's horizontal strip). -/
theorem exists_trvgGraph_starGraph {V : Type*} [Finite V] (r : V) :
    ∃ rect : V → PlaneRect, Pairwise (fun a b ↦ (rect a).NonOverlapping (rect b)) ∧
      starGraph r = trvgGraph rect ∧ ∀ w u : V, u ≠ w → ¬ (rect w).SeeVert (rect u) := by
  cases nonempty_fintype V; classical
  let e := Fintype.equivFin V
  let N : ℝ := max 1 (Fintype.card V : ℝ)
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let rect : V → PlaneRect := fun u ↦
    if u = r then ⟨0, 1, 0, N, zero_lt_one, hN⟩
    else ⟨((e u).1 : ℝ) + 1, ((e u).1 : ℝ) + 2, (e u).1, ((e u).1 : ℝ) + 1,
      by linarith, by linarith⟩
  have hrel : ∀ a b : V, a ≠ b → (rect a).NonOverlapping (rect b) ∧ ¬ (rect a).SeeVert (rect b) ∧
      ((rect a).SeeHoriz (rect b) ↔ a = r ∨ b = r) := by
    intro a b hab
    rw [PlaneRect.nonOverlapping_iff, PlaneRect.seeVert_iff, PlaneRect.seeHoriz_iff]
    dsimp only [rect]; split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) hab
    · dsimp; have hlt : ((e b).1 : ℝ) + 1 ≤ Fintype.card V := by
        exact_mod_cast Nat.succ_le_of_lt (e b).isLt
      exact ⟨Or.inl (by linarith), fun ⟨_, h2⟩ ↦ by linarith, ⟨fun _ ↦ Or.inl ha,
        fun _ ↦ ⟨by positivity, by linarith [le_max_right (1 : ℝ) (Fintype.card V)]⟩⟩⟩
    · dsimp; have hlt : ((e a).1 : ℝ) + 1 ≤ Fintype.card V := by
        exact_mod_cast Nat.succ_le_of_lt (e a).isLt
      exact ⟨Or.inr (Or.inl (by linarith)), fun ⟨h1, _⟩ ↦ by linarith, ⟨fun _ ↦ Or.inr hb,
        fun _ ↦ ⟨by linarith [le_max_right (1 : ℝ) (Fintype.card V)], by positivity⟩⟩⟩
    · dsimp; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (e.injective.ne hab)) with h | h
      · have hle : ((e a).1 : ℝ) + 1 ≤ (e b).1 := by exact_mod_cast Nat.succ_le_of_lt h
        exact ⟨Or.inl (by linarith), fun ⟨_, h2⟩ ↦ by linarith,
          ⟨fun ⟨_, h2⟩ ↦ by linarith, fun hr ↦ absurd hr (not_or.mpr ⟨ha, hb⟩)⟩⟩
      · have hle : ((e b).1 : ℝ) + 1 ≤ (e a).1 := by exact_mod_cast Nat.succ_le_of_lt h
        exact ⟨Or.inr (Or.inl (by linarith)), fun ⟨h1, _⟩ ↦ by linarith,
          ⟨fun ⟨h1, _⟩ ↦ by linarith, fun hr ↦ absurd hr (not_or.mpr ⟨ha, hb⟩)⟩⟩
  refine ⟨rect, fun a b hab ↦ (hrel a b hab).1, ?_, fun w u huw ↦ (hrel w u huw.symm).2.1⟩
  ext a b; rw [starGraph_adj, trvgGraph_adj, PlaneRect.see_def]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨_, hnv, hh⟩ := hrel a b hab; simp [hab, hnv, hh]

/-- Every finite star graph `starGraph r` is a TRVG. -/
theorem isTRVG_starGraph {V : Type*} [Finite V] (r : V) : IsTRVG (starGraph r) := by
  rw [isTRVG_def]; obtain ⟨rect, hno, heq, _⟩ := exists_trvgGraph_starGraph r
  exact ⟨rect, hno, heq⟩

private def restrictToSet {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj a b := a ∈ S ∧ b ∈ S ∧ G.Adj a b
  symm := ⟨fun _ _ ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.ne_of_adj h rfl⟩

private lemma adj_of_walk_length_eq_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hq : q.length = 1) : G.Adj u v := by
  cases q with
  | nil => simp at hq
  | @cons _ _ _ huw q' => cases q' with | nil => exact huw | cons _ _ => simp at hq

private lemma eq_of_adj_of_dist_lt {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) {w p₁ p₂ : V} (h₁ : G.Adj p₁ w) (h₂ : G.Adj p₂ w)
    (hd₁ : G.dist r p₁ < G.dist r w) (hd₂ : G.dist r p₂ < G.dist r w) : p₁ = p₂ := by
  classical
  obtain ⟨q₁, hq₁, hlen₁⟩ := (hG.connected r p₁).exists_path_of_dist
  obtain ⟨q₂, hq₂, hlen₂⟩ := (hG.connected r p₂).exists_path_of_dist
  have hw₁ : w ∉ q₁.support := fun hw ↦ by
    have := (G.dist_le (q₁.takeUntil w hw)).trans (q₁.length_takeUntil_le_length hw); omega
  have hw₂ : w ∉ q₂.support := fun hw ↦ by
    have := (G.dist_le (q₂.takeUntil w hw)).trans (q₂.length_takeUntil_le_length hw); omega
  have hP := (hG.isAcyclic.subsingleton_path r w).elim ⟨q₁.concat h₁, hq₁.concat hw₁ h₁⟩
    ⟨q₂.concat h₂, hq₂.concat hw₂ h₂⟩
  exact (Walk.concat_inj (congrArg Subtype.val hP)).1

private lemma isTree_induce_compl_leaves {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {v : V} {L : Set V} (hvL : v ∉ L)
    (hleaf : ∀ w ∈ L, ∀ z : V, G.Adj w z → z = v) : (G.induce Lᶜ).IsTree := by
  classical
  have : Nonempty ↑(Lᶜ : Set V) := ⟨⟨v, hvL⟩⟩
  refine ⟨Connected.mk ?_, hG.isAcyclic.induce Lᶜ⟩
  suffices hreach : ∀ a : ↑(Lᶜ : Set V), (G.induce Lᶜ).Reachable ⟨v, hvL⟩ a from
    fun a b ↦ (hreach a).symm.trans (hreach b)
  rintro ⟨a, haL⟩; obtain ⟨p, hp, -⟩ := (hG.connected v a).exists_path_of_dist
  refine ⟨p.induce Lᶜ fun x hx hxL ↦ ?_⟩
  have hxa : x ≠ a := fun h ↦ haL (h ▸ hxL)
  let p₁ := p.takeUntil x hx; let p₂ := p.dropUntil x hx
  have hp_eq : p = p₁.append p₂ := (p.take_spec hx).symm
  cases hp₂ : p₂ with
  | nil => exact hxa (Walk.Nil.eq (hp₂ ▸ Walk.Nil.nil))
  | @cons _ y _ hxy q =>
      have hyv : y = v := hleaf x hxL y hxy
      have hnodup : (p₁.append (Walk.cons hxy q)).support.Nodup :=
        (hp_eq.trans (congrArg _ hp₂)) ▸ hp.support_nodup
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnodup
      exact hnodup.2.2 y (hyv.symm ▸ p₁.start_mem_support) y q.start_mem_support rfl

private lemma isTRVG_of_isTree_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V ≤ n → G.IsTree → IsTRVG G
  | 0, V, _, _, hn, hG =>
      absurd hG.connected.nonempty (not_nonempty_iff.mpr (Fintype.card_eq_zero_iff.mp (by omega)))
  | n + 1, V, _, G, hn, hG => by
      classical
      have : Nonempty V := hG.connected.nonempty; obtain ⟨r⟩ := ‹Nonempty V›
      obtain ⟨u, -, hmax⟩ := Finset.exists_max_image Finset.univ (G.dist r) Finset.univ_nonempty
      have hpos : ∀ x : V, x ≠ r → 0 < G.dist r x := fun x hxr ↦ Nat.pos_of_ne_zero fun h0 ↦
        hxr ((dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (hG.connected r x))).symm
      by_cases hd : G.dist r u ≤ 1
      · suffices hstar : G = starGraph r from hstar ▸ isTRVG_starGraph r
        have hadj_r : ∀ y : V, r ≠ y → G.Adj r y := fun y hry ↦ by
          obtain ⟨q, hlen⟩ := (hG.connected r y).exists_walk_length_eq_dist
          have := hpos y hry.symm; have := (hmax y (Finset.mem_univ y)).trans hd
          exact adj_of_walk_length_eq_one q (by omega)
        ext x y; rw [starGraph_adj]
        refine ⟨fun hxy ↦ ⟨hxy.ne, ?_⟩, fun ⟨hxy, h⟩ ↦ h.elim
          (fun hx ↦ hx ▸ hadj_r y (hx ▸ hxy)) (fun hy ↦ (hy ▸ hadj_r x (hy ▸ hxy.symm)).symm)⟩
        by_contra! hnr; have := hpos x hnr.1; have := hpos y hnr.2
        have := (hmax x (Finset.mem_univ x)).trans hd; have := (hmax y (Finset.mem_univ y)).trans hd
        exact hG.dist_ne_of_adj r hxy (by omega)
      · push Not at hd
        let d : ℕ := G.dist r u; have hd_gt : 1 < d := hd
        obtain ⟨q, hq, hqlen⟩ := (hG.connected r u).exists_path_of_dist
        have hqr_path : q.reverse.IsPath := hq.reverse
        have hqrev_len : q.reverse.length = d := by rw [Walk.length_reverse, hqlen]
        obtain ⟨v, p, huv, hvp, hup, q', hq'_len⟩ :
            ∃ (v p : V) (_ : G.Adj u v) (_ : G.Adj v p), u ≠ p ∧
              ∃ (q' : G.Walk p r), q'.length + 2 = d := by
          generalize q.reverse = qr at hqrev_len hqr_path
          cases qr with
          | nil => simp at hqrev_len; omega
          | @cons _ v _ huv qr1 =>
              cases qr1 with
              | nil => simp at hqrev_len; omega
              | @cons _ p _ hvp qr2 =>
                  have hnd := hqr_path.support_nodup
                  exact ⟨v, p, huv, hvp, fun h ↦ by subst h; simp at hnd, qr2,
                    by simpa [Nat.add_assoc] using hqrev_len⟩
        have hdp_le : G.dist r p ≤ d - 2 := by
          have h := G.dist_le q'.reverse; rw [Walk.length_reverse] at h; omega
        have hdu_step : d = G.dist r v + 1 ∨ G.dist r v = d + 1 :=
          hG.dist_eq_dist_add_one_of_adj r huv
        have hdv_le : G.dist r v ≤ d - 1 := by
          have h := G.dist_le (Walk.cons hvp q').reverse
          rw [Walk.length_reverse, Walk.length_cons] at h; omega
        have hdv : G.dist r v = d - 1 := by omega
        let L : Set V := {w : V | G.Adj v w ∧ w ≠ p}
        have huL : u ∈ L := ⟨huv.symm, hup⟩; have hvL : v ∉ L := fun hv ↦ G.ne_of_adj hv.1 rfl
        have hdist_L : ∀ w ∈ L, G.dist r w = d := by
          rintro w ⟨hvw, hwp⟩
          rcases hG.dist_eq_dist_add_one_of_adj r hvw with h1 | h2
          · exact absurd (eq_of_adj_of_dist_lt hG r hvw.symm hvp.symm (by omega) (by omega)) hwp
          · omega
        have hleaf : ∀ w ∈ L, ∀ z : V, G.Adj w z → z = v := by
          intro w hw z hwz; have := hdist_L w hw; have := hmax z (Finset.mem_univ z)
          have := hG.dist_eq_dist_add_one_of_adj r hwz
          exact eq_of_adj_of_dist_lt hG r hwz.symm hw.1 (by omega) (by omega)
        have hlt : Fintype.card ↑(Lᶜ : Set V) < Fintype.card V :=
          Fintype.card_subtype_lt (show ¬ (u ∈ Lᶜ) from fun h ↦ h huL)
        have hTRVG₁ := isTRVG_of_isTree_aux n (by omega) (isTree_induce_compl_leaves hG hvL hleaf)
        rw [isTRVG_def] at hTRVG₁; rcases hTRVG₁ with ⟨rect₁, hno₁, heq₁⟩
        let V₁ : Set V := Lᶜ; let V₂ : Set V := insert v L
        have hG_eq : G = restrictToSet G V₁ ⊔ restrictToSet G V₂ := by
          ext a b; rw [sup_adj]; dsimp only [restrictToSet, V₁, V₂]
          refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.2.2) (fun h2 ↦ h2.2.2)⟩
          by_cases haL : a ∈ L
          · exact Or.inr ⟨Set.mem_insert_of_mem v haL, hleaf a haL b hab ▸ Set.mem_insert v L, hab⟩
          · by_cases hbL : b ∈ L
            · exact Or.inr ⟨hleaf b hbL a hab.symm ▸ Set.mem_insert v L,
                Set.mem_insert_of_mem v hbL, hab⟩
            · exact Or.inl ⟨haL, hbL, hab⟩
        have hunion : V₁ ∪ V₂ = Set.univ :=
          Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ (em (x ∈ L)).elim (Or.inr ∘ Or.inr) Or.inl⟩
        have hinter : V₁ ∩ V₂ = {v} := by
          ext x; simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hvL, Or.inl h⟩⟩
        have hind₁ : (restrictToSet G V₁).induce V₁ = G.induce Lᶜ := by
          ext ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha, hb, h⟩⟩
        have hind₂ : (restrictToSet G V₂).induce V₂ = starGraph ⟨v, Set.mem_insert v L⟩ := by
          ext ⟨a, ha⟩ ⟨b, hb⟩; rw [starGraph_adj]
          simp only [comap_adj, Function.Embedding.coe_subtype, Subtype.ext_iff, ne_eq,
            restrictToSet]
          refine ⟨fun ⟨_, _, hab⟩ ↦ ⟨hab.ne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨ha, hb, ?_⟩⟩
          · exact ha.elim Or.inl fun haL ↦ Or.inr (hleaf a haL b hab)
          · rcases h with rfl | rfl
            · exact (hb.resolve_left (Ne.symm hne)).1
            · exact (ha.resolve_left hne).1.symm
        obtain ⟨rect₂, hno₂, heq₂, hv_vert₂⟩ :=
          exists_trvgGraph_starGraph (⟨v, Set.mem_insert v L⟩ : ↑V₂)
        rw [hG_eq]
        refine isTRVG_sup_of_inter_eq_singleton hunion hinter
          (fun _ _ h ↦ ⟨h.1, h.2.1⟩) (fun _ _ h ↦ ⟨h.1, h.2.1⟩)
          ⟨rect₁, hno₁, hind₁.trans heq₁, fun v₁ hv₁_eq ↦ ?_⟩
          ⟨rect₂, hno₂, hind₂.trans heq₂,
            fun v₂ _ ↦ seesNoneInOneDir_iff.mpr (Or.inr fun u _ huv ↦ hv_vert₂ v₂ u huv)⟩
        refine seesNoneInOneDir_of_subsingleton_adj hno₁ fun u₁ _ u₂ _ hadj₁ hadj₂ ↦ ?_
        have hv1 : v₁ = ⟨v, hvL⟩ := Subtype.ext hv₁_eq
        rw [← heq₁, hv1] at hadj₁ hadj₂
        have hp₁ : u₁.1 = p := by by_contra hup; exact u₁.2 ⟨hadj₁, hup⟩
        have hp₂ : u₂.1 = p := by by_contra hup; exact u₂.2 ⟨hadj₂, hup⟩
        exact Subtype.ext (hp₁.trans hp₂.symm)

/-- Every finite tree is a transparent rectangle visibility graph. -/
theorem isTRVG_of_isTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) : IsTRVG G := by
  cases nonempty_fintype V; exact isTRVG_of_isTree_aux (Fintype.card V) le_rfl hG

/-- Vertex-disjoint union of TRVGs: if there are no edges between `U` and `Uᶜ` and both induced
subgraphs `G.induce U` and `G.induce Uᶜ` are TRVGs, then `G` is a TRVG (realized without assuming
`[Finite V]` by compressing `U` into `(-1, 1)²` and `Uᶜ` into `(2, 4)²`). -/
theorem isTRVG_of_forall_not_adj_compl {V : Type*} {G : SimpleGraph V} {U : Set V}
    (hcut : ∀ u ∈ U, ∀ w ∉ U, ¬ G.Adj u w)
    (hU : IsTRVG (G.induce U)) (hUc : IsTRVG (G.induce Uᶜ)) : IsTRVG G := by
  classical
  rw [isTRVG_def] at hU hUc ⊢
  rcases hU with ⟨rect₁, hno₁, heq₁⟩; rcases hUc with ⟨rect₂, hno₂, heq₂⟩
  let r₁ : ↑U → PlaneRect := fun u ↦
    (rect₁ u).mapStrictMono unitCompress unitCompress
      strictMono_unitCompress strictMono_unitCompress
  let r₂ : ↑(Uᶜ : Set V) → PlaneRect := fun w ↦
    ((rect₂ w).mapStrictMono unitCompress unitCompress
      strictMono_unitCompress strictMono_unitCompress).affine 1 3 1 3 zero_lt_one zero_lt_one
  let rect : V → PlaneRect := fun x ↦ if hx : x ∈ U then r₁ ⟨x, hx⟩ else r₂ ⟨x, hx⟩
  have hsep : ∀ (u : ↑U) (w : ↑(Uᶜ : Set V)),
      (r₁ u).NonOverlapping (r₂ w) ∧ ¬ (r₁ u).See (r₂ w) := fun u w ↦ by
    have hx1 := (unitCompress_mem_Ioo (rect₁ u).xMax).2
    have hx2 := (unitCompress_mem_Ioo (rect₂ w).xMin).1
    have hy1 := (unitCompress_mem_Ioo (rect₁ u).yMax).2
    have hy2 := (unitCompress_mem_Ioo (rect₂ w).yMin).1
    rw [PlaneRect.nonOverlapping_iff, PlaneRect.see_iff]
    simp only [r₁, r₂, PlaneRect.affine_xMin, PlaneRect.affine_yMin, PlaneRect.mapStrictMono_xMin,
      PlaneRect.mapStrictMono_xMax, PlaneRect.mapStrictMono_yMin, PlaneRect.mapStrictMono_yMax]
    exact ⟨Or.inl (by linarith), fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith⟩
  refine ⟨rect, fun a b hab ↦ ?_, ?_⟩
  · dsimp only [rect]; split_ifs with ha hb hb
    · exact (PlaneRect.nonOverlapping_mapStrictMono_iff _ _ _ _).mpr
        (hno₁ (Subtype.coe_ne_coe.mp hab))
    · exact (hsep ⟨a, ha⟩ ⟨b, hb⟩).1
    · exact (hsep ⟨b, hb⟩ ⟨a, ha⟩).1.symm
    · exact (PlaneRect.nonOverlapping_affine_iff _ _ _ _).mpr
        ((PlaneRect.nonOverlapping_mapStrictMono_iff _ _ _ _).mpr
          (hno₂ (Subtype.coe_ne_coe.mp hab)))
  · ext a b; rw [trvgGraph_adj]; dsimp only [rect]; split_ifs with ha hb hb
    · have hind : G.Adj a b ↔ (G.induce U).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Iff.rfl
      rw [hind, heq₁, trvgGraph_adj]; simp [r₁, PlaneRect.see_mapStrictMono_iff, Subtype.ext_iff]
    · exact ⟨fun h ↦ absurd h (hcut a ha b hb), fun ⟨_, h⟩ ↦ absurd h (hsep ⟨a, ha⟩ ⟨b, hb⟩).2⟩
    · exact ⟨fun h ↦ absurd h.symm (hcut b hb a ha),
        fun ⟨_, h⟩ ↦ absurd h.symm (hsep ⟨b, hb⟩ ⟨a, ha⟩).2⟩
    · have hind : G.Adj a b ↔ (G.induce Uᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Iff.rfl
      rw [hind, heq₂, trvgGraph_adj]
      simp [r₂, PlaneRect.see_affine_iff, PlaneRect.see_mapStrictMono_iff, Subtype.ext_iff]

private lemma isTRVG_of_isAcyclic_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V ≤ n → G.IsAcyclic → IsTRVG G
  | 0, V, _, G, hn, _ => by
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega); exact isTRVG_of_subsingleton G
  | n + 1, V, _, G, hn, hG => by
      classical
      by_cases hempty : IsEmpty V
      · exact isTRVG_of_subsingleton G
      · have : Nonempty V := not_isEmpty_iff.mp hempty
        by_cases hconn : G.Connected
        · exact isTRVG_of_isTree ⟨hconn, hG⟩
        · obtain ⟨v₀⟩ := ‹Nonempty V›
          let U : Set V := {w : V | G.Reachable v₀ w}
          have hv₀U : v₀ ∈ U := Reachable.refl v₀
          obtain ⟨w₀, hw₀U⟩ : ∃ w₀ : V, w₀ ∉ U := by
            by_contra! hall; exact hconn (Connected.mk fun a b ↦ (hall a).symm.trans (hall b))
          have hlt₁ : Fintype.card ↑U < Fintype.card V := Fintype.card_subtype_lt hw₀U
          have hlt₂ : Fintype.card ↑(Uᶜ : Set V) < Fintype.card V :=
            Fintype.card_subtype_lt (show ¬ (v₀ ∈ Uᶜ) from fun h ↦ h hv₀U)
          exact isTRVG_of_forall_not_adj_compl
            (fun u (hu : G.Reachable v₀ u) w hw hadj ↦ hw (hu.trans hadj.reachable))
            (isTRVG_of_isAcyclic_aux n (by omega) (hG.induce U))
            (isTRVG_of_isAcyclic_aux n (by omega) (hG.induce Uᶜ))

/-- Every finite acyclic graph (forest) is a transparent rectangle visibility graph. -/
theorem isTRVG_of_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : IsTRVG G := by
  cases nonempty_fintype V; exact isTRVG_of_isAcyclic_aux (Fintype.card V) le_rfl hG

end Papers.arxiv_2506_14522
