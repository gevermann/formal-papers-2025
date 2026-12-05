module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Xueliang Li, "On the local
   metric dimension of $K_5$-free graphs", arXiv:2507.13752, https://arxiv.org/abs/2507.13752.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Conjectures
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Sharpness Family `t K_3 + K_1` for `K_5`-Free and Planar Local Metric Dimension

This module formalizes the infinite sharpness construction `G = t K_3 + K_1` from Section 1 of
`DA18483R1.tex` (arXiv:2507.13752):

1. **Fan-of-triangles family (`fanTriangles t`)**: realized on the canonical join-clique-union
   carrier `SimpleGraph.joinCliqueUnion 1 (fun _ : Fin t ↦ 3)`, with exact vertex count
   `3 * t + 1`, connectedness, `CliqueFree 5`, and exact clique number `cliqueNum = 4` (`1 ≤ t`).
2. **Straight-line planarity (`isStraightLinePlanar_fanTriangles`)**: explicit wedge-slope planar
   drawing in `ℂ` placing the apex at `0` and each triangle fiber `i` inside the open wedge
   `3i * x ≤ y ≤ (3i + 2) * x`, proving `IsStraightLinePlanar` and `IsTopologicallyPlanar`.
3. **Exact local metric dimension and floor sharpness**: lower bound `2 * t ≤ localMetricDim`,
   explicit local adjacency resolving set `fanResolvingSet t` for `2 ≤ t` yielding
   `localAdjMetricDim = 2 * t` and `localMetricDim = 2 * t = ⌊(2 / 3) * |V|⌋`, together with the
   `t = 1` boundary graph isomorphism `fanTriangles 1 ≃g K_4` where `localMetricDim = 3 ≠ ⌊8/3⌋`.

## Main declarations

* `Papers.arxiv_2507_13752.fanTriangles`, `Papers.arxiv_2507_13752.fanTriangles_def`,
  `Papers.arxiv_2507_13752.card_fanTriangles_verts`,
  `Papers.arxiv_2507_13752.connected_fanTriangles`.
* `Papers.arxiv_2507_13752.fanTriangles_cliqueFree_five`,
  `Papers.arxiv_2507_13752.cliqueNum_fanTriangles`.
* `Papers.arxiv_2507_13752.isStraightLinePlanar_fanTriangles`,
  `Papers.arxiv_2507_13752.isTopologicallyPlanar_fanTriangles`.
* `Papers.arxiv_2507_13752.two_mul_le_localMetricDim_fanTriangles`,
  `Papers.arxiv_2507_13752.fanResolvingSet`,
  `Papers.arxiv_2507_13752.localAdjMetricDim_fanTriangles`,
  `Papers.arxiv_2507_13752.localMetricDim_fanTriangles`,
  `Papers.arxiv_2507_13752.nat_two_thirds_card_fanTriangles`,
  `Papers.arxiv_2507_13752.floor_two_thirds_card_fanTriangles`,
  `Papers.arxiv_2507_13752.sharpness_planar_cliqueNum_eq_four`.
* `Papers.arxiv_2507_13752.fanTrianglesOneIsoTop`,
  `Papers.arxiv_2507_13752.localMetricDim_fanTriangles_one`.

## Source correspondence

* `DA18483R1.tex:111`: sharpness construction `t K_3 + K_1` (`fanTriangles`), planarity,
  `ω(G) = 4`, and `dim_l(G) = ⌊(2 / 3) n(G)⌋` for `t ≥ 2` (with `t = 1` boundary `K_4`).

## Formalization Notes

* Line 111 (`DA18483R1.tex:111`): claims `dim_l(t K_3 + K_1) = ⌊(2 / 3) * n(G)⌋` for every positive
  integer `t`, whereas at `t = 1` (`fanTriangles 1 ≃g K_4`, order `4 < 5`) `localMetricDim = 3`
  while `⌊(2 / 3) * 4⌋ = 2` (`localMetricDim_fanTriangles_one`). Restricted to `2 ≤ t` in
  `sharpness_planar_cliqueNum_eq_four`, where `5 ≤ 3 * t + 1` and equality holds for all `t ≥ 2`.
-/

public section

namespace Papers.arxiv_2507_13752

open SimpleGraph

/-! ### 1. Construction, vertex count, connectedness, and clique number -/

section FanTriangles

/-- The fan-of-triangles graph `t K_3 + K_1` on `Fin 1 ⊕ Σ _ : Fin t, Fin 3`, formed as the
complete join of a single apex vertex `Fin 1` with `t` disjoint triangles `K_3`. -/
def fanTriangles (t : ℕ) : SimpleGraph (Fin 1 ⊕ Σ _ : Fin t, Fin 3) :=
  SimpleGraph.joinCliqueUnion 1 (fun _ : Fin t ↦ 3)

/-- Definitional unfolding of `fanTriangles`. -/
theorem fanTriangles_def (t : ℕ) :
    fanTriangles t = SimpleGraph.joinCliqueUnion 1 (fun _ : Fin t ↦ 3) := by
  unfold fanTriangles
  rfl

@[simp]
theorem fanTriangles_adj_inl_inr (t : ℕ) (u : Fin 1) (v : Σ _ : Fin t, Fin 3) :
    (fanTriangles t).Adj (.inl u) (.inr v) := by
  rw [fanTriangles_def]
  exact joinCliqueUnion_adj_inl_inr u v

@[simp]
theorem fanTriangles_adj_inr_inl (t : ℕ) (v : Σ _ : Fin t, Fin 3) (u : Fin 1) :
    (fanTriangles t).Adj (.inr v) (.inl u) := by
  rw [fanTriangles_def]
  exact joinCliqueUnion_adj_inr_inl v u

@[simp]
theorem fanTriangles_adj_inr (t : ℕ) {u v : Σ _ : Fin t, Fin 3} :
    (fanTriangles t).Adj (.inr u) (.inr v) ↔ u ≠ v ∧ u.1 = v.1 := by
  rw [fanTriangles_def]
  exact joinCliqueUnion_adj_inr

@[simp]
theorem not_fanTriangles_adj_inl (t : ℕ) (u v : Fin 1) :
    ¬ (fanTriangles t).Adj (.inl u) (.inl v) := by
  rw [fanTriangles_def, joinCliqueUnion_adj_inl]
  exact not_not.mpr (Subsingleton.elim u v)

/-- The vertex cardinality of `fanTriangles t` is `3 * t + 1`. -/
theorem card_fanTriangles_verts (t : ℕ) :
    Fintype.card (Fin 1 ⊕ Σ _ : Fin t, Fin 3) = 3 * t + 1 := by
  rw [card_joinCliqueUnion_verts]
  simp
  omega

/-- For every `t : ℕ`, `fanTriangles t` is connected. -/
theorem connected_fanTriangles (t : ℕ) : (fanTriangles t).Connected :=
  connected_joinCliqueUnion (by omega : 1 ≤ 1) _

/-- For every `t : ℕ`, `fanTriangles t` is `K_5`-free (`CliqueFree 5`). -/
theorem fanTriangles_cliqueFree_five (t : ℕ) : (fanTriangles t).CliqueFree 5 := by
  classical
  intro s hs
  have h5 : s.card = 5 := hs.card_eq
  have hex_inr : ∃ i₀ : Fin t, ∃ k₀ : Fin 3,
      (.inr ⟨i₀, k₀⟩ : Fin 1 ⊕ Σ _ : Fin t, Fin 3) ∈ s := by
    by_contra hno
    push Not at hno
    have hsub : s ⊆ {(.inl 0 : Fin 1 ⊕ Σ _ : Fin t, Fin 3)} := by
      intro x hx
      rcases x with a | ⟨i, k⟩
      · rw [Subsingleton.elim a 0]
        exact Finset.mem_singleton_self _
      · exact (hno i k hx).elim
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton, h5] at hle
    omega
  obtain ⟨i₀, k₀, hk₀⟩ := hex_inr
  let block : Finset (Fin 1 ⊕ Σ _ : Fin t, Fin 3) :=
    {.inl 0, .inr ⟨i₀, 0⟩, .inr ⟨i₀, 1⟩, .inr ⟨i₀, 2⟩}
  have hsub : s ⊆ block := by
    intro x hx
    rcases x with a | ⟨i, k⟩
    · rw [Subsingleton.elim a 0]
      simp [block]
    · have hi : i = i₀ := by
        by_contra hne
        have hxy : (.inr ⟨i, k⟩ : Fin 1 ⊕ Σ _ : Fin t, Fin 3) ≠ .inr ⟨i₀, k₀⟩ := by
          intro heq
          apply hne
          have heq' := Sum.inr.inj heq
          exact congrArg Sigma.fst heq'
        have hadj := hs.isClique hx hk₀ hxy
        rw [fanTriangles_adj_inr] at hadj
        exact hne hadj.2
      subst hi
      fin_cases k <;> simp [block]
  have hcard_le : s.card ≤ block.card := Finset.card_le_card hsub
  have hblock_le : block.card ≤ 4 := by
    dsimp [block]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  omega

/-- For every `t ≥ 1`, `fanTriangles t` has clique number `4`. -/
theorem cliqueNum_fanTriangles {t : ℕ} (ht : 1 ≤ t) : (fanTriangles t).cliqueNum = 4 := by
  classical
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    obtain ⟨s, hs⟩ := (fanTriangles t).exists_isNClique_cliqueNum
    obtain ⟨u, hus, hucard⟩ :=
      Finset.exists_subset_card_eq (by rw [hs.card_eq]; omega : 5 ≤ s.card)
    exact fanTriangles_cliqueFree_five t u ⟨hs.isClique.subset hus, hucard⟩
  · let i₀ : Fin t := ⟨0, ht⟩
    let clq : Finset (Fin 1 ⊕ Σ _ : Fin t, Fin 3) :=
      {.inl 0, .inr ⟨i₀, 0⟩, .inr ⟨i₀, 1⟩, .inr ⟨i₀, 2⟩}
    have hcl : (fanTriangles t).IsClique (clq : Set (Fin 1 ⊕ Σ _ : Fin t, Fin 3)) := by
      intro x hx y hy hxy
      simp only [clq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · simp
      · simp
      · simp
      · simp
      · exact (hxy rfl).elim
      · simp
      · simp
      · simp
      · simp
      · exact (hxy rfl).elim
      · simp
      · simp
      · simp
      · simp
      · exact (hxy rfl).elim
    have hcard : clq.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    exact hcard ▸ hcl.card_le_cliqueNum

end FanTriangles

/-! ### 2. Straight-line planarity via wedge-slope embedding -/

section StraightLinePlanarity

private noncomputable def fanVertex (t : ℕ) : (Fin 1 ⊕ Σ _ : Fin t, Fin 3) → ℂ
  | .inl _ => 0
  | .inr ⟨i, 0⟩ => 2 + ((6 * (i.val : ℝ) : ℝ) : ℂ) * Complex.I
  | .inr ⟨i, 1⟩ => 1 + ((3 * (i.val : ℝ) + 1 : ℝ) : ℂ) * Complex.I
  | .inr ⟨i, 2⟩ => 2 + ((6 * (i.val : ℝ) + 4 : ℝ) : ℂ) * Complex.I

private def fiberLift {t : ℕ} (i : Fin t) : Fin 4 → Fin 1 ⊕ Σ _ : Fin t, Fin 3
  | 0 => .inl 0
  | 1 => .inr ⟨i, 0⟩
  | 2 => .inr ⟨i, 1⟩
  | 3 => .inr ⟨i, 2⟩

private lemma injective_fiberLift {t : ℕ} (i : Fin t) : Function.Injective (fiberLift i) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [fiberLift]

private def baseX : Fin 4 → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 2

private def baseY : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 4

private lemma baseX_nonneg (a : Fin 4) : 0 ≤ baseX a := by
  fin_cases a <;> simp [baseX]

private lemma one_le_baseX_of_ne_zero {a : Fin 4} (ha : a ≠ 0) : 1 ≤ baseX a := by
  fin_cases a <;> first | exact (ha rfl).elim | simp [baseX]

private lemma baseY_bounds (a : Fin 4) : 0 ≤ baseY a ∧ baseY a ≤ 2 * baseX a := by
  fin_cases a <;> simp [baseX, baseY]; norm_num

private lemma basePt_cases (c : Fin 4) :
    (baseX c = 0 ∧ baseY c = 0) ∨ (baseX c = 2 ∧ baseY c = 0) ∨
      (baseX c = 1 ∧ baseY c = 1) ∨ (baseX c = 2 ∧ baseY c = 4) := by
  fin_cases c <;> simp [baseX, baseY]

private lemma fanVertex_fiberLift_re_im {t : ℕ} (i : Fin t) (a : Fin 4) :
    (fanVertex t (fiberLift i a)).re = baseX a ∧
      (fanVertex t (fiberLift i a)).im -
        3 * (i.val : ℝ) * (fanVertex t (fiberLift i a)).re = baseY a := by
  fin_cases a <;> simp [fanVertex, fiberLift, baseX, baseY] <;> ring

private lemma segment_shear {t : ℕ} (i : Fin t) (z₁ z₂ : ℂ) (s : unitInterval) :
    let pt := _root_.Path.segment z₁ z₂ s
    pt.re = (1 - (s : ℝ)) * z₁.re + (s : ℝ) * z₂.re ∧
      pt.im - 3 * (i.val : ℝ) * pt.re =
        (1 - (s : ℝ)) * (z₁.im - 3 * (i.val : ℝ) * z₁.re) +
          (s : ℝ) * (z₂.im - 3 * (i.val : ℝ) * z₂.re) := by
  intro pt
  have hre : pt.re = (1 - (s : ℝ)) * z₁.re + (s : ℝ) * z₂.re := by
    simp [pt, _root_.Path.segment_apply, AffineMap.lineMap_apply_module, Complex.real_smul]
  have him : pt.im = (1 - (s : ℝ)) * z₁.im + (s : ℝ) * z₂.im := by
    simp [pt, _root_.Path.segment_apply, AffineMap.lineMap_apply_module, Complex.real_smul]
  refine ⟨hre, ?_⟩
  rw [hre, him]
  ring

private lemma fin_eq_of_wedge {t : ℕ} {i j : Fin t} {x y : ℝ} (hx : 0 < x)
    (hi₁ : 3 * (i.val : ℝ) * x ≤ y) (hi₂ : y ≤ (3 * (i.val : ℝ) + 2) * x)
    (hj₁ : 3 * (j.val : ℝ) * x ≤ y) (hj₂ : y ≤ (3 * (j.val : ℝ) + 2) * x) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hcast : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have hcast : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
    nlinarith

private lemma fiber_wedge_of_vertex {t : ℕ} (i : Fin t) (k : Fin 3) :
    let z := fanVertex t (.inr ⟨i, k⟩)
    0 < z.re ∧ 3 * (i.val : ℝ) * z.re ≤ z.im ∧ z.im ≤ (3 * (i.val : ℝ) + 2) * z.re := by
  intro z
  have h := fanVertex_fiberLift_re_im i k.succ
  have hfe : fiberLift i k.succ = .inr ⟨i, k⟩ := by fin_cases k <;> rfl
  rw [hfe] at h
  have hre : 1 ≤ z.re := by
    dsimp [z]
    rw [h.1]
    exact one_le_baseX_of_ne_zero (Fin.succ_ne_zero k)
  have hy := baseY_bounds k.succ
  refine ⟨by linarith, ?_, ?_⟩ <;> linarith [h.1, h.2]

private lemma injective_fanVertex (t : ℕ) : Function.Injective (fanVertex t) := by
  rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩) heq
  · rw [Subsingleton.elim u v]
  · exfalso
    have h0 : (fanVertex t (.inl u)).re = 0 := by simp [fanVertex]
    have hpos := (fiber_wedge_of_vertex j b).1
    rw [← heq, h0] at hpos
    linarith
  · exfalso
    have h0 : (fanVertex t (.inl v)).re = 0 := by simp [fanVertex]
    have hpos := (fiber_wedge_of_vertex i a).1
    rw [heq, h0] at hpos
    linarith
  · have hi := fiber_wedge_of_vertex i a
    have hj := fiber_wedge_of_vertex j b
    have hij : i = j := fin_eq_of_wedge hi.1 hi.2.1 hi.2.2
      (heq ▸ hj.2.1) (heq ▸ hj.2.2)
    subst hij
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; simp [fanVertex] at hre him)

private lemma exists_fiberLift_of_adj {t : ℕ} {u v : Fin 1 ⊕ Σ _ : Fin t, Fin 3}
    (h : (fanTriangles t).Adj u v) :
    ∃ (i : Fin t) (a b : Fin 4), a ≠ b ∧ u = fiberLift i a ∧ v = fiberLift i b := by
  rcases u with x | ⟨i, k₁⟩ <;> rcases v with y | ⟨j, k₂⟩
  · exact (not_fanTriangles_adj_inl t x y h).elim
  · refine ⟨j, 0, k₂.succ, (Fin.succ_ne_zero k₂).symm, ?_, ?_⟩
    · rw [Subsingleton.elim x 0]; rfl
    · fin_cases k₂ <;> rfl
  · refine ⟨i, k₁.succ, 0, Fin.succ_ne_zero k₁, ?_, ?_⟩
    · fin_cases k₁ <;> rfl
    · rw [Subsingleton.elim y 0]; rfl
  · rw [fanTriangles_adj_inr] at h
    have hij : i = j := h.2
    subst hij
    have hk : k₁ ≠ k₂ := fun heq ↦ h.1 (by subst heq; rfl)
    refine ⟨i, k₁.succ, k₂.succ, fun heq ↦ hk (Fin.succ_injective _ heq), ?_, ?_⟩
    · fin_cases k₁ <;> rfl
    · fin_cases k₂ <;> rfl

private lemma segment_wedge_of_ne {t : ℕ} (i : Fin t) {a b : Fin 4} (hab : a ≠ b)
    {s : unitInterval} (hs : s ∈ Set.Ioo (0 : unitInterval) 1) :
    let pt := _root_.Path.segment (fanVertex t (fiberLift i a)) (fanVertex t (fiberLift i b)) s
    pt.re = (1 - (s : ℝ)) * baseX a + (s : ℝ) * baseX b ∧
      pt.im - 3 * (i.val : ℝ) * pt.re = (1 - (s : ℝ)) * baseY a + (s : ℝ) * baseY b ∧
      0 < pt.re ∧ 3 * (i.val : ℝ) * pt.re ≤ pt.im ∧ pt.im ≤ (3 * (i.val : ℝ) + 2) * pt.re := by
  intro pt
  have hsh := segment_shear i (fanVertex t (fiberLift i a)) (fanVertex t (fiberLift i b)) s
  have ha := fanVertex_fiberLift_re_im i a
  have hb := fanVertex_fiberLift_re_im i b
  have hre : pt.re = (1 - (s : ℝ)) * baseX a + (s : ℝ) * baseX b := by
    rw [hsh.1, ha.1, hb.1]
  have hsh_eq : pt.im - 3 * (i.val : ℝ) * pt.re =
      (1 - (s : ℝ)) * baseY a + (s : ℝ) * baseY b := by
    rw [hsh.2, ha.2, hb.2]
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have hxa0 := baseX_nonneg a
  have hxb0 := baseX_nonneg b
  have hx_pos : 0 < pt.re := by
    rw [hre]
    by_cases ha0 : a = 0
    · have hb1 := one_le_baseX_of_ne_zero (fun hb0 ↦ hab (ha0.trans hb0.symm))
      nlinarith
    · have ha1 := one_le_baseX_of_ne_zero ha0
      nlinarith
  have hya := baseY_bounds a
  have hyb := baseY_bounds b
  have hy_lo : 0 ≤ pt.im - 3 * (i.val : ℝ) * pt.re := by rw [hsh_eq]; nlinarith
  have hy_hi : pt.im - 3 * (i.val : ℝ) * pt.re ≤ 2 * pt.re := by rw [hsh_eq, hre]; nlinarith
  exact ⟨hre, hsh_eq, hx_pos, by linarith, by linarith⟩

private def openSegRel : Fin 4 → Fin 4 → ℝ → ℝ → Prop
  | 0, 1, x, y => 0 < x ∧ x < 2 ∧ y = 0
  | 0, 2, x, y => 0 < x ∧ x < 1 ∧ y = x
  | 0, 3, x, y => 0 < x ∧ x < 2 ∧ y = 2 * x
  | 1, 2, x, y => 1 < x ∧ x < 2 ∧ y = 2 - x
  | 1, 3, x, y => x = 2 ∧ 0 < y ∧ y < 4
  | 2, 3, x, y => 1 < x ∧ x < 2 ∧ y = 3 * x - 2
  | _, _, _, _ => False

private lemma openSegRel_of_lt {a b : Fin 4} (hab : a < b) {s x y : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hx : x = (1 - s) * baseX a + s * baseX b)
    (hy : y = (1 - s) * baseY a + s * baseY b) : openSegRel a b x y := by
  fin_cases a <;> fin_cases b
  all_goals
    first
    | (exfalso; revert hab; decide)
    | (simp only [openSegRel, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
       simp only [baseX, baseY] at hx hy
       exact ⟨by linarith, by linarith, by linarith⟩)

private lemma exists_lt_openSegRel {a b : Fin 4} (hab : a ≠ b) {s x y : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hx : x = (1 - s) * baseX a + s * baseX b)
    (hy : y = (1 - s) * baseY a + s * baseY b) :
    ∃ a' b' : Fin 4, a' < b' ∧ s(a', b') = s(a, b) ∧ openSegRel a' b' x y := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, rfl, openSegRel_of_lt hlt hs0 hs1 hx hy⟩
  · refine ⟨b, a, hgt, Sym2.eq_swap, openSegRel_of_lt hgt (sub_pos.mpr hs1) (sub_lt_self 1 hs0)
      ?_ ?_⟩
    · rw [hx]; ring
    · rw [hy]; ring

private lemma eq_of_openSegRel {a₁ b₁ a₂ b₂ : Fin 4} {x y : ℝ}
    (h₁ : openSegRel a₁ b₁ x y) (h₂ : openSegRel a₂ b₂ x y) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  fin_cases a₁ <;> fin_cases b₁ <;> simp [openSegRel] at h₁
  all_goals
    fin_cases a₂ <;> fin_cases b₂ <;> simp [openSegRel] at h₂
    all_goals
      first
      | exact ⟨rfl, rfl⟩
      | (exfalso; linarith)

private lemma basePt_not_mem_openSegment {a b c : Fin 4} (hab : a ≠ b) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hx : (1 - s) * baseX a + s * baseX b = baseX c)
    (hy : (1 - s) * baseY a + s * baseY b = baseY c) : False := by
  obtain ⟨a', b', _, _, hrel⟩ := exists_lt_openSegRel hab hs0 hs1 hx.symm hy.symm
  have hc := basePt_cases c
  fin_cases a' <;> fin_cases b' <;> simp [openSegRel] at hrel
  all_goals
    rcases hc with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ <;> linarith

private lemma basePt_openSegment_disjoint {a b a' b' : Fin 4}
    (hab : a ≠ b) (ha'b' : a' ≠ b') (hne : s(a, b) ≠ s(a', b'))
    {s₁ s₂ : ℝ} (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1) (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1)
    (hx : (1 - s₁) * baseX a + s₁ * baseX b = (1 - s₂) * baseX a' + s₂ * baseX b')
    (hy : (1 - s₁) * baseY a + s₁ * baseY b = (1 - s₂) * baseY a' + s₂ * baseY b') : False := by
  obtain ⟨a₁, b₁, _, hs₁_eq, hrel₁⟩ := exists_lt_openSegRel hab hs₁0 hs₁1 rfl rfl
  obtain ⟨a₂, b₂, _, hs₂_eq, hrel₂⟩ := exists_lt_openSegRel ha'b' hs₂0 hs₂1 hx hy
  obtain ⟨rfl, rfl⟩ := eq_of_openSegRel hrel₁ hrel₂
  exact hne (hs₁_eq.symm.trans hs₂_eq)

/-- `fanTriangles t` is straight-line planar in `ℂ` for every `t : ℕ`. -/
theorem isStraightLinePlanar_fanTriangles (t : ℕ) : (fanTriangles t).IsStraightLinePlanar := by
  let ν := fanVertex t
  have hinj : Function.Injective ν := injective_fanVertex t
  refine ⟨ν, isPlanarDrawing_iff.mpr ⟨hinj,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · rintro u v huv w ⟨s, hs, hsw⟩
    obtain ⟨i, a, b, hab, rfl, rfl⟩ := exists_fiberLift_of_adj huv
    have hw_wedge := segment_wedge_of_ne i hab hs
    rcases w with x | ⟨j, k⟩
    · have h0 : (ν (.inl x)).re = 0 := by simp [ν, fanVertex]
      have hpos := hw_wedge.2.2.1
      rw [hsw, h0] at hpos
      linarith
    · have hj := fiber_wedge_of_vertex j k
      have hij : i = j := fin_eq_of_wedge hw_wedge.2.2.1 hw_wedge.2.2.2.1 hw_wedge.2.2.2.2
        (hsw ▸ hj.2.1) (hsw ▸ hj.2.2)
      subst hij
      have hlift : (.inr ⟨i, k⟩ : Fin 1 ⊕ Σ _ : Fin t, Fin 3) = fiberLift i k.succ := by
        fin_cases k <;> rfl
      rw [hlift] at hsw
      have hre_pt := congrArg Complex.re hsw
      have him_pt := congrArg Complex.im hsw
      have hc := fanVertex_fiberLift_re_im i k.succ
      have hx : (1 - (s : ℝ)) * baseX a + (s : ℝ) * baseX b = baseX k.succ := by
        rw [← hw_wedge.1, hre_pt, hc.1]
      have hy : (1 - (s : ℝ)) * baseY a + (s : ℝ) * baseY b = baseY k.succ := by
        rw [← hw_wedge.2.1, hre_pt, him_pt, hc.2]
      exact basePt_not_mem_openSegment hab hs.1 hs.2 hx hy
  · rintro u v u' v' huv hu'v' hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hst⟩
    obtain ⟨i, a, b, hab, rfl, rfl⟩ := exists_fiberLift_of_adj huv
    obtain ⟨j, a', b', ha'b', rfl, rfl⟩ := exists_fiberLift_of_adj hu'v'
    have hw1 := segment_wedge_of_ne i hab hs₁
    have hw2 := segment_wedge_of_ne j ha'b' hs₂
    have hij : i = j := fin_eq_of_wedge hw1.2.2.1 hw1.2.2.2.1 hw1.2.2.2.2
      (hst ▸ hw2.2.2.2.1) (hst ▸ hw2.2.2.2.2)
    subst hij
    have hne4 : s(a, b) ≠ s(a', b') := fun heq ↦ hne (by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap)
    have hre_pt := congrArg Complex.re hst
    have him_pt := congrArg Complex.im hst
    have hx : (1 - (s₁ : ℝ)) * baseX a + (s₁ : ℝ) * baseX b =
        (1 - (s₂ : ℝ)) * baseX a' + (s₂ : ℝ) * baseX b' := by
      rw [← hw1.1, ← hw2.1, hre_pt]
    have hy : (1 - (s₁ : ℝ)) * baseY a + (s₁ : ℝ) * baseY b =
        (1 - (s₂ : ℝ)) * baseY a' + (s₂ : ℝ) * baseY b' := by
      rw [← hw1.2.1, ← hw2.2.1, hre_pt, him_pt]
    exact basePt_openSegment_disjoint hab ha'b' hne4 hs₁.1 hs₁.2 hs₂.1 hs₂.2 hx hy

/-- `fanTriangles t` is topologically planar for every `t : ℕ`. -/
theorem isTopologicallyPlanar_fanTriangles (t : ℕ) : (fanTriangles t).IsTopologicallyPlanar :=
  (isStraightLinePlanar_fanTriangles t).isTopologicallyPlanar

end StraightLinePlanarity

/-! ### 3. Local metric dimension, floor equality, sharpness, and `t = 1` boundary -/

section LocalMetricDimension

private lemma dist_fanTriangles_inr_ne_fiber {t : ℕ} {i j : Fin t} (hij : i ≠ j)
    (a b : Fin 3) :
    (fanTriangles t).dist (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) = 2 := by
  have hne : (.inr ⟨i, a⟩ : Fin 1 ⊕ Σ _ : Fin t, Fin 3) ≠ .inr ⟨j, b⟩ := by
    intro heq
    exact hij (congrArg Sigma.fst (Sum.inr.inj heq))
  have hnadj : ¬ (fanTriangles t).Adj (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) := by
    rw [fanTriangles_adj_inr]
    exact fun h ↦ hij h.2
  have hd_ne0 : (fanTriangles t).dist (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) ≠ 0 :=
    mt (connected_fanTriangles t).dist_eq_zero_iff.mp hne
  have hd_ne1 : (fanTriangles t).dist (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) ≠ 1 :=
    mt dist_eq_one_iff_adj.mp hnadj
  let w : (fanTriangles t).Walk (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) :=
    Walk.cons (fanTriangles_adj_inr_inl t ⟨i, a⟩ 0)
      (Walk.cons (fanTriangles_adj_inl_inr t 0 ⟨j, b⟩) Walk.nil)
  have hle2 : (fanTriangles t).dist (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) ≤ 2 :=
    (fanTriangles t).dist_le w
  omega

/-- Lower bound: for every `t : ℕ`, any local metric generator of `fanTriangles t` contains at
least `2` vertices from each triangle fiber, so `2 * t ≤ (fanTriangles t).localMetricDim`. -/
theorem two_mul_le_localMetricDim_fanTriangles (t : ℕ) :
    2 * t ≤ (fanTriangles t).localMetricDim := by
  classical
  obtain ⟨S, hcard, hS⟩ := (fanTriangles t).exists_finset_card_eq_localMetricDim
  rw [← hcard]
  have hconn := connected_fanTriangles t
  rw [hconn.isLocalMetricGenerator_iff_dist] at hS
  let fib (i : Fin t) : Finset (Fin 3) :=
    Finset.univ.filter fun k : Fin 3 ↦ (.inr ⟨i, k⟩ : Fin 1 ⊕ Σ _ : Fin t, Fin 3) ∈ S
  have hfib_ge2 : ∀ i : Fin t, 2 ≤ (fib i).card := by
    intro i
    by_contra! hlt
    have hcomp : 2 ≤ (Finset.univ \ fib i).card := by
      have hsum := Finset.card_sdiff_add_card_inter Finset.univ (fib i)
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ fib i).card)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, fib, Finset.mem_filter] at ha hb
    have hadj : (fanTriangles t).Adj (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) := by
      rw [fanTriangles_adj_inr]
      exact ⟨fun h ↦ hab (eq_of_heq (Sigma.mk.inj h).2), rfl⟩
    obtain ⟨w, hwS, hdist⟩ := @hS (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) hadj
    rcases w with u | ⟨j, c⟩
    · have h1 : (fanTriangles t).dist (.inl u) (.inr ⟨i, a⟩) = 1 :=
        dist_eq_one_iff_adj.mpr (fanTriangles_adj_inl_inr t u ⟨i, a⟩)
      have h2 : (fanTriangles t).dist (.inl u) (.inr ⟨i, b⟩) = 1 :=
        dist_eq_one_iff_adj.mpr (fanTriangles_adj_inl_inr t u ⟨i, b⟩)
      exact hdist (h1.trans h2.symm)
    · by_cases hij : j = i
      · subst hij
        have hca : c ≠ a := fun h ↦ ha (h ▸ hwS)
        have hcb : c ≠ b := fun h ↦ hb (h ▸ hwS)
        have h1 : (fanTriangles t).dist (.inr ⟨j, c⟩) (.inr ⟨j, a⟩) = 1 :=
          dist_eq_one_iff_adj.mpr ((fanTriangles_adj_inr t).mpr
            ⟨fun h ↦ hca (eq_of_heq (Sigma.mk.inj h).2), rfl⟩)
        have h2 : (fanTriangles t).dist (.inr ⟨j, c⟩) (.inr ⟨j, b⟩) = 1 :=
          dist_eq_one_iff_adj.mpr ((fanTriangles_adj_inr t).mpr
            ⟨fun h ↦ hcb (eq_of_heq (Sigma.mk.inj h).2), rfl⟩)
        exact hdist (h1.trans h2.symm)
      · have h1 := dist_fanTriangles_inr_ne_fiber hij c a
        have h2 := dist_fanTriangles_inr_ne_fiber hij c b
        exact hdist (h1.trans h2.symm)
  let emb : (Σ _ : Fin t, Fin 3) ↪ Fin 1 ⊕ Σ _ : Fin t, Fin 3 :=
    ⟨Sum.inr, Sum.inr_injective⟩
  have hsub : (Finset.univ.sigma fib).map emb ⊆ S := by
    intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨⟨i, k⟩, hik, rfl⟩ := hv
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hik
    exact (Finset.mem_filter.mp hik).2
  have hle_sum : 2 * t ≤ (Finset.univ.sigma fib).card := by
    rw [Finset.card_sigma]
    have hconst : 2 * t = ∑ _ : Fin t, 2 := by
      simp [Finset.sum_const, mul_comm]
    rw [hconst]
    exact Finset.sum_le_sum fun i _ ↦ hfib_ge2 i
  exact hle_sum.trans ((Finset.card_map emb).symm.trans_le (Finset.card_le_card hsub))

/-- Canonical `2t`-element vertex set selecting two vertices (`0` and `1`) from each triangle
fiber of `fanTriangles t`. -/
def fanResolvingSet (t : ℕ) : Finset (Fin 1 ⊕ Σ _ : Fin t, Fin 3) :=
  Finset.univ.map
    ⟨fun p : Fin t × Fin 2 ↦ .inr ⟨p.1, p.2.castSucc⟩,
      fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq ↦ by
        have h1 := Sum.inr.inj heq
        obtain rfl : i₁ = i₂ := congrArg Sigma.fst h1
        have h2 : k₁.castSucc = k₂.castSucc := eq_of_heq (Sigma.mk.inj h1).2
        exact Prod.ext rfl (Fin.castSucc_injective _ h2)⟩

/-- `fanResolvingSet t` has cardinality `2 * t`. -/
theorem card_fanResolvingSet (t : ℕ) : (fanResolvingSet t).card = 2 * t := by
  rw [fanResolvingSet, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma mem_fanResolvingSet_iff {t : ℕ} (v : Fin 1 ⊕ Σ _ : Fin t, Fin 3) :
    v ∈ fanResolvingSet t ↔ ∃ (i : Fin t) (k : Fin 2), v = .inr ⟨i, k.castSucc⟩ := by
  constructor
  · intro hv
    rcases Finset.mem_map.mp hv with ⟨⟨i, k⟩, -, rfl⟩
    exact ⟨i, k, rfl⟩
  · rintro ⟨i, k, rfl⟩
    exact Finset.mem_map.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩

/-- For `2 ≤ t`, `fanResolvingSet t` is a local adjacency metric generator of `fanTriangles t`. -/
theorem isLocalAdjMetricGenerator_fanResolvingSet {t : ℕ} (ht : 2 ≤ t) :
    (fanTriangles t).IsLocalAdjMetricGenerator (fanResolvingSet t : Set _) := by
  intro x y hx hy hadj
  have houtside : ∀ {z : Fin 1 ⊕ Σ _ : Fin t, Fin 3}, z ∉ fanResolvingSet t →
      (∃ u : Fin 1, z = .inl u) ∨ (∃ i : Fin t, z = .inr ⟨i, 2⟩) := by
    intro z hz
    rcases z with u | ⟨i, k⟩
    · exact Or.inl ⟨u, rfl⟩
    · right
      fin_cases k
      · exact (hz ((mem_fanResolvingSet_iff _).mpr ⟨i, 0, rfl⟩)).elim
      · exact (hz ((mem_fanResolvingSet_iff _).mpr ⟨i, 1, rfl⟩)).elim
      · exact ⟨i, rfl⟩
  have resolve_pair : ∀ (u : Fin 1) (i : Fin t), ∃ v ∈ fanResolvingSet t,
      ((fanTriangles t).Adj v (.inl u) ↔ ¬ (fanTriangles t).Adj v (.inr ⟨i, 2⟩)) := by
    intro u i
    let j : Fin t := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : j ≠ i := by
      dsimp [j]
      split_ifs with h0
      · intro heq
        have := congrArg Fin.val heq
        simp [h0] at this
      · intro heq
        exact h0 (congrArg Fin.val heq).symm
    refine ⟨.inr ⟨j, 0⟩, (mem_fanResolvingSet_iff _).mpr ⟨j, 0, rfl⟩, ?_⟩
    have hnadj : ¬ (fanTriangles t).Adj (.inr ⟨j, 0⟩) (.inr ⟨i, 2⟩) := by
      rw [fanTriangles_adj_inr]
      exact fun h ↦ hij h.2
    simp [hnadj]
  rcases houtside hx with ⟨u, rfl⟩ | ⟨i, rfl⟩ <;> rcases houtside hy with ⟨u', rfl⟩ | ⟨j, rfl⟩
  · exact (not_fanTriangles_adj_inl t u u' hadj).elim
  · exact resolve_pair u j
  · obtain ⟨v, hv, hiff⟩ := resolve_pair u' i
    exact ⟨v, hv, by tauto⟩
  · rw [fanTriangles_adj_inr] at hadj
    exact (hadj.1 (Sigma.ext hadj.2 (heq_of_eq rfl))).elim

/-- For `2 ≤ t`, `(fanTriangles t).localAdjMetricDim = 2 * t`. -/
theorem localAdjMetricDim_fanTriangles {t : ℕ} (ht : 2 ≤ t) :
    (fanTriangles t).localAdjMetricDim = 2 * t := by
  refine le_antisymm ?_ ?_
  · exact (localAdjMetricDim_le_of_isLocalAdjMetricGenerator
      (isLocalAdjMetricGenerator_fanResolvingSet ht)).trans_eq (card_fanResolvingSet t)
  · exact (two_mul_le_localMetricDim_fanTriangles t).trans
      (fanTriangles t).localMetricDim_le_localAdjMetricDim

/-- For `2 ≤ t`, `(fanTriangles t).localMetricDim = 2 * t`. -/
theorem localMetricDim_fanTriangles {t : ℕ} (ht : 2 ≤ t) :
    (fanTriangles t).localMetricDim = 2 * t := by
  refine le_antisymm ?_ (two_mul_le_localMetricDim_fanTriangles t)
  exact (fanTriangles t).localMetricDim_le_localAdjMetricDim.trans_eq
    (localAdjMetricDim_fanTriangles ht)

/-- Exact integer division `(2 * |V(fanTriangles t)|) / 3 = 2 * t`. -/
theorem nat_two_thirds_card_fanTriangles (t : ℕ) :
    (2 * Fintype.card (Fin 1 ⊕ Σ _ : Fin t, Fin 3)) / 3 = 2 * t := by
  rw [card_fanTriangles_verts]
  omega

/-- Exact floor identity `⌊(2 / 3) * |V(fanTriangles t)|⌋ = 2 * t`. -/
theorem floor_two_thirds_card_fanTriangles (t : ℕ) :
    Nat.floor ((2 / 3 : ℝ) * (Fintype.card (Fin 1 ⊕ Σ _ : Fin t, Fin 3) : ℝ)) = 2 * t := by
  rw [card_fanTriangles_verts, Nat.floor_eq_iff (by positivity)]
  push_cast
  constructor <;> linarith

/-- **Sharpness for planar graphs with `ω(G) = 4` (`DA18483R1.tex:111`)**: for every `t ≥ 2`,
`fanTriangles t` is connected, straight-line planar, has clique number `4` and at least `5`
vertices, and attains equality `dim_l(G) = ⌊(2 / 3) * |V(G)|⌋`. -/
theorem sharpness_planar_cliqueNum_eq_four (t : ℕ) (ht : 2 ≤ t) :
    (fanTriangles t).Connected ∧
      (fanTriangles t).IsStraightLinePlanar ∧
      (fanTriangles t).cliqueNum = 4 ∧
      5 ≤ Fintype.card (Fin 1 ⊕ Σ _ : Fin t, Fin 3) ∧
      (fanTriangles t).localMetricDim =
        Nat.floor ((2 / 3 : ℝ) * (Fintype.card (Fin 1 ⊕ Σ _ : Fin t, Fin 3) : ℝ)) := by
  refine ⟨connected_fanTriangles t, isStraightLinePlanar_fanTriangles t,
    cliqueNum_fanTriangles (by omega : 1 ≤ t), ?_, ?_⟩
  · rw [card_fanTriangles_verts]
    omega
  · rw [localMetricDim_fanTriangles ht, floor_two_thirds_card_fanTriangles]

/-- Canonical graph isomorphism `fanTriangles 1 ≃g K_4` (`⊤ : SimpleGraph (Fin 4)`). -/
def fanTrianglesOneIsoTop : fanTriangles 1 ≃g (⊤ : SimpleGraph (Fin 4)) where
  toFun
    | .inl _ => 0
    | .inr ⟨_, k⟩ => k.succ
  invFun := Fin.cases (.inl 0) (fun j ↦ .inr ⟨0, j⟩)
  left_inv x := by
    rcases x with a | ⟨i, k⟩
    · simp [Subsingleton.elim a 0]
    · simp [Subsingleton.elim i 0]
  right_inv k := by
    fin_cases k <;> rfl
  map_rel_iff' {u v} := by
    rcases u with a | ⟨i, x⟩ <;> rcases v with b | ⟨j, y⟩
    · simp [Subsingleton.elim a b]
    · simp [(Fin.succ_ne_zero y).symm]
    · simp [Fin.succ_ne_zero x]
    · simp [Subsingleton.elim i 0, Subsingleton.elim j 0]

/-- Boundary case `t = 1`: `fanTriangles 1 ≅ K_4` has `localMetricDim = 3`, strictly exceeding
`⌊(2 / 3) * 4⌋ = 2`, witnessing that `|V| ≥ 5` (`t ≥ 2`) is essential for the `⌊2n/3⌋` bound. -/
theorem localMetricDim_fanTriangles_one :
    (fanTriangles 1).localMetricDim = 3 ∧
      (fanTriangles 1).localMetricDim ≠
        Nat.floor ((2 / 3 : ℝ) * (Fintype.card (Fin 1 ⊕ Σ _ : Fin 1, Fin 3) : ℝ)) := by
  have hdim : (fanTriangles 1).localMetricDim = 3 := by
    rw [fanTrianglesOneIsoTop.localMetricDim_eq, localMetricDim_completeGraph (Fin 4),
      Fintype.card_fin]
  refine ⟨hdim, ?_⟩
  rw [hdim, floor_two_thirds_card_fanTriangles]
  decide

end LocalMetricDimension

end Papers.arxiv_2507_13752
