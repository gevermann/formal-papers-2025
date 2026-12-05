module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nivasch, "On the complexity of the
   free space of a translating box in R^3", arXiv:2510.22386, https://arxiv.org/abs/2510.22386.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22386.TriangularVVV

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal Counting of Triple Vertex Contacts

This module proves the core horizontal counting bound (`card_horizontal_triangular_vvv`) for
Section 4 of Gabriel Nivasch,
*"On the complexity of the free space of a translating box in R^3"* (`arXiv:2510.22386`),
covering both non-circular (via Lemma 5) and circular (via breakpoint charging) triple vertex
contacts of a horizontal triangular robot.

## Main results

* `Papers.arxiv_2510_22386.card_horizontal_triangular_vvv`:
  `O(|F|²)` bound on triple vertex contacts of a horizontal triangular robot `B` in `{z = 0}`
  amidst obstacle faces with `T.normal 1 ≠ 0`.
-/

namespace Papers.arxiv_2510_22386

open Set Finset

private lemma ncard_le_one_sub {α : Type*} {s : Set α} (hs : s.Subsingleton) : s.ncard ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [hs.eq_singleton_of_mem hx, Set.ncard_singleton]

private lemma subtriangle_pt_mem_toSet (f : Subtriangle) (z x : ℝ)
    (hzc : z ∈ Icc f.zMin f.zMax) (hxc : x ∈ Icc (f.xL z) (f.xR z)) :
    f.ptOf x z ∈ f.parent.toSet := by
  have hclosed : IsClosed f.parent.toSet :=
    (Set.Finite.isCompact_convexHull ℝ (by simp : ({f.parent.a, f.parent.b,
      f.parent.c} : Set Point3).Finite)).isClosed
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let zm : ℝ := (f.zMin + f.zMax) / 2
  have hzm : zm ∈ Ioo f.zMin f.zMax := by
    dsimp only [zm]; exact ⟨by linarith [f.hz], by linarith [f.hz]⟩
  have hxm_lt : f.xL zm < f.xR zm := f.hx_lt zm (f.Ioo_subset_activeZ hzm)
  let xm : ℝ := (f.xL zm + f.xR zm) / 2
  have hxm : xm ∈ Ioo (f.xL zm) (f.xR zm) := by dsimp only [xm]; exact ⟨by linarith, by linarith⟩
  let pm : Point3 := f.ptOf xm zm
  let p0 : Point3 := f.ptOf x z
  let t : ℝ := min (1 / 2) (ε / (2 * (‖pm - p0‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let zt : ℝ := (1 - t) * z + t * zm
  let xt : ℝ := (1 - t) * x + t * xm
  have hzt : zt ∈ Ioo f.zMin f.zMax := ⟨by nlinarith [hzc.1, hzm.1], by nlinarith [hzc.2, hzm.2]⟩
  have hxt : xt ∈ Ioo (f.xL zt) (f.xR zt) := by
    have hL : f.xL zt = (1 - t) * f.xL z + t * f.xL zm := by simp only [Subtriangle.xL_eq, zt]; ring
    have hR : f.xR zt = (1 - t) * f.xR z + t * f.xR zm := by simp only [Subtriangle.xR_eq, zt]; ring
    rw [hL, hR]; exact ⟨by nlinarith [hxc.1, hxm.1], by nlinarith [hxc.2, hxm.2]⟩
  refine ⟨f.ptOf xt zt, f.parent.relint_subset_toSet
    (f.hrelint zt xt (f.Ioo_subset_activeZ hzt) hxt), ?_⟩
  have hsub_pt : f.ptOf xt zt - p0 = t • (pm - p0) := by
    apply point3_ext <;> simp only [Subtriangle.ptOf_zero, Subtriangle.ptOf_one,
      Subtriangle.ptOf_two, Subtriangle.yOf_eq, p0, pm, xt, zt,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      ring
  rw [dist_comm, dist_eq_norm, hsub_pt, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have ht2 : t ≤ ε / (2 * (‖pm - p0‖ + 1)) := min_le_right _ _
  have hden : 0 < ‖pm - p0‖ + 1 := by positivity
  have h1 : t * ‖pm - p0‖ ≤ t * (‖pm - p0‖ + 1) := by nlinarith [norm_nonneg (pm - p0)]
  have h2 : t * (‖pm - p0‖ + 1) ≤ ε / 2 := by
    calc t * (‖pm - p0‖ + 1) ≤ (ε / (2 * (‖pm - p0‖ + 1))) * (‖pm - p0‖ + 1) :=
          mul_le_mul_of_nonneg_right ht2 hden.le
      _ = ε / 2 := by field_simp [hden.ne']
  linarith

private def horizVert (B : TriangularRobot) : Fin 3 → Point3 := ![B.p₀, B.p₁, B.p₂]

private structure HorizSetup (B : TriangularRobot) (scene : ObstacleScene) where
  hhoriz : B.p₀ 2 = 0 ∧ B.p₁ 2 = 0 ∧ B.p₂ 2 = 0
  hgp : TriangularGeneralPosition B scene
  hn1 : ∀ T ∈ scene.allFaces, T.normal 1 ≠ 0
  hpz : ∀ i : Fin 3, horizVert B i 2 = 0
  hsegB : ∀ i j : Fin 3, segment ℝ (horizVert B i) (horizVert B j) ⊆ B.body
  hz_dist : ∀ T ∈ scene.allFaces, T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2
  subs : Finset Subtriangle
  hsubs_card : subs.card ≤ 2 * scene.faceCount
  hsub_parent : ∀ f ∈ subs, f.parent ∈ scene.allFaces
  hsub_from_split : ∀ T (hT : T ∈ scene.allFaces),
    (splitTriangle T (hz_dist T hT) (hn1 T hT)).1 ∈ subs ∧
    (splitTriangle T (hz_dist T hT) (hn1 T hT)).2 ∈ subs
  hslope_ne : ∀ f₁ ∈ subs, ∀ f₂ ∈ subs, f₁.parent ≠ f₂.parent → f₁.slopeX ≠ f₂.slopeX
  hcross_edge : ∀ (i j : Fin 3), i ≠ j → ∀ T ∈ scene.allFaces,
    inner ℝ T.normal (horizVert B j - horizVert B i) ≠ 0
  hw_slope : ∀ (i j : Fin 3), i ≠ j → ∀ f ∈ subs,
    (horizVert B j - horizVert B i) 1 - f.slopeX * (horizVert B j - horizVert B i) 0 ≠ 0
  hsub_disj_open : ∀ f₁ ∈ subs, ∀ f₂ ∈ subs, f₁ ≠ f₂ →
    ∀ z x : ℝ, z ∈ Ioo f₁.zMin f₁.zMax → z ∈ Ioo f₂.zMin f₂.zMax →
    x ∈ Ioo (f₁.xL z) (f₁.xR z) → x ∈ Ioo (f₂.xL z) (f₂.xR z) →
    f₁.yOf x z ≠ f₂.yOf x z

private noncomputable def mkHorizSetup (B : TriangularRobot) (scene : ObstacleScene)
    (hhoriz : B.p₀ 2 = 0 ∧ B.p₁ 2 = 0 ∧ B.p₂ 2 = 0)
    (hgp : TriangularGeneralPosition B scene)
    (hn1 : ∀ T ∈ scene.allFaces, T.normal 1 ≠ 0) : HorizSetup B scene := by
  classical
  have hpz : ∀ i : Fin 3, horizVert B i 2 = 0 := fun i => by
    fin_cases i <;> simp [horizVert, hhoriz]
  have hsegB : ∀ i j : Fin 3, segment ℝ (horizVert B i) (horizVert B j) ⊆ B.body := fun i j => by
    have hcvx : Convex ℝ B.body := convex_convexHull ℝ _
    have hmem : ∀ k : Fin 3, horizVert B k ∈ B.body := fun k => by
      fin_cases k <;> exact subset_convexHull ℝ _ (by simp [horizVert])
    exact hcvx.segment_subset (hmem i) (hmem j)
  have hBn0 : B.normal 0 = 0 := by
    simp only [TriangularRobot.normal_eq_cross3, cross3_zero,       PiLp.sub_apply, hhoriz.1,
      hhoriz.2.1,
      hhoriz.2.2]; ring
  have hBn1 : B.normal 1 = 0 := by
    simp only [TriangularRobot.normal_eq_cross3, cross3_one,       PiLp.sub_apply, hhoriz.1,
      hhoriz.2.1,
      hhoriz.2.2]; ring
  have hBn2 : B.normal 2 ≠ 0 := fun h0 => B.hnoncol (point3_ext hBn0 hBn1 h0)
  have hz_dist : ∀ T ∈ scene.allFaces, T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2 := by
    intro T hT
    have h := hgp.face_verts_distinct_height T hT
    simp only [inner_point3, hBn0, hBn1, zero_mul, zero_add] at h
    exact ⟨fun heq => h.1 (by rw [heq]), fun heq => h.2.1 (by rw [heq]),
      fun heq => h.2.2 (by rw [heq])⟩
  let hFfin := scene.finite_allFaces
  let Fset : Finset ObstacleTriangle := hFfin.toFinset
  have hFcard : Fset.card = scene.faceCount := (Set.ncard_eq_toFinset_card _ hFfin).symm
  let splitOpt : ObstacleTriangle → Finset Subtriangle := fun T =>
    if h : T ∈ scene.allFaces then
      let pr := splitTriangle T (hz_dist T h) (hn1 T h)
      {pr.1, pr.2}
    else ∅
  let subs : Finset Subtriangle := Fset.biUnion splitOpt
  have hsubs_card : subs.card ≤ 2 * scene.faceCount := by
    rw [← hFcard]
    calc subs.card ≤ ∑ T ∈ Fset, (splitOpt T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ Fset, 2 := Finset.sum_le_sum fun T _ => by
          dsimp only [splitOpt]; split_ifs
          · exact (Finset.card_insert_le _ _).trans (by simp)
          · simp
      _ = 2 * Fset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub_parent : ∀ f ∈ subs, f.parent ∈ scene.allFaces := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨T, hTF, hfT⟩
    have hT : T ∈ scene.allFaces := hFfin.mem_toFinset.mp hTF
    simp only [splitOpt, hT, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hfT
    rcases hfT with rfl | rfl <;> simpa using hT
  have hsub_from_split : ∀ T (hT : T ∈ scene.allFaces),
      (splitTriangle T (hz_dist T hT) (hn1 T hT)).1 ∈ subs ∧
      (splitTriangle T (hz_dist T hT) (hn1 T hT)).2 ∈ subs := by
    intro T hT
    have hTF : T ∈ Fset := hFfin.mem_toFinset.mpr hT
    constructor <;> refine Finset.mem_biUnion.mpr ⟨T, hTF, ?_⟩ <;> simp [splitOpt, hT]
  have hsub_slope : ∀ f ∈ subs, f.slopeX = -(f.parent.normal 0 / f.parent.normal 1) := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨T, hTF, hfT⟩
    have hT : T ∈ scene.allFaces := hFfin.mem_toFinset.mp hTF
    simp only [splitOpt, hT, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hfT
    rcases hfT with rfl | rfl <;> simp
  have hslope_ne : ∀ f₁ ∈ subs, ∀ f₂ ∈ subs, f₁.parent ≠ f₂.parent → f₁.slopeX ≠ f₂.slopeX := by
    intro f₁ hf₁ f₂ hf₂ hne
    have hT₁ := hsub_parent f₁ hf₁
    have hT₂ := hsub_parent f₂ hf₂
    have hdet := hgp.distinct_face_slices_nonparallel f₁.parent hT₁ f₂.parent hT₂ hne
    rw [det3_eq_coords, hBn0, hBn1] at hdet
    have h2d : f₁.parent.normal 0 * f₂.parent.normal 1 -
        f₁.parent.normal 1 * f₂.parent.normal 0 ≠ 0 := by
      intro h0; apply hdet; linear_combination B.normal 2 * h0
    rw [hsub_slope f₁ hf₁, hsub_slope f₂ hf₂]
    intro heq
    apply h2d
    have hn11 := hn1 f₁.parent hT₁
    have hn21 := hn1 f₂.parent hT₂
    field_simp [hn11, hn21] at heq
    linarith
  have hcross_edge : ∀ (i j : Fin 3), i ≠ j → ∀ T ∈ scene.allFaces,
      inner ℝ T.normal (horizVert B j - horizVert B i) ≠ 0 := by
    intro i j hij T hT
    have h := hgp.face_not_parallel_edge T hT
    fin_cases i <;> fin_cases j <;> simp only [horizVert, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
    all_goals try exact absurd rfl hij
    all_goals try exact h.1
    all_goals try exact h.2.1
    all_goals try exact h.2.2
    · rw [show B.p₀ - B.p₁ = -(B.p₁ - B.p₀) by abel, inner_neg_right]; exact neg_ne_zero.mpr h.1
    · rw [show B.p₀ - B.p₂ = -(B.p₂ - B.p₀) by abel, inner_neg_right]; exact neg_ne_zero.mpr h.2.1
    · rw [show B.p₁ - B.p₂ = -(B.p₂ - B.p₁) by abel, inner_neg_right]; exact neg_ne_zero.mpr h.2.2
  have hw_slope : ∀ (i j : Fin 3), i ≠ j → ∀ f ∈ subs,
      (horizVert B j - horizVert B i) 1 - f.slopeX * (horizVert B j - horizVert B i) 0 ≠ 0 := by
    intro i j hij f hf
    have hT := hsub_parent f hf
    have hc := hcross_edge i j hij f.parent hT
    rw [inner_point3] at hc
    have hw2 : (horizVert B j - horizVert B i) 2 = 0 := by simp [hpz i, hpz j]
    rw [hw2, mul_zero, add_zero] at hc
    rw [hsub_slope f hf]
    intro h0
    apply hc
    have hn := hn1 f.parent hT
    field_simp [hn] at h0
    linarith
  have hsub_disj_open : ∀ f₁ ∈ subs, ∀ f₂ ∈ subs, f₁ ≠ f₂ →
      ∀ z x : ℝ, z ∈ Ioo f₁.zMin f₁.zMax → z ∈ Ioo f₂.zMin f₂.zMax →
      x ∈ Ioo (f₁.xL z) (f₁.xR z) → x ∈ Ioo (f₂.xL z) (f₂.xR z) →
      f₁.yOf x z ≠ f₂.yOf x z := by
    intro f₁ hf₁ f₂ hf₂ hne z x hz1 hz2 hx1 hx2 hy
    by_cases hp_eq : f₁.parent = f₂.parent
    · rcases Finset.mem_biUnion.mp hf₁ with ⟨T₁, hTF₁, hfT₁⟩
      rcases Finset.mem_biUnion.mp hf₂ with ⟨T₂, hTF₂, hfT₂⟩
      have hT₁ := hFfin.mem_toFinset.mp hTF₁
      have hT₂ := hFfin.mem_toFinset.mp hTF₂
      simp only [splitOpt, hT₁, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hfT₁
      simp only [splitOpt, hT₂, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hfT₂
      have hTeq : T₁ = T₂ := by
        rcases hfT₁ with rfl | rfl <;> rcases hfT₂ with rfl | rfl <;> simpa using hp_eq
      subst hTeq
      have hzm := splitTriangle_fst_zMax_eq_snd_zMin T₁ (hz_dist T₁ hT₁) (hn1 T₁ hT₁)
      rcases hfT₁ with rfl | rfl <;> rcases hfT₂ with rfl | rfl
      · exact hne rfl
      · linarith [hz1.2, hz2.1, hzm]
      · linarith [hz1.1, hz2.2, hzm]
      · exact hne rfl
    · have h1 : f₁.ptOf x z ∈ f₁.parent.relint := f₁.hrelint z x (f₁.Ioo_subset_activeZ hz1) hx1
      have h2 : f₁.ptOf x z ∈ f₂.parent.relint := by
        have hpt : f₁.ptOf x z = f₂.ptOf x z :=
          point3_ext (by simp ) (by simpa  using hy)
            (by simp )
        rw [hpt]
        exact f₂.hrelint z x (f₂.Ioo_subset_activeZ hz2) hx2
      exact Set.disjoint_left.mp
        (scene.allFaces_relint_disjoint (hsub_parent f₁ hf₁) (hsub_parent f₂ hf₂) hp_eq) h1 h2
  exact ⟨hhoriz, hgp, hn1, hpz, hsegB, hz_dist, subs, hsubs_card, hsub_parent, hsub_from_split,
    hslope_ne, hcross_edge, hw_slope, hsub_disj_open⟩

private def hValidPair (B : TriangularRobot) (isRight : Bool) (f₁ f₂ : Subtriangle)
    (i j : Fin 3) : Prop :=
  f₂.parent ≠ f₁.parent ∧
  (∃ z₀ ∈ coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i),
    doubleContactX f₁ f₂ (horizVert B j - horizVert B i) z₀ +
      (horizVert B j - horizVert B i) 0 ∈ Ioo (f₂.xL z₀) (f₂.xR z₀)) ∧
  (coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i)).Nonempty ∧
  ¬ (coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i)).Subsingleton

private noncomputable def hSegOf (B : TriangularRobot) (isRight : Bool) (f₁ f₂ : Subtriangle)
    (i j : Fin 3) : Option NonverticalSegment := by
  classical
  exact if hValidPair B isRight f₁ f₂ i j then
    coveringSeg isRight f₁ f₂ (horizVert B j - horizVert B i)
  else none

private noncomputable def hFam {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (isRight : Bool) (f₁ : Subtriangle) (i j : Fin 3) :
    Finset NonverticalSegment := by
  classical
  exact (S.subs.image (fun f₂ => hSegOf B isRight f₁ f₂ i j)).biUnion Option.toFinset

private noncomputable def hBp {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (b : Bool) (f : Subtriangle) (a c : Fin 3) : Finset ℝ := by
  classical
  exact (hFam S b f a c).image NonverticalSegment.xLeft ∪
    (hFam S b f a c).image NonverticalSegment.xRight

private lemma hFam_card {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (isRight : Bool) (f₁ : Subtriangle) (i j : Fin 3) :
    (hFam S isRight f₁ i j).card ≤ S.subs.card := by
  classical
  calc (hFam S isRight f₁ i j).card
      ≤ ∑ o ∈ S.subs.image (fun f₂ => hSegOf B isRight f₁ f₂ i j), o.toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _o ∈ S.subs.image (fun f₂ => hSegOf B isRight f₁ f₂ i j), 1 :=
        Finset.sum_le_sum fun o _ => by cases o <;> simp
    _ = (S.subs.image (fun f₂ => hSegOf B isRight f₁ f₂ i j)).card := by simp
    _ ≤ S.subs.card := Finset.card_image_le

private lemma hBp_card {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (b : Bool) (f : Subtriangle) (a c : Fin 3) :
    (hBp S b f a c).card ≤ 2 * S.subs.card := by
  classical
  calc (hBp S b f a c).card
      ≤ ((hFam S b f a c).image NonverticalSegment.xLeft).card +
          ((hFam S b f a c).image NonverticalSegment.xRight).card := Finset.card_union_le _ _
    _ ≤ (hFam S b f a c).card + (hFam S b f a c).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ S.subs.card + S.subs.card :=
        Nat.add_le_add (hFam_card S b f a c) (hFam_card S b f a c)
    _ = 2 * S.subs.card := by ring

private lemma hOpen_of_validPair {B : TriangularRobot} {isRight : Bool} {f₁ f₂ : Subtriangle}
    {i j : Fin 3} {seg : NonverticalSegment} (hval : hValidPair B isRight f₁ f₂ i j)
    (hdom : Icc seg.xLeft seg.xRight = coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i))
    {z : ℝ} (hz : z ∈ Ioo seg.xLeft seg.xRight) :
    z ∈ Ioo f₂.zMin f₂.zMax ∧
    doubleContactX f₁ f₂ (horizVert B j - horizVert B i) z +
      (horizVert B j - horizVert B i) 0 ∈ Ioo (f₂.xL z) (f₂.xR z) := by
  have hsub2 : Icc seg.xLeft seg.xRight ⊆ Icc f₂.zMin f₂.zMax := by
    rw [hdom]; intro t ht; cases isRight <;> exact ht.1.2.1
  have hz2 : z ∈ Ioo f₂.zMin f₂.zMax :=
    ⟨lt_of_le_of_lt (hsub2 ⟨le_rfl, seg.hx.le⟩).1 hz.1,
     lt_of_lt_of_le hz.2 (hsub2 ⟨seg.hx.le, le_rfl⟩).2⟩
  refine ⟨hz2, ?_⟩
  rcases hval.2.1 with ⟨z₀, _, hz₀Ioo⟩
  have hLdom : seg.xLeft ∈ coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i) :=
    hdom ▸ ⟨le_rfl, seg.hx.le⟩
  have hRdom : seg.xRight ∈ coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i) :=
    hdom ▸ ⟨seg.hx.le, le_rfl⟩
  let sX := doubleContactSlope f₁ f₂
  let cX := doubleContactIntercept f₁ f₂ (horizVert B j - horizVert B i) +
    (horizVert B j - horizVert B i) 0
  have hX2eq : ∀ t, doubleContactX f₁ f₂ (horizVert B j - horizVert B i) t +
      (horizVert B j - horizVert B i) 0 = sX * t + cX :=
    fun t => by rw [doubleContactX_eq_affine]; dsimp only [sX, cX]; ring
  refine ⟨?_, ?_⟩
  · have h1 := affine_pos_on_Ioo (α := sX - f₂.aSlope) (β := cX - f₂.aInt)
      (a := seg.xLeft) (b := seg.xRight) (t₀ := z₀)
      (by have := hLdom.2.2.1; rw [hX2eq, Subtriangle.xL_eq] at this; linarith)
      (by have := hRdom.2.2.1; rw [hX2eq, Subtriangle.xL_eq] at this; linarith)
      (by have := hz₀Ioo.1; rw [hX2eq, Subtriangle.xL_eq] at this; linarith) hz
    rw [hX2eq, Subtriangle.xL_eq]; linarith
  · have h1 := affine_pos_on_Ioo (α := f₂.bSlope - sX) (β := f₂.bInt - cX)
      (a := seg.xLeft) (b := seg.xRight) (t₀ := z₀)
      (by have := hLdom.2.2.2; rw [hX2eq, Subtriangle.xR_eq] at this; linarith)
      (by have := hRdom.2.2.2; rw [hX2eq, Subtriangle.xR_eq] at this; linarith)
      (by have := hz₀Ioo.2; rw [hX2eq, Subtriangle.xR_eq] at this; linarith) hz
    rw [hX2eq, Subtriangle.xR_eq]; linarith

private lemma hFam_spec {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {isRight f₁ i j seg} (hseg : seg ∈ hFam S isRight f₁ i j) :
    ∃ f₂ ∈ S.subs, hValidPair B isRight f₁ f₂ i j ∧
      coveringSeg isRight f₁ f₂ (horizVert B j - horizVert B i) = some seg ∧
      Icc seg.xLeft seg.xRight = coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i) ∧
      (∀ z, seg.eval z = doubleContactX f₁ f₂ (horizVert B j - horizVert B i) z) ∧
      (∀ z ∈ Ioo seg.xLeft seg.xRight,
        z ∈ Ioo f₂.zMin f₂.zMax ∧
        doubleContactX f₁ f₂ (horizVert B j - horizVert B i) z +
          (horizVert B j - horizVert B i) 0 ∈ Ioo (f₂.xL z) (f₂.xR z)) := by
  classical
  rcases Finset.mem_biUnion.mp hseg with ⟨o, ho, hso⟩
  rcases Finset.mem_image.mp ho with ⟨f₂, hf₂, rfl⟩
  have hval : hValidPair B isRight f₁ f₂ i j := by
    by_contra hnv; simp [hSegOf, hnv] at hso
  have hsome : coveringSeg isRight f₁ f₂ (horizVert B j - horizVert B i) = some seg := by
    simp only [hSegOf, hval, ↓reduceIte] at hso
    cases hcs : coveringSeg isRight f₁ f₂ (horizVert B j - horizVert B i) with
    | none => simp [hcs] at hso
    | some s =>
      simp only [hcs, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hso
      exact hso ▸ rfl
  obtain ⟨seg', hsome', hdom', heval'⟩ :=
    coveringSeg_some_of_not_subsingleton hval.2.2.1 hval.2.2.2
  have hseq : seg' = seg := Option.some.inj (hsome'.symm.trans hsome)
  subst hseq
  exact ⟨f₂, hf₂, hval, hsome', hdom', heval', fun z hz => hOpen_of_validPair hval hdom' hz⟩

private lemma hFam_disj {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (isRight : Bool) (f₁ : Subtriangle) (hf₁ : f₁ ∈ S.subs)
    (i j : Fin 3) : PairwiseOpenDisjointSegs (hFam S isRight f₁ i j) := by
  intro s₁ hs₁ s₂ hs₂ hne
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  obtain ⟨g₁, hg₁, hval₁, hcs₁, _, hev₁, hopen₁⟩ := hFam_spec S hs₁
  obtain ⟨g₂, hg₂, hval₂, hcs₂, _, hev₂, hopen₂⟩ := hFam_spec S hs₂
  have hgne : g₁ ≠ g₂ := fun heq => by
    subst heq; exact hne (Option.some.inj (hcs₁.symm.trans hcs₂))
  have hz₁ := (hopen₁ (q 0) hq₁.1).1
  have hz₂ := (hopen₂ (q 0) hq₂.1).1
  have hx₁ := (hopen₁ (q 0) hq₁.1).2
  have hx₂ := (hopen₂ (q 0) hq₂.1).2
  have hXeq : doubleContactX f₁ g₁ (horizVert B j - horizVert B i) (q 0) =
      doubleContactX f₁ g₂ (horizVert B j - horizVert B i) (q 0) := by
    rw [← hev₁, ← hev₂]; exact hq₁.2.symm.trans hq₂.2
  have hyeq : g₁.yOf (doubleContactX f₁ g₁ (horizVert B j - horizVert B i) (q 0) +
        (horizVert B j - horizVert B i) 0) (q 0) =
      g₂.yOf (doubleContactX f₁ g₁ (horizVert B j - horizVert B i) (q 0) +
        (horizVert B j - horizVert B i) 0) (q 0) := by
    rw [← doubleContactX_y_eq (S.hslope_ne f₁ hf₁ g₁ hg₁ hval₁.1.symm), hXeq,
      doubleContactX_y_eq (S.hslope_ne f₁ hf₁ g₂ hg₂ hval₂.1.symm)]
  exact S.hsub_disj_open g₁ hg₁ g₂ hg₂ hgne (q 0)
    (doubleContactX f₁ g₁ (horizVert B j - horizVert B i) (q 0) +
      (horizVert B j - horizVert B i) 0) hz₁ hz₂ hx₁ (hXeq ▸ hx₂) hyeq

private lemma hFam_f_unique {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {isRight f₁ i j} (hf₁ : f₁ ∈ S.subs)
    {g₁ g₂ : Subtriangle} {seg : NonverticalSegment}
    (hg₁ : g₁ ∈ S.subs) (hg₂ : g₂ ∈ S.subs)
    (hval₁ : hValidPair B isRight f₁ g₁ i j) (hval₂ : hValidPair B isRight f₁ g₂ i j)
    (hcs₁ : coveringSeg isRight f₁ g₁ (horizVert B j - horizVert B i) = some seg)
    (hcs₂ : coveringSeg isRight f₁ g₂ (horizVert B j - horizVert B i) = some seg) : g₁ = g₂ := by
  by_contra hne
  let zmid : ℝ := (seg.xLeft + seg.xRight) / 2
  have hzmid : zmid ∈ Ioo seg.xLeft seg.xRight := by
    dsimp only [zmid]; exact ⟨by linarith [seg.hx], by linarith [seg.hx]⟩
  obtain ⟨s₁', hs₁', hdom₁, hev₁⟩ := coveringSeg_some_of_not_subsingleton hval₁.2.2.1 hval₁.2.2.2
  obtain ⟨s₂', hs₂', hdom₂, hev₂⟩ := coveringSeg_some_of_not_subsingleton hval₂.2.2.1 hval₂.2.2.2
  rw [Option.some.inj (hs₁'.symm.trans hcs₁)] at hdom₁ hev₁
  rw [Option.some.inj (hs₂'.symm.trans hcs₂)] at hdom₂ hev₂
  have ho1 := hOpen_of_validPair hval₁ hdom₁ hzmid
  have ho2 := hOpen_of_validPair hval₂ hdom₂ hzmid
  have hXeq : doubleContactX f₁ g₁ (horizVert B j - horizVert B i) zmid =
      doubleContactX f₁ g₂ (horizVert B j - horizVert B i) zmid :=
    (hev₁ zmid).symm.trans (hev₂ zmid)
  have hyeq : g₁.yOf (doubleContactX f₁ g₁ (horizVert B j - horizVert B i) zmid +
        (horizVert B j - horizVert B i) 0) zmid =
      g₂.yOf (doubleContactX f₁ g₁ (horizVert B j - horizVert B i) zmid +
        (horizVert B j - horizVert B i) 0) zmid := by
    rw [← doubleContactX_y_eq (S.hslope_ne f₁ hf₁ g₁ hg₁ hval₁.1.symm), hXeq,
      doubleContactX_y_eq (S.hslope_ne f₁ hf₁ g₂ hg₂ hval₂.1.symm)]
  exact S.hsub_disj_open g₁ hg₁ g₂ hg₂ hne zmid
    (doubleContactX f₁ g₁ (horizVert B j - horizVert B i) zmid +
      (horizVert B j - horizVert B i) 0) ho1.1 ho2.1 ho1.2 (hXeq ▸ ho2.2) hyeq

private lemma hMem_openEnv {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {isRight : Bool} {f₁ : Subtriangle} {i j : Fin 3} {v : Point3}
    (hf₁ : f₁ ∈ S.subs) (hij : i ≠ j)
    (hfree : IsFreePlacement B.body scene v)
    (hm1 : f₁.MemOpenActive (horizVert B i + v))
    {seg : NonverticalSegment} (hseg : seg ∈ hFam S isRight f₁ i j)
    (hv2 : v 2 ∈ Ioo seg.xLeft seg.xRight) :
    if isRight then (horizVert B i + v) 0 ≤ seg.eval (v 2)
    else seg.eval (v 2) ≤ (horizVert B i + v) 0 := by
  obtain ⟨g, hg, hval, _, hdom, hev, hopen⟩ := hFam_spec S hseg
  have hdom_mem : v 2 ∈ coveringDom isRight f₁ g (horizVert B j - horizVert B i) :=
    hdom ▸ Ioo_subset_Icc_self hv2
  have hgz : v 2 ∈ g.activeZ := g.Ioo_subset_activeZ (hopen (v 2) hv2).1
  have hp1z : (horizVert B i + v) 2 = v 2 := by simp [S.hpz i]
  have hv1_pt : horizVert B i + v = f₁.ptOf ((horizVert B i + v) 0) (v 2) :=
    point3_ext (by simp ) (by simpa [hp1z] using hm1.2.2)
      (by simpa  using hp1z)
  have hm1x : (horizVert B i + v) 0 ∈ Ioo (f₁.xL (v 2)) (f₁.xR (v 2)) := by
    simpa [hp1z] using hm1.2.1
  rw [hev]
  cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_contra hlt; push Not at hlt
    exact illegal_of_coversLeft (S.hsegB i j) ⟨S.hpz i, S.hpz j⟩ (S.hsub_parent g hg)
      (S.hslope_ne f₁ hf₁ g hg hval.1.symm) (S.hw_slope i j hij f₁ hf₁) (S.hw_slope i j hij g hg)
      (S.hcross_edge i j hij g.parent (S.hsub_parent g hg)) hgz hdom_mem.1 hdom_mem.2.2
      rfl hv1_pt hlt hm1x.1 hfree
  · simp only [↓reduceIte]
    by_contra hgt; push Not at hgt
    exact illegal_of_coversRight (S.hsegB i j) ⟨S.hpz i, S.hpz j⟩ (S.hsub_parent g hg)
      (S.hslope_ne f₁ hf₁ g hg hval.1.symm) (S.hw_slope i j hij f₁ hf₁) (S.hw_slope i j hij g hg)
      (S.hcross_edge i j hij g.parent (S.hsub_parent g hg)) hgz hdom_mem.1 hdom_mem.2.2
      rfl hv1_pt hgt hm1x.2 hfree

private lemma hX1_of_realize {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {f₁ f₂ : Subtriangle} {i j : Fin 3} {v : Point3}
    (hf₁ : f₁ ∈ S.subs) (hf₂ : f₂ ∈ S.subs) (hpar : f₂.parent ≠ f₁.parent)
    (hm1 : f₁.MemOpenActive (horizVert B i + v))
    (hm2 : f₂.MemOpenActive (horizVert B j + v)) :
    (horizVert B i + v) 0 = doubleContactX f₁ f₂ (horizVert B j - horizVert B i) (v 2) := by
  have hp1z : (horizVert B i + v) 2 = v 2 := by simp [S.hpz i]
  have hp2z : (horizVert B j + v) 2 = v 2 := by simp [S.hpz j]
  have hy1 : (horizVert B i + v) 1 = f₁.yOf ((horizVert B i + v) 0) (v 2) := by
    simpa [hp1z] using hm1.2.2
  have hy2 : (horizVert B j + v) 1 = f₂.yOf ((horizVert B j + v) 0) (v 2) := by
    simpa [hp2z] using hm2.2.2
  have hx2 : (horizVert B j + v) 0 =
      (horizVert B i + v) 0 + (horizVert B j - horizVert B i) 0 := by simp; ring
  have hy2' : (horizVert B j + v) 1 =
      (horizVert B i + v) 1 + (horizVert B j - horizVert B i) 1 := by simp; ring
  have hne : f₁.slopeX - f₂.slopeX ≠ 0 := sub_ne_zero.mpr (S.hslope_ne f₁ hf₁ f₂ hf₂ hpar.symm)
  simp only [doubleContactX_eq, sliceInterX_eq, coverOffset_eq]
  simp only [Subtriangle.yOf_eq, hx2] at hy1 hy2
  field_simp [hne]
  linarith

private lemma hV_unique_of_z {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {f₁ f₂ : Subtriangle} {i j : Fin 3} {v₁ v₂ : Point3}
    (hf₁ : f₁ ∈ S.subs) (hf₂ : f₂ ∈ S.subs) (hpar : f₂.parent ≠ f₁.parent)
    (hm1a : f₁.MemOpenActive (horizVert B i + v₁)) (hm2a : f₂.MemOpenActive (horizVert B j + v₁))
    (hm1b : f₁.MemOpenActive (horizVert B i + v₂)) (hm2b : f₂.MemOpenActive (horizVert B j + v₂))
    (hz : v₁ 2 = v₂ 2) : v₁ = v₂ := by
  have hpx : (horizVert B i + v₁) 0 = (horizVert B i + v₂) 0 := by
    rw [hX1_of_realize S hf₁ hf₂ hpar hm1a hm2a, hX1_of_realize S hf₁ hf₂ hpar hm1b hm2b, hz]
  have hpy : (horizVert B i + v₁) 1 = (horizVert B i + v₂) 1 := by
    have hp1z : (horizVert B i + v₁) 2 = v₁ 2 := by simp [S.hpz i]
    have hp2z : (horizVert B i + v₂) 2 = v₂ 2 := by simp [S.hpz i]
    have hy1 : (horizVert B i + v₁) 1 = f₁.yOf ((horizVert B i + v₁) 0) (v₁ 2) := by
      simpa [hp1z] using hm1a.2.2
    have hy2 : (horizVert B i + v₂) 1 = f₁.yOf ((horizVert B i + v₂) 0) (v₂ 2) := by
      simpa [hp2z] using hm1b.2.2
    rw [hy1, hy2, hpx, hz]
  apply point3_ext
  · simp only [PiLp.add_apply] at hpx; linarith
  · simp only [PiLp.add_apply] at hpy; linarith
  · exact hz

private lemma hV_unique_triple {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {f₀ f₁ f₂ : Subtriangle}
    (hf₀ : f₀ ∈ S.subs) (hf₁ : f₁ ∈ S.subs) (hf₂ : f₂ ∈ S.subs)
    (h01 : f₀.parent ≠ f₁.parent) (h02 : f₀.parent ≠ f₂.parent) (h12 : f₁.parent ≠ f₂.parent) :
    {v : Point3 | f₀.MemOpenActive (horizVert B 0 + v) ∧
      f₁.MemOpenActive (horizVert B 1 + v) ∧
      f₂.MemOpenActive (horizVert B 2 + v)}.Subsingleton := by
  intro v₁ hv₁ v₂ hv₂
  exact S.hgp.three_vertex_unique f₀.parent (S.hsub_parent f₀ hf₀) f₁.parent (S.hsub_parent f₁ hf₁)
    f₂.parent (S.hsub_parent f₂ hf₂) h01 h02 h12
    ⟨f₀.parent.relint_subset_toSet (f₀.mem_parent_relint_of_memOpenActive hv₁.1),
     f₁.parent.relint_subset_toSet (f₁.mem_parent_relint_of_memOpenActive hv₁.2.1),
     f₂.parent.relint_subset_toSet (f₂.mem_parent_relint_of_memOpenActive hv₁.2.2)⟩
    ⟨f₀.parent.relint_subset_toSet (f₀.mem_parent_relint_of_memOpenActive hv₂.1),
     f₁.parent.relint_subset_toSet (f₁.mem_parent_relint_of_memOpenActive hv₂.2.1),
     f₂.parent.relint_subset_toSet (f₂.mem_parent_relint_of_memOpenActive hv₂.2.2)⟩

private lemma hDom_of_realize {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {a c : Fin 3} {b : Bool} {fa fc : Subtriangle} {v : Point3}
    (hfa : fa ∈ S.subs) (hfc : fc ∈ S.subs) (hpar : fc.parent ≠ fa.parent)
    (hma : fa.MemOpenActive (horizVert B a + v)) (hmc : fc.MemOpenActive (horizVert B c + v))
    (hcv : if b then CoversRight fa fc (horizVert B c - horizVert B a) (v 2)
      else CoversLeft fa fc (horizVert B c - horizVert B a) (v 2)) :
    v 2 ∈ coveringDom b fa fc (horizVert B c - horizVert B a) ∧
    doubleContactX fa fc (horizVert B c - horizVert B a) (v 2) +
      (horizVert B c - horizVert B a) 0 ∈ Ioo (fc.xL (v 2)) (fc.xR (v 2)) := by
  have hX := hX1_of_realize S hfa hfc hpar hma hmc
  have hpaz : (horizVert B a + v) 2 = v 2 := by simp [S.hpz a]
  have hpcz : (horizVert B c + v) 2 = v 2 := by simp [S.hpz c]
  have hcx : (horizVert B c + v) 0 =
      (horizVert B a + v) 0 + (horizVert B c - horizVert B a) 0 := by simp; ring
  have hcIoo : doubleContactX fa fc (horizVert B c - horizVert B a) (v 2) +
      (horizVert B c - horizVert B a) 0 ∈ Ioo (fc.xL (v 2)) (fc.xR (v 2)) := by
    rw [← hX, ← hcx]; simpa [hpcz] using hmc.2.1
  exact ⟨⟨hcv, hX ▸ Ioo_subset_Icc_self (by simpa [hpaz] using hma.2.1),
    Ioo_subset_Icc_self hcIoo⟩, hcIoo⟩

private lemma hValidPair_of_realize {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {a c : Fin 3} {b : Bool} {fa fc : Subtriangle}
    {v : Point3} (hfa : fa ∈ S.subs) (hfc : fc ∈ S.subs) (hpar : fc.parent ≠ fa.parent)
    (hma : fa.MemOpenActive (horizVert B a + v)) (hmc : fc.MemOpenActive (horizVert B c + v))
    (hcv : if b then CoversRight fa fc (horizVert B c - horizVert B a) (v 2)
      else CoversLeft fa fc (horizVert B c - horizVert B a) (v 2))
    (hns : ¬ (coveringDom b fa fc (horizVert B c - horizVert B a)).Subsingleton) :
    hValidPair B b fa fc a c := by
  have hd := hDom_of_realize S hfa hfc hpar hma hmc hcv
  exact ⟨hpar, ⟨v 2, hd.1, hd.2⟩, ⟨v 2, hd.1⟩, hns⟩

private lemma hMkSeg_of_realize {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {a c : Fin 3} {b : Bool} {fa fc : Subtriangle}
    {v : Point3} (hfa : fa ∈ S.subs) (hfc : fc ∈ S.subs) (hpar : fc.parent ≠ fa.parent)
    (hma : fa.MemOpenActive (horizVert B a + v)) (hmc : fc.MemOpenActive (horizVert B c + v))
    (hcv : if b then CoversRight fa fc (horizVert B c - horizVert B a) (v 2)
      else CoversLeft fa fc (horizVert B c - horizVert B a) (v 2))
    (hns : ¬ (coveringDom b fa fc (horizVert B c - horizVert B a)).Subsingleton) :
    ∃ s ∈ hFam S b fa a c, coveringSeg b fa fc (horizVert B c - horizVert B a) = some s ∧
      mkPoint2 (v 2) ((horizVert B a + v) 0) ∈ s.toSet := by
  classical
  have hX := hX1_of_realize S hfa hfc hpar hma hmc
  have hd := hDom_of_realize S hfa hfc hpar hma hmc hcv
  have hval : hValidPair B b fa fc a c := ⟨hpar, ⟨v 2, hd.1, hd.2⟩, ⟨v 2, hd.1⟩, hns⟩
  obtain ⟨s, hcs, hsd, hev⟩ := coveringSeg_some_of_not_subsingleton ⟨v 2, hd.1⟩ hns
  refine ⟨s, Finset.mem_biUnion.mpr
    ⟨some s, Finset.mem_image.mpr ⟨fc, hfc, by simp [hSegOf, hval, hcs]⟩, by simp⟩,
    hcs, ⟨by simp [hsd, hd.1], by simp [hev, hX]⟩⟩

private def hSingDom {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (i j : Fin 3) (isRight : Bool) : Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ f₁ ∈ S.subs, ∃ f₂ ∈ S.subs, f₂.parent ≠ f₁.parent ∧
      f₁.MemOpenActive (horizVert B i + v) ∧ f₂.MemOpenActive (horizVert B j + v) ∧
      v 2 ∈ coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i) ∧
      (coveringDom isRight f₁ f₂ (horizVert B j - horizVert B i)).Subsingleton}

private lemma hSingDom_le {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (i j : Fin 3) (isRight : Bool) :
    (hSingDom S i j isRight).Finite ∧ (hSingDom S i j isRight).ncard ≤ S.subs.card ^ 2 := by
  have hsub : hSingDom S i j isRight ⊆
      ⋃ pr ∈ ((S.subs ×ˢ S.subs : Finset _) : Set (Subtriangle × Subtriangle)),
        {v | pr.2.parent ≠ pr.1.parent ∧
          pr.1.MemOpenActive (horizVert B i + v) ∧ pr.2.MemOpenActive (horizVert B j + v) ∧
          v 2 ∈ coveringDom isRight pr.1 pr.2 (horizVert B j - horizVert B i) ∧
          (coveringDom isRight pr.1 pr.2 (horizVert B j - horizVert B i)).Subsingleton} := by
    rintro v ⟨_, f₁, hf₁, f₂, hf₂, hpar, hm1, hm2, hdom, hss⟩
    exact Set.mem_iUnion₂.mpr ⟨(f₁, f₂), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hf₁, hf₂⟩),
      hpar, hm1, hm2, hdom, hss⟩
  have hU := ncard_biUnion_finset_le (S.subs ×ˢ S.subs)
    (fun pr => {v | pr.2.parent ≠ pr.1.parent ∧
      pr.1.MemOpenActive (horizVert B i + v) ∧ pr.2.MemOpenActive (horizVert B j + v) ∧
      v 2 ∈ coveringDom isRight pr.1 pr.2 (horizVert B j - horizVert B i) ∧
      (coveringDom isRight pr.1 pr.2 (horizVert B j - horizVert B i)).Subsingleton})
    1
    (fun pr hpr => by
      refine Set.Subsingleton.finite fun v₁ hv₁ v₂ hv₂ => ?_
      have hpr' := Finset.mem_product.mp hpr
      exact hV_unique_of_z S hpr'.1 hpr'.2 hv₁.1 hv₁.2.1 hv₁.2.2.1 hv₂.2.1 hv₂.2.2.1
        (hv₁.2.2.2.2 hv₁.2.2.2.1 hv₂.2.2.2.1))
    (fun pr hpr => by
      refine ncard_le_one_sub fun v₁ hv₁ v₂ hv₂ => ?_
      have hpr' := Finset.mem_product.mp hpr
      exact hV_unique_of_z S hpr'.1 hpr'.2 hv₁.1 hv₁.2.1 hv₁.2.2.1 hv₂.2.1 hv₂.2.2.1
        (hv₁.2.2.2.2 hv₁.2.2.2.1 hv₂.2.2.2.1))
  refine ⟨hU.1.subset hsub, (Set.ncard_le_ncard hsub hU.1).trans ?_⟩
  simpa [Finset.card_product, sq] using hU.2

private def hNonCirc {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (i j k : Fin 3) (b₁ b₂ : Bool) : Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ f₁ ∈ S.subs, ∃ f₂ ∈ S.subs, ∃ f₃ ∈ S.subs,
      f₁.parent ≠ f₂.parent ∧ f₁.parent ≠ f₃.parent ∧ f₂.parent ≠ f₃.parent ∧
      f₁.MemOpenActive (horizVert B i + v) ∧ f₂.MemOpenActive (horizVert B j + v) ∧
      f₃.MemOpenActive (horizVert B k + v) ∧
      (if b₁ then CoversRight f₁ f₂ (horizVert B j - horizVert B i) (v 2)
       else CoversLeft f₁ f₂ (horizVert B j - horizVert B i) (v 2)) ∧
      (if b₂ then CoversRight f₁ f₃ (horizVert B k - horizVert B i) (v 2)
       else CoversLeft f₁ f₃ (horizVert B k - horizVert B i) (v 2)) ∧
      ¬ (coveringDom b₁ f₁ f₂ (horizVert B j - horizVert B i)).Subsingleton ∧
      ¬ (coveringDom b₂ f₁ f₃ (horizVert B k - horizVert B i)).Subsingleton}

private lemma hNonCirc_no_overlap {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (b₁ b₂ : Bool)
    {f₁ : Subtriangle} (hf₁ : f₁ ∈ S.subs) {s₁ s₂ : NonverticalSegment}
    (hs₁ : s₁ ∈ hFam S b₁ f₁ i j) (hs₂ : s₂ ∈ hFam S b₂ f₁ i k) :
    (s₁.toSet ∩ s₂.toSet).Subsingleton := by
  intro q₁ hq₁ q₂ hq₂
  obtain ⟨g₂, hg₂, hval₂, _, hdom₂, hev₂, _⟩ := hFam_spec S hs₁
  obtain ⟨g₃, hg₃, hval₃, _, hdom₃, hev₃, _⟩ := hFam_spec S hs₂
  by_cases hpar23 : g₂.parent = g₃.parent
  · exfalso
    have hXeq : doubleContactX f₁ g₂ (horizVert B j - horizVert B i) (q₁ 0) =
        doubleContactX f₁ g₃ (horizVert B k - horizVert B i) (q₁ 0) :=
      (hev₂ (q₁ 0)).symm.trans (hq₁.1.2.symm.trans (hq₁.2.2.trans (hev₃ (q₁ 0))))
    let z := q₁ 0
    let X := doubleContactX f₁ g₂ (horizVert B j - horizVert B i) z
    let qJ : Point3 :=
      mkPoint3 (X + (horizVert B j - horizVert B i) 0)
        (f₁.yOf X z + (horizVert B j - horizVert B i) 1) z
    let qK : Point3 :=
      mkPoint3 (X + (horizVert B k - horizVert B i) 0)
        (f₁.yOf X z + (horizVert B k - horizVert B i) 1) z
    have hqJ : qJ ∈ g₂.parent.plane := by
      have hyeq := doubleContactX_y_eq (S.hslope_ne f₁ hf₁ g₂ hg₂ hval₂.1.symm)
        (horizVert B j - horizVert B i) z
      change mkPoint3 (X + (horizVert B j - horizVert B i) 0)
        (f₁.yOf X z + (horizVert B j - horizVert B i) 1) z ∈ g₂.parent.plane
      rw [show f₁.yOf X z + (horizVert B j - horizVert B i) 1 =
        g₂.yOf (X + (horizVert B j - horizVert B i) 0) z from hyeq]
      exact g₂.hpt_plane (X + (horizVert B j - horizVert B i) 0) z
    have hqK : qK ∈ g₂.parent.plane := by
      have hyeq := doubleContactX_y_eq (S.hslope_ne f₁ hf₁ g₃ hg₃ hval₃.1.symm)
        (horizVert B k - horizVert B i) z
      rw [← hXeq] at hyeq
      change mkPoint3 (X + (horizVert B k - horizVert B i) 0)
        (f₁.yOf X z + (horizVert B k - horizVert B i) 1) z ∈ g₂.parent.plane
      rw [show f₁.yOf X z + (horizVert B k - horizVert B i) 1 =
        g₃.yOf (X + (horizVert B k - horizVert B i) 0) z from hyeq, hpar23]
      exact g₃.hpt_plane (X + (horizVert B k - horizVert B i) 0) z
    have hdiff : qK - qJ = horizVert B k - horizVert B j := by
      apply point3_ext <;> simp only [qK, qJ, PiLp.sub_apply, mkPoint3_zero, mkPoint3_one,
        mkPoint3_two, S.hpz j, S.hpz k] <;> ring
    have horth : inner ℝ g₂.parent.normal (horizVert B k - horizVert B j) = 0 := by
      rw [← hdiff, show qK - qJ = (qK - g₂.parent.a) - (qJ - g₂.parent.a) by abel,
        inner_sub_right, hqK, hqJ, sub_self]
    exact S.hcross_edge j k hjk g₂.parent (S.hsub_parent g₂ hg₂) horth
  · have mkV : ∀ q : Point2, q ∈ s₁.toSet → q ∈ s₂.toSet →
        ∃ v : Point3, v 2 = q 0 ∧ (horizVert B i + v) 0 = q 1 ∧
          horizVert B i + v ∈ f₁.parent.toSet ∧ horizVert B j + v ∈ g₂.parent.toSet ∧
          horizVert B k + v ∈ g₃.parent.toSet := by
      intro q hq1 hq2
      have hd1 : q 0 ∈ coveringDom b₁ f₁ g₂ (horizVert B j - horizVert B i) := hdom₂ ▸ hq1.1
      have hd2 : q 0 ∈ coveringDom b₂ f₁ g₃ (horizVert B k - horizVert B i) := hdom₃ ▸ hq2.1
      have hq1_eq : q 1 = doubleContactX f₁ g₂ (horizVert B j - horizVert B i) (q 0) :=
        hq1.2.trans (hev₂ (q 0))
      have hq2_eq : q 1 = doubleContactX f₁ g₃ (horizVert B k - horizVert B i) (q 0) :=
        hq2.2.trans (hev₃ (q 0))
      let v : Point3 := f₁.ptOf (q 1) (q 0) - horizVert B i
      have hv2 : v 2 = q 0 := by simp [v, S.hpz i]
      have hpi : horizVert B i + v = f₁.ptOf (q 1) (q 0) := by simp [v]
      have hpi0 : (horizVert B i + v) 0 = q 1 := by simp [hpi]
      have hf1_mem : horizVert B i + v ∈ f₁.parent.toSet := by
        rw [hpi]
        exact subtriangle_pt_mem_toSet f₁ (q 0) (q 1) (by cases b₁ <;> exact hd1.1.1)
          (hq1_eq ▸ hd1.2.1)
      have hg2_mem : horizVert B j + v ∈ g₂.parent.toSet := by
        have hpj : horizVert B j + v =
            g₂.ptOf (q 1 + (horizVert B j - horizVert B i) 0) (q 0) := by
          apply point3_ext
          · simp only [v, Subtriangle.ptOf_zero,             PiLp.add_apply, PiLp.sub_apply]; ring
          · have hy := doubleContactX_y_eq (S.hslope_ne f₁ hf₁ g₂ hg₂ hval₂.1.symm)
              (horizVert B j - horizVert B i) (q 0)
            simp only [v, Subtriangle.ptOf_one,               PiLp.add_apply, PiLp.sub_apply]
            rw [hq1_eq]; simp only [PiLp.sub_apply] at hy; linarith [hy]
          · simp [v, S.hpz i, S.hpz j]
        rw [hpj]
        exact subtriangle_pt_mem_toSet g₂ (q 0) (q 1 + (horizVert B j - horizVert B i) 0)
          (by cases b₁ <;> exact hd1.1.2.1) (hq1_eq ▸ hd1.2.2)
      have hg3_mem : horizVert B k + v ∈ g₃.parent.toSet := by
        have hpk : horizVert B k + v =
            g₃.ptOf (q 1 + (horizVert B k - horizVert B i) 0) (q 0) := by
          apply point3_ext
          · simp only [v, Subtriangle.ptOf_zero,             PiLp.add_apply, PiLp.sub_apply]; ring
          · have hy := doubleContactX_y_eq (S.hslope_ne f₁ hf₁ g₃ hg₃ hval₃.1.symm)
              (horizVert B k - horizVert B i) (q 0)
            simp only [v, Subtriangle.ptOf_one,               PiLp.add_apply, PiLp.sub_apply]
            rw [hq2_eq]; simp only [PiLp.sub_apply] at hy; linarith [hy]
          · simp [v, S.hpz i, S.hpz k]
        rw [hpk]
        exact subtriangle_pt_mem_toSet g₃ (q 0) (q 1 + (horizVert B k - horizVert B i) 0)
          (by cases b₂ <;> exact hd2.1.2.1) (hq2_eq ▸ hd2.2.2)
      exact ⟨v, hv2, hpi0, hf1_mem, hg2_mem, hg3_mem⟩
    obtain ⟨v₁, hv1z, hv1x, hv1i, hv1j, hv1k⟩ := mkV q₁ hq₁.1 hq₁.2
    obtain ⟨v₂, hv2z, hv2x, hv2i, hv2j, hv2k⟩ := mkV q₂ hq₂.1 hq₂.2
    have hv_eq : v₁ = v₂ := by
      have hT1 := S.hsub_parent f₁ hf₁
      have hT2 := S.hsub_parent g₂ hg₂
      have hT3 := S.hsub_parent g₃ hg₃
      fin_cases i <;> fin_cases j <;> fin_cases k
      all_goals try exact absurd rfl hij
      all_goals try exact absurd rfl hik
      all_goals try exact absurd rfl hjk
      · exact S.hgp.three_vertex_unique _ hT1 _ hT2 _ hT3
          hval₂.1.symm hval₃.1.symm hpar23 ⟨hv1i, hv1j, hv1k⟩ ⟨hv2i, hv2j, hv2k⟩
      · exact S.hgp.three_vertex_unique _ hT1 _ hT3 _ hT2
          hval₃.1.symm hval₂.1.symm (Ne.symm hpar23) ⟨hv1i, hv1k, hv1j⟩ ⟨hv2i, hv2k, hv2j⟩
      · exact S.hgp.three_vertex_unique _ hT2 _ hT1 _ hT3
          hval₂.1 hpar23 hval₃.1.symm ⟨hv1j, hv1i, hv1k⟩ ⟨hv2j, hv2i, hv2k⟩
      · exact S.hgp.three_vertex_unique _ hT3 _ hT1 _ hT2
          hval₃.1 (Ne.symm hpar23) hval₂.1.symm ⟨hv1k, hv1i, hv1j⟩ ⟨hv2k, hv2i, hv2j⟩
      · exact S.hgp.three_vertex_unique _ hT2 _ hT3 _ hT1
          hpar23 hval₂.1 hval₃.1 ⟨hv1j, hv1k, hv1i⟩ ⟨hv2j, hv2k, hv2i⟩
      · exact S.hgp.three_vertex_unique _ hT3 _ hT2 _ hT1
          (Ne.symm hpar23) hval₃.1 hval₂.1 ⟨hv1k, hv1j, hv1i⟩ ⟨hv2k, hv2j, hv2i⟩
    exact point2_ext (hv1z.symm.trans ((congrArg (· 2) hv_eq).trans hv2z))
      (hv1x.symm.trans ((congrArg (fun r => (horizVert B i + r) 0) hv_eq).trans hv2x))

private lemma hNonCirc_le {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b₁ b₂ : Bool) :
    (hNonCirc S i j k b₁ b₂).Finite ∧ (hNonCirc S i j k b₁ b₂).ncard ≤ 40 * S.subs.card ^ 2 := by
  classical
  let Piece (f₁ : Subtriangle) : Set Point3 :=
    {v | IsFreePlacement B.body scene v ∧
      ∃ f₂ ∈ S.subs, ∃ f₃ ∈ S.subs,
        f₁.parent ≠ f₂.parent ∧ f₁.parent ≠ f₃.parent ∧ f₂.parent ≠ f₃.parent ∧
        f₁.MemOpenActive (horizVert B i + v) ∧ f₂.MemOpenActive (horizVert B j + v) ∧
        f₃.MemOpenActive (horizVert B k + v) ∧
        (if b₁ then CoversRight f₁ f₂ (horizVert B j - horizVert B i) (v 2)
         else CoversLeft f₁ f₂ (horizVert B j - horizVert B i) (v 2)) ∧
        (if b₂ then CoversRight f₁ f₃ (horizVert B k - horizVert B i) (v 2)
         else CoversLeft f₁ f₃ (horizVert B k - horizVert B i) (v 2)) ∧
        ¬ (coveringDom b₁ f₁ f₂ (horizVert B j - horizVert B i)).Subsingleton ∧
        ¬ (coveringDom b₂ f₁ f₃ (horizVert B k - horizVert B i)).Subsingleton}
  have hcov : hNonCirc S i j k b₁ b₂ ⊆ ⋃ f₁ ∈ (S.subs : Set Subtriangle), Piece f₁ := by
    rintro v ⟨hfree, f₁, hf₁, rest⟩
    exact Set.mem_biUnion hf₁ ⟨hfree, rest⟩
  have hPiece_le : ∀ f₁ ∈ S.subs, (Piece f₁).Finite ∧ (Piece f₁).ncard ≤ 40 * S.subs.card := by
    intro f₁ hf₁
    let S₁ := hFam S b₁ f₁ i j
    let S₂ := hFam S b₂ f₁ i k
    have hD₁ : PairwiseOpenDisjointSegs S₁ := hFam_disj S b₁ f₁ hf₁ i j
    have hD₂ : PairwiseOpenDisjointSegs S₂ := hFam_disj S b₂ f₁ hf₁ i k
    have hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton :=
      fun _ hs₁ _ hs₂ => hNonCirc_no_overlap S hij hik hjk b₁ b₂ hf₁ hs₁ hs₂
    let proj : Point3 → Point2 := fun v => mkPoint2 (v 2) ((horizVert B i + v) 0)
    have hmaps : MapsTo proj (Piece f₁) (OpenEnvelopeIntersections S₁ S₂) := by
      rintro v ⟨hfree, f₂, hf₂, f₃, hf₃, h12, h13, _, hm1, hm2, hm3, hcov1, hcov2, hns1, hns2⟩
      obtain ⟨s₁, hs₁_mem, _, hp_s1⟩ :=
        hMkSeg_of_realize S hf₁ hf₂ h12.symm hm1 hm2 hcov1 hns1
      obtain ⟨s₂, hs₂_mem, _, hp_s2⟩ :=
        hMkSeg_of_realize S hf₁ hf₃ h13.symm hm1 hm3 hcov2 hns2
      refine ⟨⟨s₁, hs₁_mem, s₂, hs₂_mem, hp_s1, hp_s2⟩, ?_, ?_⟩
      · cases b₁
        · right; refine ⟨⟨s₁, hs₁_mem, hp_s1⟩, fun seg hseg hx => ?_⟩
          simpa [proj] using hMem_openEnv S (isRight := false) hf₁ hij hfree hm1 hseg
            (by simpa [proj] using hx)
        · left; refine ⟨⟨s₁, hs₁_mem, hp_s1⟩, fun seg hseg hx => ?_⟩
          simpa [proj] using hMem_openEnv S (isRight := true) hf₁ hij hfree hm1 hseg
            (by simpa [proj] using hx)
      · cases b₂
        · right; refine ⟨⟨s₂, hs₂_mem, hp_s2⟩, fun seg hseg hx => ?_⟩
          simpa [proj] using hMem_openEnv S (isRight := false) hf₁ hik hfree hm1 hseg
            (by simpa [proj] using hx)
        · left; refine ⟨⟨s₂, hs₂_mem, hp_s2⟩, fun seg hseg hx => ?_⟩
          simpa [proj] using hMem_openEnv S (isRight := true) hf₁ hik hfree hm1 hseg
            (by simpa [proj] using hx)
    have hinj : InjOn proj (Piece f₁) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hz : v₁ 2 = v₂ 2 := by simpa [proj] using congrArg (· 0) heq
      have hx : (horizVert B i + v₁) 0 = (horizVert B i + v₂) 0 := by
        simpa [proj] using congrArg (· 1) heq
      rcases hv₁ with ⟨_, _, _, _, _, _, _, _, hm1a, _⟩
      rcases hv₂ with ⟨_, _, _, _, _, _, _, _, hm1b, _⟩
      have hp1z : (horizVert B i + v₁) 2 = v₁ 2 := by simp [S.hpz i]
      have hp2z : (horizVert B i + v₂) 2 = v₂ 2 := by simp [S.hpz i]
      have hy : (horizVert B i + v₁) 1 = (horizVert B i + v₂) 1 := by
        have hy1 : (horizVert B i + v₁) 1 = f₁.yOf ((horizVert B i + v₁) 0) (v₁ 2) := by
          simpa [hp1z] using hm1a.2.2
        have hy2 : (horizVert B i + v₂) 1 = f₁.yOf ((horizVert B i + v₂) 0) (v₂ 2) := by
          simpa [hp2z] using hm1b.2.2
        rw [hy1, hy2, hx, hz]
      apply point3_ext
      · simp only [PiLp.add_apply] at hx; linarith
      · simp only [PiLp.add_apply] at hy; linarith
      · exact hz
    have hOfin : (OpenEnvelopeIntersections S₁ S₂).Finite := by
      have hsub : OpenEnvelopeIntersections S₁ S₂ ⊆
          ⋃ s₁ ∈ (S₁ : Set NonverticalSegment), ⋃ s₂ ∈ (S₂ : Set NonverticalSegment),
            (s₁.toSet ∩ s₂.toSet) := by
        rintro q ⟨⟨s₁, hs₁, s₂, hs₂, hq1, hq2⟩, _, _⟩
        exact Set.mem_biUnion hs₁ (Set.mem_biUnion hs₂ ⟨hq1, hq2⟩)
      exact (S₁.finite_toSet.biUnion fun s₁ hs₁ =>
        S₂.finite_toSet.biUnion fun s₂ hs₂ => (hno s₁ hs₁ s₂ hs₂).finite).subset hsub
    have hPfin : (Piece f₁).Finite :=
      (hOfin.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
    refine ⟨hPfin, ?_⟩
    have h1 : (Piece f₁).ncard = (proj '' Piece f₁).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hPfin, Set.ncard_eq_toFinset_card _ (hPfin.image proj)]
      have hEq : (hPfin.image proj).toFinset = hPfin.toFinset.image proj := by ext y; simp
      rw [hEq, Finset.card_image_of_injOn (by simpa using hinj)]
    have h2 : (proj '' Piece f₁).ncard ≤ (OpenEnvelopeIntersections S₁ S₂).ncard :=
      Set.ncard_le_ncard (Set.image_subset_iff.mpr hmaps) hOfin
    have h3 := card_openEnvelopeIntersections_two_nonintersecting hD₁ hD₂ hno
    rw [← Finset.coe_union, Set.ncard_coe_finset] at h3
    have h4 : (S₁ ∪ S₂).card ≤ 2 * S.subs.card := by
      have hu := Finset.card_union_le S₁ S₂
      have c1 : S₁.card ≤ S.subs.card := hFam_card S b₁ f₁ i j
      have c2 : S₂.card ≤ S.subs.card := hFam_card S b₂ f₁ i k
      omega
    omega
  have hU := ncard_biUnion_finset_le S.subs Piece (40 * S.subs.card)
    (fun f hf => (hPiece_le f hf).1) (fun f hf => (hPiece_le f hf).2)
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans ?_⟩
  have := hU.2
  nlinarith [sq S.subs.card]

private lemma hBpTargets_card {B : TriangularRobot} {scene : ObstacleScene}
    [DecidableEq (Subtriangle × ℝ)]
    (S : HorizSetup B scene) (b : Bool) (a c : Fin 3) :
    (S.subs.biUnion fun f => (hBp S b f a c).image (f, ·)).card ≤ 2 * S.subs.card ^ 2 := by
  classical
  calc (S.subs.biUnion fun f => (hBp S b f a c).image (f, ·)).card
      ≤ ∑ f ∈ S.subs, ((hBp S b f a c).image (f, ·)).card := Finset.card_biUnion_le
    _ ≤ ∑ f ∈ S.subs, (hBp S b f a c).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _f ∈ S.subs, (2 * S.subs.card) := Finset.sum_le_sum fun f _ => hBp_card S b f a c
    _ = 2 * S.subs.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; ring

private def hAtBp {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (a c : Fin 3) (b : Bool) : Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ f₁ ∈ S.subs, ∃ f₂ ∈ S.subs, f₂.parent ≠ f₁.parent ∧
      f₁.MemOpenActive (horizVert B a + v) ∧ f₂.MemOpenActive (horizVert B c + v) ∧
      (if b then CoversRight f₁ f₂ (horizVert B c - horizVert B a) (v 2)
       else CoversLeft f₁ f₂ (horizVert B c - horizVert B a) (v 2)) ∧
      v 2 ∈ hBp S b f₁ a c ∧
      ∃ s ∈ hFam S b f₁ a c, mkPoint2 (v 2) ((horizVert B a + v) 0) ∈ s.openSet}

private lemma hAtBp_le {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (a c : Fin 3) (hac : a ≠ c) (b : Bool) :
    (hAtBp S a c b).Finite ∧ (hAtBp S a c b).ncard ≤ 2 * S.subs.card ^ 2 := by
  classical
  let T := S.subs.biUnion fun f => (hBp S b f a c).image (f, ·)
  let fiber (pr : Subtriangle × ℝ) : Set Point3 :=
    {v | IsFreePlacement B.body scene v ∧ v 2 = pr.2 ∧
      ∃ f₂ ∈ S.subs, f₂.parent ≠ pr.1.parent ∧
        pr.1.MemOpenActive (horizVert B a + v) ∧ f₂.MemOpenActive (horizVert B c + v) ∧
        (if b then CoversRight pr.1 f₂ (horizVert B c - horizVert B a) (v 2)
         else CoversLeft pr.1 f₂ (horizVert B c - horizVert B a) (v 2)) ∧
        ∃ s ∈ hFam S b pr.1 a c, mkPoint2 (v 2) ((horizVert B a + v) 0) ∈ s.openSet}
  have hsub : hAtBp S a c b ⊆ ⋃ pr ∈ (T : Set (Subtriangle × ℝ)), fiber pr := by
    rintro v ⟨hfree, f₁, hf₁, f₂, hf₂, hpar, hm1, hm2, hcov, hbp, hs⟩
    exact Set.mem_iUnion₂.mpr ⟨(f₁, v 2),
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨f₁, hf₁, Finset.mem_image.mpr ⟨v 2, hbp, rfl⟩⟩),
      hfree, rfl, f₂, hf₂, hpar, hm1, hm2, hcov, hs⟩
  have hsubsing : ∀ pr ∈ T, (fiber pr).Subsingleton := by
    intro pr hpr v₁ hv₁ v₂ hv₂
    rcases Finset.mem_biUnion.mp hpr with ⟨f₁, hf₁, hpr'⟩
    rcases Finset.mem_image.mp hpr' with ⟨z₀, _, hpreq⟩
    have hf1_eq : pr.1 = f₁ := by simpa using congrArg Prod.fst hpreq.symm
    subst hf1_eq
    rcases hv₁ with ⟨hfree₁, hz₁, _, _, _, hm1a, _, _, s₁, hs₁, hps₁⟩
    rcases hv₂ with ⟨hfree₂, hz₂, _, _, _, hm1b, _, _, s₂, hs₂, hps₂⟩
    simp only [NonverticalSegment.mem_openSet_iff, mkPoint2_zero,
      mkPoint2_one] at hps₁ hps₂
    have hzeq : v₁ 2 = v₂ 2 := hz₁.trans hz₂.symm
    have h1 := hMem_openEnv S (isRight := b) hf₁ hac hfree₁ hm1a hs₂ (hzeq ▸ hps₂.1)
    have h2 := hMem_openEnv S (isRight := b) hf₁ hac hfree₂ hm1b hs₁ (hzeq.symm ▸ hps₁.1)
    have hX1 : (horizVert B a + v₁) 0 = s₁.eval (v₁ 2) := hps₁.2
    have hX2 : (horizVert B a + v₂) 0 = s₂.eval (v₂ 2) := hps₂.2
    have hx_eq : (horizVert B a + v₁) 0 = (horizVert B a + v₂) 0 := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rw [← hzeq] at h2 hX2 <;> linarith
    have hp1z : (horizVert B a + v₁) 2 = v₁ 2 := by simp [S.hpz a]
    have hp2z : (horizVert B a + v₂) 2 = v₂ 2 := by simp [S.hpz a]
    have hy_eq : (horizVert B a + v₁) 1 = (horizVert B a + v₂) 1 := by
      have hy1 : (horizVert B a + v₁) 1 = pr.1.yOf ((horizVert B a + v₁) 0) (v₁ 2) := by
        simpa [hp1z] using hm1a.2.2
      have hy2 : (horizVert B a + v₂) 1 = pr.1.yOf ((horizVert B a + v₂) 0) (v₂ 2) := by
        simpa [hp2z] using hm1b.2.2
      rw [hy1, hy2, hx_eq, hzeq]
    apply point3_ext
    · simp only [PiLp.add_apply] at hx_eq; linarith
    · simp only [PiLp.add_apply] at hy_eq; linarith
    · exact hzeq
  have hU := ncard_biUnion_finset_le T fiber 1
    (fun pr hpr => (hsubsing pr hpr).finite)
    (fun pr hpr => ncard_le_one_sub (hsubsing pr hpr))
  refine ⟨hU.1.subset hsub, (Set.ncard_le_ncard hsub hU.1).trans ?_⟩
  have hTc : T.card ≤ 2 * S.subs.card ^ 2 := hBpTargets_card S b a c
  have := hU.2
  omega

private def hOwnEnd {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (a c : Fin 3) (b : Bool) : Set Point3 :=
  {v | ∃ f₁ ∈ S.subs, ∃ f₂ ∈ S.subs, f₂.parent ≠ f₁.parent ∧
    f₁.MemOpenActive (horizVert B a + v) ∧ f₂.MemOpenActive (horizVert B c + v) ∧
    ∃ s : NonverticalSegment, coveringSeg b f₁ f₂ (horizVert B c - horizVert B a) = some s ∧
      (v 2 = s.xLeft ∨ v 2 = s.xRight)}

private lemma hOwnEnd_le {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (a c : Fin 3) (b : Bool) :
    (hOwnEnd S a c b).Finite ∧ (hOwnEnd S a c b).ncard ≤ 2 * S.subs.card ^ 2 := by
  let idx := (S.subs ×ˢ S.subs) ×ˢ ({true, false} : Finset Bool)
  let fiber (x : (Subtriangle × Subtriangle) × Bool) : Set Point3 :=
    {v | x.1.2.parent ≠ x.1.1.parent ∧
      x.1.1.MemOpenActive (horizVert B a + v) ∧ x.1.2.MemOpenActive (horizVert B c + v) ∧
      ∃ s : NonverticalSegment,
        coveringSeg b x.1.1 x.1.2 (horizVert B c - horizVert B a) = some s ∧
        v 2 = if x.2 then s.xLeft else s.xRight}
  have hsub : hOwnEnd S a c b ⊆ ⋃ x ∈ (idx : Set _), fiber x := by
    rintro v ⟨f₁, hf₁, f₂, hf₂, hpar, hm1, hm2, s, hs, hL | hR⟩
    · exact Set.mem_iUnion₂.mpr ⟨((f₁, f₂), true),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hf₁, hf₂⟩,
          by simp⟩), hpar, hm1, hm2, s, hs, hL⟩
    · exact Set.mem_iUnion₂.mpr ⟨((f₁, f₂), false),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hf₁, hf₂⟩,
          by simp⟩), hpar, hm1, hm2, s, hs, hR⟩
  have hsubsing : ∀ x ∈ idx, (fiber x).Subsingleton := by
    intro x hx v₁ hv₁ v₂ hv₂
    have hx' := Finset.mem_product.mp (Finset.mem_product.mp hx).1
    rcases hv₁ with ⟨hpar, hm1a, hm2a, s₁, hs₁, hz₁⟩
    rcases hv₂ with ⟨_, hm1b, hm2b, s₂, hs₂, hz₂⟩
    have hseq : s₁ = s₂ := Option.some.inj (hs₁.symm.trans hs₂)
    subst hseq
    exact hV_unique_of_z S hx'.1 hx'.2 hpar hm1a hm2a hm1b hm2b (hz₁.trans hz₂.symm)
  have hU := ncard_biUnion_finset_le idx fiber 1
    (fun x hx => (hsubsing x hx).finite)
    (fun x hx => ncard_le_one_sub (hsubsing x hx))
  refine ⟨hU.1.subset hsub, (Set.ncard_le_ncard hsub hU.1).trans ?_⟩
  have hc : idx.card ≤ 2 * S.subs.card ^ 2 := by
    have : ({true, false} : Finset Bool).card = 2 := by decide
    simp only [idx, Finset.card_product, this]
    ring_nf; exact le_rfl
  have := hU.2
  omega

private def hCirc {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (i j k : Fin 3) (b₁ b₂ b₃ : Bool) : Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ f₁ ∈ S.subs, ∃ f₂ ∈ S.subs, ∃ f₃ ∈ S.subs,
      f₁.parent ≠ f₂.parent ∧ f₁.parent ≠ f₃.parent ∧ f₂.parent ≠ f₃.parent ∧
      f₁.MemOpenActive (horizVert B i + v) ∧ f₂.MemOpenActive (horizVert B j + v) ∧
      f₃.MemOpenActive (horizVert B k + v) ∧
      (if b₁ then CoversRight f₁ f₂ (horizVert B j - horizVert B i) (v 2)
       else CoversLeft f₁ f₂ (horizVert B j - horizVert B i) (v 2)) ∧
      (if b₂ then CoversRight f₂ f₃ (horizVert B k - horizVert B j) (v 2)
       else CoversLeft f₂ f₃ (horizVert B k - horizVert B j) (v 2)) ∧
      (if b₃ then CoversRight f₃ f₁ (horizVert B i - horizVert B k) (v 2)
       else CoversLeft f₃ f₁ (horizVert B i - horizVert B k) (v 2)) ∧
      ¬ (coveringDom b₁ f₁ f₂ (horizVert B j - horizVert B i)).Subsingleton ∧
      ¬ (coveringDom b₂ f₂ f₃ (horizVert B k - horizVert B j)).Subsingleton ∧
      ¬ (coveringDom b₃ f₃ f₁ (horizVert B i - horizVert B k)).Subsingleton}

private def hCircIntTriple {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (i j k : Fin 3) (b₁ b₂ b₃ : Bool)
    (f₁ f₂ f₃ : Subtriangle) (v : Point3) : Prop :=
  IsFreePlacement B.body scene v ∧
  f₁ ∈ S.subs ∧ f₂ ∈ S.subs ∧ f₃ ∈ S.subs ∧
  f₁.parent ≠ f₂.parent ∧ f₁.parent ≠ f₃.parent ∧ f₂.parent ≠ f₃.parent ∧
  f₁.MemOpenActive (horizVert B i + v) ∧ f₂.MemOpenActive (horizVert B j + v) ∧
  f₃.MemOpenActive (horizVert B k + v) ∧
  (if b₁ then CoversRight f₁ f₂ (horizVert B j - horizVert B i) (v 2)
   else CoversLeft f₁ f₂ (horizVert B j - horizVert B i) (v 2)) ∧
  (if b₂ then CoversRight f₂ f₃ (horizVert B k - horizVert B j) (v 2)
   else CoversLeft f₂ f₃ (horizVert B k - horizVert B j) (v 2)) ∧
  (if b₃ then CoversRight f₃ f₁ (horizVert B i - horizVert B k) (v 2)
   else CoversLeft f₃ f₁ (horizVert B i - horizVert B k) (v 2)) ∧
  v 2 ∉ hBp S b₁ f₁ i j ∧ v 2 ∉ hBp S b₂ f₂ j k ∧ v 2 ∉ hBp S b₃ f₃ k i ∧
  (∃ s₁ ∈ hFam S b₁ f₁ i j, coveringSeg b₁ f₁ f₂ (horizVert B j - horizVert B i) = some s₁ ∧
    mkPoint2 (v 2) ((horizVert B i + v) 0) ∈ s₁.openSet) ∧
  (∃ s₂ ∈ hFam S b₂ f₂ j k, coveringSeg b₂ f₂ f₃ (horizVert B k - horizVert B j) = some s₂ ∧
    mkPoint2 (v 2) ((horizVert B j + v) 0) ∈ s₂.openSet) ∧
  (∃ s₃ ∈ hFam S b₃ f₃ k i, coveringSeg b₃ f₃ f₁ (horizVert B i - horizVert B k) = some s₃ ∧
    mkPoint2 (v 2) ((horizVert B k + v) 0) ∈ s₃.openSet)

private lemma hCirc_step_rec {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) {a c : Fin 3} (hac : a ≠ c) (b : Bool)
    {f g g' : Subtriangle} {s s' : NonverticalSegment} {v v' : Point3} {z'' : ℝ}
    (hf : f ∈ S.subs) (hg : g ∈ S.subs) (hg' : g' ∈ S.subs)
    (hpg : g.parent ≠ f.parent) (hpg' : g'.parent ≠ f.parent)
    (hfr : IsFreePlacement B.body scene v) (hfr' : IsFreePlacement B.body scene v')
    (hma : f.MemOpenActive (horizVert B a + v)) (hmc : g.MemOpenActive (horizVert B c + v))
    (hma' : f.MemOpenActive (horizVert B a + v')) (hmc' : g'.MemOpenActive (horizVert B c + v'))
    (hcv : if b then CoversRight f g (horizVert B c - horizVert B a) (v 2)
      else CoversLeft f g (horizVert B c - horizVert B a) (v 2))
    (hcv' : if b then CoversRight f g' (horizVert B c - horizVert B a) (v' 2)
      else CoversLeft f g' (horizVert B c - horizVert B a) (v' 2))
    (hnb : v 2 ∉ hBp S b f a c) (hnb' : v' 2 ∉ hBp S b f a c)
    (hs : s ∈ hFam S b f a c) (hs' : s' ∈ hFam S b f a c)
    (hcs : coveringSeg b f g (horizVert B c - horizVert B a) = some s)
    (hcs' : coveringSeg b f g' (horizVert B c - horizVert B a) = some s')
    (hop : mkPoint2 (v 2) ((horizVert B a + v) 0) ∈ s.openSet)
    (hop' : mkPoint2 (v' 2) ((horizVert B a + v') 0) ∈ s'.openSet)
    (hz1 : z'' < v 2) (hz2 : z'' < v' 2)
    (hle1 : ∀ x ∈ hBp S b f a c, x < v 2 → x ≤ z'')
    (hle2 : ∀ x ∈ hBp S b f a c, x < v' 2 → x ≤ z'') : g = g' := by
  classical
  have hpx : ∀ seg ∈ hFam S b f a c,
      (mkPoint2 (v 2) ((horizVert B a + v) 0)) 0 ≠ seg.xLeft ∧
      (mkPoint2 (v 2) ((horizVert B a + v) 0)) 0 ≠ seg.xRight := fun seg hseg =>
    ⟨fun h => hnb (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨seg, hseg, (by simpa using h.symm)⟩)),
     fun h => hnb (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨seg, hseg, (by simpa using h.symm)⟩))⟩
  have hqx : ∀ seg ∈ hFam S b f a c,
      (mkPoint2 (v' 2) ((horizVert B a + v') 0)) 0 ≠ seg.xLeft ∧
      (mkPoint2 (v' 2) ((horizVert B a + v') 0)) 0 ≠ seg.xRight := fun seg hseg =>
    ⟨fun h => hnb' (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨seg, hseg, (by simpa using h.symm)⟩)),
     fun h => hnb' (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨seg, hseg, (by simpa using h.symm)⟩))⟩
  have hsame : ∀ seg ∈ hFam S b f a c,
      (seg.xLeft < (mkPoint2 (v 2) ((horizVert B a + v) 0)) 0 ↔
        seg.xLeft < (mkPoint2 (v' 2) ((horizVert B a + v') 0)) 0) ∧
      (seg.xRight < (mkPoint2 (v 2) ((horizVert B a + v) 0)) 0 ↔
        seg.xRight < (mkPoint2 (v' 2) ((horizVert B a + v') 0)) 0) := fun seg hseg => by
    have hL : seg.xLeft ∈ hBp S b f a c :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hseg)
    have hR : seg.xRight ∈ hBp S b f a c :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hseg)
    simp only [mkPoint2_zero]
    exact ⟨⟨fun h => lt_of_le_of_lt (hle1 _ hL h) hz2,
            fun h => lt_of_le_of_lt (hle2 _ hL h) hz1⟩,
           ⟨fun h => lt_of_le_of_lt (hle1 _ hR h) hz2,
            fun h => lt_of_le_of_lt (hle2 _ hR h) hz1⟩⟩
  have hEnv1 : if b then
        OnOpenLowerEnvelope (hFam S b f a c) (mkPoint2 (v 2) ((horizVert B a + v) 0))
      else OnOpenUpperEnvelope (hFam S b f a c) (mkPoint2 (v 2) ((horizVert B a + v) 0)) := by
    cases b
    · refine ⟨⟨s, hs, s.openSet_subset_toSet hop⟩, fun seg hseg hx => ?_⟩
      simpa using hMem_openEnv S (isRight := false) hf hac hfr hma hseg (by simpa using hx)
    · refine ⟨⟨s, hs, s.openSet_subset_toSet hop⟩, fun seg hseg hx => ?_⟩
      simpa using hMem_openEnv S (isRight := true) hf hac hfr hma hseg (by simpa using hx)
  have hEnv2 : if b then
        OnOpenLowerEnvelope (hFam S b f a c) (mkPoint2 (v' 2) ((horizVert B a + v') 0))
      else OnOpenUpperEnvelope (hFam S b f a c) (mkPoint2 (v' 2) ((horizVert B a + v') 0)) := by
    cases b
    · refine ⟨⟨s', hs', s'.openSet_subset_toSet hop'⟩, fun seg hseg hx => ?_⟩
      simpa using hMem_openEnv S (isRight := false) hf hac hfr' hma' hseg (by simpa using hx)
    · refine ⟨⟨s', hs', s'.openSet_subset_toSet hop'⟩, fun seg hseg hx => ?_⟩
      simpa using hMem_openEnv S (isRight := true) hf hac hfr' hma' hseg (by simpa using hx)
  have hseq : s = s' :=
    unique_env_segment_of_same_left_breakpoints (hFam_disj S b f hf a c) b hs hs' hop hop'
      hEnv1 hEnv2 hpx hqx hsame
  subst hseq
  exact hFam_f_unique S hf hg hg'
    (hValidPair_of_realize S hf hg hpg hma hmc hcv (not_subsingleton_of_coveringSeg_eq_some hcs))
    (hValidPair_of_realize S hf hg' hpg' hma' hmc' hcv'
      (not_subsingleton_of_coveringSeg_eq_some hcs'))
    hcs hcs'

private lemma hCircInt_le {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b₁ b₂ b₃ : Bool) :
    {v | ∃ f₁ f₂ f₃, hCircIntTriple S i j k b₁ b₂ b₃ f₁ f₂ f₃ v}.Finite ∧
    {v | ∃ f₁ f₂ f₃, hCircIntTriple S i j k b₁ b₂ b₃ f₁ f₂ f₃ v}.ncard ≤ 6 * S.subs.card ^ 2 := by
  classical
  let CircInt : Set Point3 := {v | ∃ f₁ f₂ f₃, hCircIntTriple S i j k b₁ b₂ b₃ f₁ f₂ f₃ v}
  let T1 : Finset (Subtriangle × ℝ) := S.subs.biUnion fun f => (hBp S b₁ f i j).image (f, ·)
  let T2 : Finset (Subtriangle × ℝ) := S.subs.biUnion fun f => (hBp S b₂ f j k).image (f, ·)
  let T3 : Finset (Subtriangle × ℝ) := S.subs.biUnion fun f => (hBp S b₃ f k i).image (f, ·)
  let AllT : Finset (Fin 3 × Subtriangle × ℝ) :=
    T1.image (fun x => (0, x)) ∪ T2.image (fun x => (1, x)) ∪ T3.image (fun x => (2, x))
  have hAllT_card : AllT.card ≤ 6 * S.subs.card ^ 2 := by
    have h1 : T1.card ≤ 2 * S.subs.card ^ 2 := hBpTargets_card S b₁ i j
    have h2 : T2.card ≤ 2 * S.subs.card ^ 2 := hBpTargets_card S b₂ j k
    have h3 : T3.card ≤ 2 * S.subs.card ^ 2 := hBpTargets_card S b₃ k i
    calc AllT.card
        ≤ (T1.image (fun x => (0, x)) ∪ T2.image (fun x => (1, x))).card +
            (T3.image (fun x => (2, x))).card := Finset.card_union_le _ _
      _ ≤ (T1.image (fun x => (0, x))).card + (T2.image (fun x => (1, x))).card +
            (T3.image (fun x => (2, x))).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ T1.card + T2.card + T3.card :=
          Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
            Finset.card_image_le
      _ ≤ 6 * S.subs.card ^ 2 := by omega
  let chargedBy (trg : Fin 3 × Subtriangle × ℝ) : Set Point3 :=
    {v | ∃ f₁ f₂ f₃, hCircIntTriple S i j k b₁ b₂ b₃ f₁ f₂ f₃ v ∧
      trg.2.2 < v 2 ∧
      (∀ x ∈ hBp S b₁ f₁ i j, x < v 2 → x ≤ trg.2.2) ∧
      (∀ x ∈ hBp S b₂ f₂ j k, x < v 2 → x ≤ trg.2.2) ∧
      (∀ x ∈ hBp S b₃ f₃ k i, x < v 2 → x ≤ trg.2.2) ∧
      ((trg.1 = 0 ∧ trg.2.1 = f₁) ∨ (trg.1 = 1 ∧ trg.2.1 = f₂) ∨ (trg.1 = 2 ∧ trg.2.1 = f₃))}
  have hcov_int : CircInt ⊆ ⋃ trg ∈ (AllT : Set _), chargedBy trg := by
    rintro v ⟨f₁, f₂, f₃, hT⟩
    rcases hT with ⟨hfree, hf₁, hf₂, hf₃, h12, h13, h23, hm1, hm2, hm3,
      hcov1, hcov2, hcov3, hnb1, hnb2, hnb3, ⟨s₁, hs₁, hcs₁, hop1⟩,
      ⟨s₂, hs₂, hcs₂, hop2⟩, ⟨s₃, hs₃, hcs₃, hop3⟩⟩
    have hT' : hCircIntTriple S i j k b₁ b₂ b₃ f₁ f₂ f₃ v :=
      ⟨hfree, hf₁, hf₂, hf₃, h12, h13, h23, hm1, hm2, hm3,
       hcov1, hcov2, hcov3, hnb1, hnb2, hnb3, ⟨s₁, hs₁, hcs₁, hop1⟩,
       ⟨s₂, hs₂, hcs₂, hop2⟩, ⟨s₃, hs₃, hcs₃, hop3⟩⟩
    have hne1 : ((hBp S b₁ f₁ i j).filter (· < v 2)).Nonempty :=
      ⟨s₁.xLeft, Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs₁), by simpa using hop1.1.1⟩⟩
    have hne2 : ((hBp S b₂ f₂ j k).filter (· < v 2)).Nonempty :=
      ⟨s₂.xLeft, Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs₂), by simpa using hop2.1.1⟩⟩
    have hne3 : ((hBp S b₃ f₃ k i).filter (· < v 2)).Nonempty :=
      ⟨s₃.xLeft, Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs₃), by simpa using hop3.1.1⟩⟩
    let z₁ := ((hBp S b₁ f₁ i j).filter (· < v 2)).max' hne1
    let z₂ := ((hBp S b₂ f₂ j k).filter (· < v 2)).max' hne2
    let z₃ := ((hBp S b₃ f₃ k i).filter (· < v 2)).max' hne3
    have hz1m := Finset.mem_filter.mp (Finset.max'_mem _ hne1)
    have hz2m := Finset.mem_filter.mp (Finset.max'_mem _ hne2)
    have hz3m := Finset.mem_filter.mp (Finset.max'_mem _ hne3)
    have hle1 : ∀ x ∈ hBp S b₁ f₁ i j, x < v 2 → x ≤ z₁ := fun x hx hlt =>
      Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hlt⟩)
    have hle2 : ∀ x ∈ hBp S b₂ f₂ j k, x < v 2 → x ≤ z₂ := fun x hx hlt =>
      Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hlt⟩)
    have hle3 : ∀ x ∈ hBp S b₃ f₃ k i, x < v 2 → x ≤ z₃ := fun x hx hlt =>
      Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hlt⟩)
    by_cases h1ge : z₂ ≤ z₁ ∧ z₃ ≤ z₁
    · exact Set.mem_iUnion₂.mpr ⟨(0, f₁, z₁),
        Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(f₁, z₁), Finset.mem_biUnion.mpr
            ⟨f₁, hf₁, Finset.mem_image.mpr ⟨z₁, hz1m.1, rfl⟩⟩, rfl⟩))),
        f₁, f₂, f₃, hT', hz1m.2, hle1,
        fun x hx hlt => (hle2 x hx hlt).trans h1ge.1,
        fun x hx hlt => (hle3 x hx hlt).trans h1ge.2, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases h2ge : z₁ ≤ z₂ ∧ z₃ ≤ z₂
      · exact Set.mem_iUnion₂.mpr ⟨(1, f₂, z₂),
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(f₂, z₂), Finset.mem_biUnion.mpr
              ⟨f₂, hf₂, Finset.mem_image.mpr ⟨z₂, hz2m.1, rfl⟩⟩, rfl⟩))),
          f₁, f₂, f₃, hT', hz2m.2,
          fun x hx hlt => (hle1 x hx hlt).trans h2ge.1, hle2,
          fun x hx hlt => (hle3 x hx hlt).trans h2ge.2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · have h3ge : z₁ ≤ z₃ ∧ z₂ ≤ z₃ := by
          rcases le_total z₁ z₂ with h12' | h21'
          · have : z₂ < z₃ := by by_contra h; push Not at h; exact h2ge ⟨h12', h⟩
            exact ⟨by linarith, by linarith⟩
          · have : z₁ < z₃ := by by_contra h; push Not at h; exact h1ge ⟨h21', h⟩
            exact ⟨by linarith, by linarith⟩
        exact Set.mem_iUnion₂.mpr ⟨(2, f₃, z₃),
          Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(f₃, z₃), Finset.mem_biUnion.mpr
              ⟨f₃, hf₃, Finset.mem_image.mpr ⟨z₃, hz3m.1, rfl⟩⟩, rfl⟩)),
          f₁, f₂, f₃, hT', hz3m.2,
          fun x hx hlt => (hle1 x hx hlt).trans h3ge.1,
          fun x hx hlt => (hle2 x hx hlt).trans h3ge.2, hle3, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hcharged_sub : ∀ trg ∈ AllT, (chargedBy trg).Subsingleton := by
    intro trg _ v₁ hv₁ v₂ hv₂
    rcases hv₁ with ⟨f₁, f₂, f₃, ⟨hfr1, hf₁, hf₂, hf₃, h12, h13, h23, hm1, hm2, hm3,
      hcov1, hcov2, hcov3, hnb1, hnb2, hnb3, ⟨s₁, hs₁, hcs₁, hop1⟩,
      ⟨s₂, hs₂, hcs₂, hop2⟩, ⟨s₃, hs₃, hcs₃, hop3⟩⟩, hz1, hb1, hb2, hb3, hslot1⟩
    rcases hv₂ with ⟨g₁, g₂, g₃, ⟨hfr2, hg₁, hg₂, hg₃, g12, g13, g23, gm1, gm2, gm3,
      gcov1, gcov2, gcov3, gnb1, gnb2, gnb3, ⟨t₁, ht₁, hct₁, gop1⟩,
      ⟨t₂, ht₂, hct₂, gop2⟩, ⟨t₃, ht₃, hct₃, gop3⟩⟩, hz2, gb1, gb2, gb3, hslot2⟩
    have htri_eq : f₁ = g₁ ∧ f₂ = g₂ ∧ f₃ = g₃ := by
      rcases hslot1 with ⟨hs0, hfeq⟩ | ⟨hs1, hfeq⟩ | ⟨hs2, hfeq⟩ <;>
      rcases hslot2 with ⟨gs0, hgeq⟩ | ⟨gs1, hgeq⟩ | ⟨gs2, hgeq⟩
      all_goals try (exfalso; omega)
      · have h1 : f₁ = g₁ := hfeq.symm.trans hgeq; subst h1
        have h2 : f₂ = g₂ := hCirc_step_rec S hij b₁ hf₁ hf₂ hg₂ h12.symm g12.symm hfr1 hfr2
          hm1 hm2 gm1 gm2 hcov1 gcov1 hnb1 gnb1 hs₁ ht₁ hcs₁ hct₁ hop1 gop1 hz1 hz2 hb1 gb1
        subst h2
        have h3 : f₃ = g₃ := hCirc_step_rec S hjk b₂ hf₂ hf₃ hg₃ h23.symm g23.symm hfr1 hfr2
          hm2 hm3 gm2 gm3 hcov2 gcov2 hnb2 gnb2 hs₂ ht₂ hcs₂ hct₂ hop2 gop2 hz1 hz2 hb2 gb2
        exact ⟨rfl, rfl, h3⟩
      · have h2 : f₂ = g₂ := hfeq.symm.trans hgeq; subst h2
        have h3 : f₃ = g₃ := hCirc_step_rec S hjk b₂ hf₂ hf₃ hg₃ h23.symm g23.symm hfr1 hfr2
          hm2 hm3 gm2 gm3 hcov2 gcov2 hnb2 gnb2 hs₂ ht₂ hcs₂ hct₂ hop2 gop2 hz1 hz2 hb2 gb2
        subst h3
        have h1 : f₁ = g₁ := hCirc_step_rec S hik.symm b₃ hf₃ hf₁ hg₁ h13 g13 hfr1 hfr2
          hm3 hm1 gm3 gm1 hcov3 gcov3 hnb3 gnb3 hs₃ ht₃ hcs₃ hct₃ hop3 gop3 hz1 hz2 hb3 gb3
        exact ⟨h1, rfl, rfl⟩
      · have h3 : f₃ = g₃ := hfeq.symm.trans hgeq; subst h3
        have h1 : f₁ = g₁ := hCirc_step_rec S hik.symm b₃ hf₃ hf₁ hg₁ h13 g13 hfr1 hfr2
          hm3 hm1 gm3 gm1 hcov3 gcov3 hnb3 gnb3 hs₃ ht₃ hcs₃ hct₃ hop3 gop3 hz1 hz2 hb3 gb3
        subst h1
        have h2 : f₂ = g₂ := hCirc_step_rec S hij b₁ hf₁ hf₂ hg₂ h12.symm g12.symm hfr1 hfr2
          hm1 hm2 gm1 gm2 hcov1 gcov1 hnb1 gnb1 hs₁ ht₁ hcs₁ hct₁ hop1 gop1 hz1 hz2 hb1 gb1
        exact ⟨rfl, h2, rfl⟩
    rcases htri_eq with ⟨rfl, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try exact absurd rfl hij
    all_goals try exact absurd rfl hik
    all_goals try exact absurd rfl hjk
    · exact hV_unique_triple S hf₁ hf₂ hf₃ h12 h13 h23 ⟨hm1, hm2, hm3⟩ ⟨gm1, gm2, gm3⟩
    · exact hV_unique_triple S hf₁ hf₃ hf₂ h13 h12 h23.symm ⟨hm1, hm3, hm2⟩ ⟨gm1, gm3, gm2⟩
    · exact hV_unique_triple S hf₂ hf₁ hf₃ h12.symm h23 h13 ⟨hm2, hm1, hm3⟩ ⟨gm2, gm1, gm3⟩
    · exact hV_unique_triple S hf₃ hf₁ hf₂ h13.symm h23.symm h12 ⟨hm3, hm1, hm2⟩ ⟨gm3, gm1, gm2⟩
    · exact hV_unique_triple S hf₂ hf₃ hf₁ h23 h12.symm h13.symm ⟨hm2, hm3, hm1⟩ ⟨gm2, gm3, gm1⟩
    · exact hV_unique_triple S hf₃ hf₂ hf₁ h23.symm h13.symm h12.symm
        ⟨hm3, hm2, hm1⟩ ⟨gm3, gm2, gm1⟩
  have hU := ncard_biUnion_finset_le AllT chargedBy 1
    (fun trg htrg => (hcharged_sub trg htrg).finite)
    (fun trg htrg => ncard_le_one_sub (hcharged_sub trg htrg))
  refine ⟨hU.1.subset hcov_int, (Set.ncard_le_ncard hcov_int hU.1).trans ?_⟩
  have := hU.2
  omega

private lemma hCirc_le {B : TriangularRobot} {scene : ObstacleScene}
    (S : HorizSetup B scene) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b₁ b₂ b₃ : Bool) :
    (hCirc S i j k b₁ b₂ b₃).Finite ∧
    (hCirc S i j k b₁ b₂ b₃).ncard ≤ 20 * S.subs.card ^ 2 := by
  let CircInt : Set Point3 := {v | ∃ f₁ f₂ f₃, hCircIntTriple S i j k b₁ b₂ b₃ f₁ f₂ f₃ v}
  have hCirc_cov : hCirc S i j k b₁ b₂ b₃ ⊆
      (hOwnEnd S i j b₁ ∪ hOwnEnd S j k b₂ ∪ hOwnEnd S k i b₃) ∪
      (hAtBp S i j b₁ ∪ hAtBp S j k b₂ ∪ hAtBp S k i b₃) ∪ CircInt := by
    rintro v ⟨hfree, f₁, hf₁, f₂, hf₂, f₃, hf₃, h12, h13, h23, hm1, hm2, hm3,
      hcov1, hcov2, hcov3, hns1, hns2, hns3⟩
    obtain ⟨s₁, hs₁, hcs₁, hpt1⟩ := hMkSeg_of_realize S hf₁ hf₂ h12.symm hm1 hm2 hcov1 hns1
    obtain ⟨s₂, hs₂, hcs₂, hpt2⟩ := hMkSeg_of_realize S hf₂ hf₃ h23.symm hm2 hm3 hcov2 hns2
    obtain ⟨s₃, hs₃, hcs₃, hpt3⟩ := hMkSeg_of_realize S hf₃ hf₁ h13 hm3 hm1 hcov3 hns3
    by_cases he1 : v 2 = s₁.xLeft ∨ v 2 = s₁.xRight
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨f₁, hf₁, f₂, hf₂, h12.symm, hm1, hm2, s₁, hcs₁, he1⟩)))
    by_cases he2 : v 2 = s₂.xLeft ∨ v 2 = s₂.xRight
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f₂, hf₂, f₃, hf₃, h23.symm, hm2, hm3, s₂, hcs₂, he2⟩)))
    by_cases he3 : v 2 = s₃.xLeft ∨ v 2 = s₃.xRight
    · exact Or.inl (Or.inl (Or.inr ⟨f₃, hf₃, f₁, hf₁, h13, hm3, hm1, s₃, hcs₃, he3⟩))
    push Not at he1 he2 he3
    have hop1 : mkPoint2 (v 2) ((horizVert B i + v) 0) ∈ s₁.openSet :=
      ⟨⟨lt_of_le_of_ne hpt1.1.1 (by simpa using Ne.symm he1.1),
        lt_of_le_of_ne hpt1.1.2 (by simpa using he1.2)⟩, hpt1.2⟩
    have hop2 : mkPoint2 (v 2) ((horizVert B j + v) 0) ∈ s₂.openSet :=
      ⟨⟨lt_of_le_of_ne hpt2.1.1 (by simpa using Ne.symm he2.1),
        lt_of_le_of_ne hpt2.1.2 (by simpa using he2.2)⟩, hpt2.2⟩
    have hop3 : mkPoint2 (v 2) ((horizVert B k + v) 0) ∈ s₃.openSet :=
      ⟨⟨lt_of_le_of_ne hpt3.1.1 (by simpa using Ne.symm he3.1),
        lt_of_le_of_ne hpt3.1.2 (by simpa using he3.2)⟩, hpt3.2⟩
    by_cases hb1 : v 2 ∈ hBp S b₁ f₁ i j
    · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨hfree, f₁, hf₁, f₂, hf₂, h12.symm, hm1, hm2, hcov1,
        hb1, s₁, hs₁, hop1⟩)))
    by_cases hb2 : v 2 ∈ hBp S b₂ f₂ j k
    · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨hfree, f₂, hf₂, f₃, hf₃, h23.symm, hm2, hm3, hcov2,
        hb2, s₂, hs₂, hop2⟩)))
    by_cases hb3 : v 2 ∈ hBp S b₃ f₃ k i
    · exact Or.inl (Or.inr (Or.inr ⟨hfree, f₃, hf₃, f₁, hf₁, h13, hm3, hm1, hcov3,
        hb3, s₃, hs₃, hop3⟩))
    exact Or.inr ⟨f₁, f₂, f₃, hfree, hf₁, hf₂, hf₃, h12, h13, h23, hm1, hm2, hm3,
      hcov1, hcov2, hcov3, hb1, hb2, hb3, ⟨s₁, hs₁, hcs₁, hop1⟩, ⟨s₂, hs₂, hcs₂, hop2⟩,
      ⟨s₃, hs₃, hcs₃, hop3⟩⟩
  have hO1 := hOwnEnd_le S i j b₁; have hO2 := hOwnEnd_le S j k b₂
  have hO3 := hOwnEnd_le S k i b₃
  have hA1 := hAtBp_le S i j hij b₁; have hA2 := hAtBp_le S j k hjk b₂
  have hA3 := hAtBp_le S k i hik.symm b₃
  have hCI := hCircInt_le S i j k hij hik hjk b₁ b₂ b₃
  have hCI' : CircInt.ncard ≤ 6 * S.subs.card ^ 2 := hCI.2
  have hfinU : ((hOwnEnd S i j b₁ ∪ hOwnEnd S j k b₂ ∪ hOwnEnd S k i b₃) ∪
      (hAtBp S i j b₁ ∪ hAtBp S j k b₂ ∪ hAtBp S k i b₃) ∪ CircInt).Finite :=
    (((hO1.1.union hO2.1).union hO3.1).union ((hA1.1.union hA2.1).union hA3.1)).union hCI.1
  refine ⟨hfinU.subset hCirc_cov, ?_⟩
  have h1 := Set.ncard_le_ncard hCirc_cov hfinU
  have h2 := Set.ncard_union_le
    ((hOwnEnd S i j b₁ ∪ hOwnEnd S j k b₂ ∪ hOwnEnd S k i b₃) ∪
     (hAtBp S i j b₁ ∪ hAtBp S j k b₂ ∪ hAtBp S k i b₃)) CircInt
  have h3 := Set.ncard_union_le
    (hOwnEnd S i j b₁ ∪ hOwnEnd S j k b₂ ∪ hOwnEnd S k i b₃)
    (hAtBp S i j b₁ ∪ hAtBp S j k b₂ ∪ hAtBp S k i b₃)
  have h4 := Set.ncard_union_le (hOwnEnd S i j b₁ ∪ hOwnEnd S j k b₂) (hOwnEnd S k i b₃)
  have h5 := Set.ncard_union_le (hOwnEnd S i j b₁) (hOwnEnd S j k b₂)
  have h6 := Set.ncard_union_le (hAtBp S i j b₁ ∪ hAtBp S j k b₂) (hAtBp S k i b₃)
  have h7 := Set.ncard_union_le (hAtBp S i j b₁) (hAtBp S j k b₂)
  omega

public section

/-- Core horizontal bound: when `B` is horizontal in `{z = 0}` and every obstacle face has
`T.normal 1 ≠ 0`, `TriangularTripleVertexPlacements B scene` is finite and has cardinality at
most `4000 * scene.faceCount ^ 2`. -/
theorem card_horizontal_triangular_vvv (B : TriangularRobot) (scene : ObstacleScene)
    (hhoriz : B.p₀ 2 = 0 ∧ B.p₁ 2 = 0 ∧ B.p₂ 2 = 0)
    (hgp : TriangularGeneralPosition B scene)
    (hn1 : ∀ T ∈ scene.allFaces, T.normal 1 ≠ 0) :
    (TriangularTripleVertexPlacements B scene).Finite ∧
    (TriangularTripleVertexPlacements B scene).ncard ≤ 4000 * scene.faceCount ^ 2 := by
  let S := mkHorizSetup B scene hhoriz hgp hn1
  let AllSing : Set Point3 := ⋃ i : Fin 3, ⋃ j : Fin 3, ⋃ b : Bool, hSingDom S i j b
  let AllNC : Set Point3 :=
    (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S 0 1 2 b₁ b₂) ∪
    (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S 1 0 2 b₁ b₂) ∪
    (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S 2 0 1 b₁ b₂)
  let AllC : Set Point3 :=
    (⋃ b₁ : Bool, ⋃ b₂ : Bool, ⋃ b₃ : Bool, hCirc S 0 1 2 b₁ b₂ b₃) ∪
    (⋃ b₁ : Bool, ⋃ b₂ : Bool, ⋃ b₃ : Bool, hCirc S 0 2 1 b₁ b₂ b₃)
  have hTotal_cov : TriangularTripleVertexPlacements B scene ⊆ AllSing ∪ AllNC ∪ AllC := by
    rintro v ⟨hfree, T₀, hT₀, T₁, hT₁, T₂, hT₂, h01, h02, h12, hm0, hm1, hm2⟩
    have getSub : ∀ T (hT : T ∈ scene.allFaces) {q : Point3}, q ∈ T.relint →
        ∃ f ∈ S.subs, f.parent = T ∧ f.MemOpenActive q := by
      intro T hT q hq
      rcases splitTriangle_covers_relint T (S.hz_dist T hT) (S.hn1 T hT) hq with h1 | h2
      · exact ⟨_, (S.hsub_from_split T hT).1, splitTriangle_fst_parent _ _ _, h1⟩
      · exact ⟨_, (S.hsub_from_split T hT).2, splitTriangle_snd_parent _ _ _, h2⟩
    obtain ⟨f₀, hf₀, hp0, ha0⟩ := getSub T₀ hT₀ hm0
    obtain ⟨f₁, hf₁, hp1, ha1⟩ := getSub T₁ hT₁ hm1
    obtain ⟨f₂, hf₂, hp2, ha2⟩ := getSub T₂ hT₂ hm2
    have h01' : f₀.parent ≠ f₁.parent := by rw [hp0, hp1]; exact h01
    have h02' : f₀.parent ≠ f₂.parent := by rw [hp0, hp2]; exact h02
    have h12' : f₁.parent ≠ f₂.parent := by rw [hp1, hp2]; exact h12
    have dich : ∀ (a c : Fin 3) (fa fc : Subtriangle), a ≠ c →
        fa ∈ S.subs → fc ∈ S.subs → fa.parent ≠ fc.parent →
        fa.MemOpenActive (horizVert B a + v) → fc.MemOpenActive (horizVert B c + v) →
        (∃ b : Bool, if b then CoversRight fa fc (horizVert B c - horizVert B a) (v 2)
          else CoversLeft fa fc (horizVert B c - horizVert B a) (v 2)) ∨
        (∃ b : Bool, if b then CoversRight fc fa (horizVert B a - horizVert B c) (v 2)
          else CoversLeft fc fa (horizVert B a - horizVert B c) (v 2)) := by
      intro a c fa fc hac hfa hfc hpar hma hmc
      have hpaz : (horizVert B a + v) 2 = v 2 := by simp [S.hpz a]
      have hpcz : (horizVert B c + v) 2 = v 2 := by simp [S.hpz c]
      have hX := hX1_of_realize S hfa hfc hpar.symm hma hmc
      have hX1o : doubleContactX fa fc (horizVert B c - horizVert B a) (v 2) ∈
          Ioo (fa.xL (v 2)) (fa.xR (v 2)) := by
        rw [← hX]; simpa [hpaz] using hma.2.1
      have hX2o : doubleContactX fa fc (horizVert B c - horizVert B a) (v 2) +
          (horizVert B c - horizVert B a) 0 ∈ Ioo (fc.xL (v 2)) (fc.xR (v 2)) := by
        have : (horizVert B c + v) 0 =
            (horizVert B a + v) 0 + (horizVert B c - horizVert B a) 0 := by simp; ring
        rw [← hX, ← this]; simpa [hpcz] using hmc.2.1
      have hd := covers_dichotomy (S.hslope_ne fa hfa fc hfc hpar)
        (scene.allFaces_relint_disjoint (S.hsub_parent fa hfa) (S.hsub_parent fc hfc) hpar)
        (S.hw_slope a c hac fa hfa) (S.hw_slope a c hac fc hfc)
        (by simpa [hpaz] using hma.1) (by simpa [hpcz] using hmc.1) hX1o hX2o
      rw [show -(horizVert B c - horizVert B a) = horizVert B a - horizVert B c by abel] at hd
      rcases hd with (hR | hL) | (hR | hL)
      · exact Or.inl ⟨true, hR⟩
      · exact Or.inl ⟨false, hL⟩
      · exact Or.inr ⟨true, hR⟩
      · exact Or.inr ⟨false, hL⟩
    by_cases hsing : v ∈ AllSing
    · exact Or.inl (Or.inl hsing)
    have hnot_ss : ∀ {a c : Fin 3} {b : Bool} {fa fc : Subtriangle},
        fa ∈ S.subs → fc ∈ S.subs → fc.parent ≠ fa.parent →
        fa.MemOpenActive (horizVert B a + v) → fc.MemOpenActive (horizVert B c + v) →
        (if b then CoversRight fa fc (horizVert B c - horizVert B a) (v 2)
         else CoversLeft fa fc (horizVert B c - horizVert B a) (v 2)) →
        ¬ (coveringDom b fa fc (horizVert B c - horizVert B a)).Subsingleton := by
      intro a c b fa fc hfa hfc hpar hma hmc hcv hss
      apply hsing
      have hd := hDom_of_realize S hfa hfc hpar hma hmc hcv
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr
        ⟨b, hfree, fa, hfa, fc, hfc, hpar, hma, hmc, hd.1, hss⟩⟩⟩
    rcases dich 0 1 f₀ f₁ (by decide) hf₀ hf₁ h01' ha0 ha1 with ⟨b01, h01c⟩ | ⟨b10, h10c⟩ <;>
    rcases dich 1 2 f₁ f₂ (by decide) hf₁ hf₂ h12' ha1 ha2 with ⟨b12, h12c⟩ | ⟨b21, h21c⟩ <;>
    rcases dich 2 0 f₂ f₀ (by decide) hf₂ hf₀ h02'.symm ha2 ha0 with ⟨b20, h20c⟩ | ⟨b02, h02c⟩
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨b01, Set.mem_iUnion.mpr ⟨b12, Set.mem_iUnion.mpr
        ⟨b20, hfree, f₀, hf₀, f₁, hf₁, f₂, hf₂, h01', h02', h12', ha0, ha1, ha2, h01c, h12c, h20c,
         hnot_ss hf₀ hf₁ h01'.symm ha0 ha1 h01c, hnot_ss hf₁ hf₂ h12'.symm ha1 ha2 h12c,
         hnot_ss hf₂ hf₀ h02' ha2 ha0 h20c⟩⟩⟩))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨b01, Set.mem_iUnion.mpr
        ⟨b02, hfree, f₀, hf₀, f₁, hf₁, f₂, hf₂, h01', h02', h12', ha0, ha1, ha2, h01c, h02c,
         hnot_ss hf₀ hf₁ h01'.symm ha0 ha1 h01c, hnot_ss hf₀ hf₂ h02'.symm ha0 ha2 h02c⟩⟩))))
    · exact Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b20, Set.mem_iUnion.mpr
        ⟨b21, hfree, f₂, hf₂, f₀, hf₀, f₁, hf₁, h02'.symm, h12'.symm, h01', ha2, ha0, ha1,
         h20c, h21c, hnot_ss hf₂ hf₀ h02' ha2 ha0 h20c,
         hnot_ss hf₂ hf₁ h12' ha2 ha1 h21c⟩⟩)))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨b01, Set.mem_iUnion.mpr
        ⟨b02, hfree, f₀, hf₀, f₁, hf₁, f₂, hf₂, h01', h02', h12', ha0, ha1, ha2, h01c, h02c,
         hnot_ss hf₀ hf₁ h01'.symm ha0 ha1 h01c, hnot_ss hf₀ hf₂ h02'.symm ha0 ha2 h02c⟩⟩))))
    · exact Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨b10, Set.mem_iUnion.mpr
        ⟨b12, hfree, f₁, hf₁, f₀, hf₀, f₂, hf₂, h01'.symm, h12', h02', ha1, ha0, ha2, h10c, h12c,
         hnot_ss hf₁ hf₀ h01' ha1 ha0 h10c, hnot_ss hf₁ hf₂ h12'.symm ha1 ha2 h12c⟩⟩))))
    · exact Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨b10, Set.mem_iUnion.mpr
        ⟨b12, hfree, f₁, hf₁, f₀, hf₀, f₂, hf₂, h01'.symm, h12', h02', ha1, ha0, ha2, h10c, h12c,
         hnot_ss hf₁ hf₀ h01' ha1 ha0 h10c, hnot_ss hf₁ hf₂ h12'.symm ha1 ha2 h12c⟩⟩))))
    · exact Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b20, Set.mem_iUnion.mpr
        ⟨b21, hfree, f₂, hf₂, f₀, hf₀, f₁, hf₁, h02'.symm, h12'.symm, h01', ha2, ha0, ha1,
         h20c, h21c, hnot_ss hf₂ hf₀ h02' ha2 ha0 h20c,
         hnot_ss hf₂ hf₁ h12' ha2 ha1 h21c⟩⟩)))
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b02, Set.mem_iUnion.mpr ⟨b21, Set.mem_iUnion.mpr
        ⟨b10, hfree, f₀, hf₀, f₂, hf₂, f₁, hf₁, h02', h01', h12'.symm, ha0, ha2, ha1,
         h02c, h21c, h10c, hnot_ss hf₀ hf₂ h02'.symm ha0 ha2 h02c,
         hnot_ss hf₂ hf₁ h12' ha2 ha1 h21c, hnot_ss hf₁ hf₀ h01' ha1 ha0 h10c⟩⟩⟩))
  have hSing_b : AllSing.Finite ∧ AllSing.ncard ≤ 18 * S.subs.card ^ 2 := by
    have hEq : AllSing =
        ⋃ x ∈ ((Finset.univ : Finset (Fin 3 × Fin 3 × Bool)) : Set (Fin 3 × Fin 3 × Bool)),
        hSingDom S x.1 x.2.1 x.2.2 := by ext v; simp [AllSing]
    rw [hEq]
    have hU := ncard_biUnion_finset_le (Finset.univ : Finset (Fin 3 × Fin 3 × Bool))
      (fun x => hSingDom S x.1 x.2.1 x.2.2) (S.subs.card ^ 2)
      (fun x _ => (hSingDom_le S x.1 x.2.1 x.2.2).1)
      (fun x _ => (hSingDom_le S x.1 x.2.1 x.2.2).2)
    refine ⟨hU.1, hU.2.trans ?_⟩
    have hc : (Finset.univ : Finset (Fin 3 × Fin 3 × Bool)).card = 18 := by decide
    rw [hc]
  have hNC_one : ∀ (a c d : Fin 3), a ≠ c → a ≠ d → c ≠ d →
      (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S a c d b₁ b₂).Finite ∧
      (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S a c d b₁ b₂).ncard ≤ 160 * S.subs.card ^ 2 := by
    intro a c d hac had hcd
    have hEq : (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S a c d b₁ b₂) =
        ⋃ x ∈ ((Finset.univ : Finset (Bool × Bool)) : Set (Bool × Bool)),
          hNonCirc S a c d x.1 x.2 := by
      ext v; simp
    rw [hEq]
    have hU := ncard_biUnion_finset_le (Finset.univ : Finset (Bool × Bool))
      (fun x => hNonCirc S a c d x.1 x.2) (40 * S.subs.card ^ 2)
      (fun x _ => (hNonCirc_le S a c d hac had hcd x.1 x.2).1)
      (fun x _ => (hNonCirc_le S a c d hac had hcd x.1 x.2).2)
    refine ⟨hU.1, hU.2.trans ?_⟩
    have hc : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    rw [hc]; omega
  have hC_one : ∀ (a c d : Fin 3), a ≠ c → a ≠ d → c ≠ d →
      (⋃ b₁ : Bool, ⋃ b₂ : Bool, ⋃ b₃ : Bool, hCirc S a c d b₁ b₂ b₃).Finite ∧
      (⋃ b₁ : Bool, ⋃ b₂ : Bool, ⋃ b₃ : Bool, hCirc S a c d b₁ b₂ b₃).ncard ≤
        160 * S.subs.card ^ 2 := by
    intro a c d hac had hcd
    have hEq : (⋃ b₁ : Bool, ⋃ b₂ : Bool, ⋃ b₃ : Bool, hCirc S a c d b₁ b₂ b₃) =
        ⋃ x ∈ ((Finset.univ : Finset (Bool × Bool × Bool)) : Set (Bool × Bool × Bool)),
          hCirc S a c d x.1 x.2.1 x.2.2 := by
      ext v; simp
    rw [hEq]
    have hU := ncard_biUnion_finset_le (Finset.univ : Finset (Bool × Bool × Bool))
      (fun x => hCirc S a c d x.1 x.2.1 x.2.2) (20 * S.subs.card ^ 2)
      (fun x _ => (hCirc_le S a c d hac had hcd x.1 x.2.1 x.2.2).1)
      (fun x _ => (hCirc_le S a c d hac had hcd x.1 x.2.1 x.2.2).2)
    refine ⟨hU.1, hU.2.trans ?_⟩
    have hc : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
    rw [hc]; omega
  have hNC0 := hNC_one 0 1 2 (by decide) (by decide) (by decide)
  have hNC1 := hNC_one 1 0 2 (by decide) (by decide) (by decide)
  have hNC2 := hNC_one 2 0 1 (by decide) (by decide) (by decide)
  have hC0 := hC_one 0 1 2 (by decide) (by decide) (by decide)
  have hC1 := hC_one 0 2 1 (by decide) (by decide) (by decide)
  have hAllNC_fin : AllNC.Finite := (hNC0.1.union hNC1.1).union hNC2.1
  have hAllC_fin : AllC.Finite := hC0.1.union hC1.1
  have hfinTot : (AllSing ∪ AllNC ∪ AllC).Finite := (hSing_b.1.union hAllNC_fin).union hAllC_fin
  refine ⟨hfinTot.subset hTotal_cov, ?_⟩
  have h1 := Set.ncard_le_ncard hTotal_cov hfinTot
  have h2 := Set.ncard_union_le (AllSing ∪ AllNC) AllC
  have h3 := Set.ncard_union_le AllSing AllNC
  have h4 : AllNC.ncard ≤
      ((⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S 0 1 2 b₁ b₂) ∪
       (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S 1 0 2 b₁ b₂)).ncard +
      (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S 2 0 1 b₁ b₂).ncard :=
    Set.ncard_union_le _ _
  have h5 := Set.ncard_union_le
    (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S 0 1 2 b₁ b₂)
    (⋃ b₁ : Bool, ⋃ b₂ : Bool, hNonCirc S 1 0 2 b₁ b₂)
  have h6 : AllC.ncard ≤
      (⋃ b₁ : Bool, ⋃ b₂ : Bool, ⋃ b₃ : Bool, hCirc S 0 1 2 b₁ b₂ b₃).ncard +
      (⋃ b₁ : Bool, ⋃ b₂ : Bool, ⋃ b₃ : Bool, hCirc S 0 2 1 b₁ b₂ b₃).ncard :=
    Set.ncard_union_le _ _
  have hsq : S.subs.card ^ 2 ≤ 4 * scene.faceCount ^ 2 := by
    have := Nat.mul_le_mul S.hsubs_card S.hsubs_card
    nlinarith
  omega

end

end Papers.arxiv_2510_22386
