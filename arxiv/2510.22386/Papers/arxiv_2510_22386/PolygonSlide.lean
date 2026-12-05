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

public import Papers.arxiv_2510_22386.PolygonRobots
public import Papers.arxiv_2510_22386.Complexity

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Sliding Lemmas and Lemma 10 (Parallel-Edge Triple Contacts)

This module establishes universal geometric and sliding-blocking lemmas for translating polyhedral
robots and proves **Lemma 10** (`\label{lem_parallel_edge_contacts}`, `main.tex:298–304`) for
fully-parallel convex polygons and the unit square:

* Universal helpers `exists_nonverticalSegment_of_open_convex_line`,
  `subsingleton_inter_of_openSet_subsingleton`, `finite_openEnvelopeIntersections_of_subsingleton`,
  `exists_strip_cover_Icc`, `not_free_of_vertex_slide_segment`,
  `not_free_of_faceRelint_hits_edge`, and `not_free_of_interior_hits_obstacle`.
* `FullyParallelPolygon.vertex_slice_segment`, `FullyParallelPolygon.robotEdge_parallel_iff`,
  `preserves_strict_along_u3`, and `third_contact_blocks_slide`.
* **Lemma 10**: `card_fullyParallel_parallel_edge_contacts` (`O_P(|E|²)`) and the sharper
  `≤ 2`-per-quadruple unit-square bound `card_unitSquare_parallel_edge_contacts`.
-/

namespace Papers.arxiv_2510_22386

open Set

private lemma ncard_biUnion_sum_le {ι α : Type*} (s : Finset ι) (F : ι → Set α)
    (hfin : ∀ i ∈ s, (F i).Finite) :
    (⋃ i ∈ (s : Set ι), F i).Finite ∧ (⋃ i ∈ (s : Set ι), F i).ncard ≤ ∑ i ∈ s, (F i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : (F a).Finite := hfin a (Finset.mem_insert_self a s)
      have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
      have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), F i) =
          F a ∪ ⋃ i ∈ (s : Set ι), F i := by
        ext x; simp
      rw [hEq, Finset.sum_insert ha]
      exact ⟨hfa.union hih.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hih.2 _)⟩

private lemma ncard_biUnion_const_le {ι α : Type*} (s : Finset ι) (F : ι → Set α) (C : ℕ)
    (hfin : ∀ i ∈ s, (F i).Finite) (hcard : ∀ i ∈ s, (F i).ncard ≤ C) :
    (⋃ i ∈ (s : Set ι), F i).Finite ∧ (⋃ i ∈ (s : Set ι), F i).ncard ≤ s.card * C := by
  have h := ncard_biUnion_sum_le s F hfin
  refine ⟨h.1, h.2.trans ?_⟩
  calc ∑ i ∈ s, (F i).ncard ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hcard
    _ = s.card * C := by rw [Finset.sum_const, smul_eq_mul]

public section

section EmbedXZHelpers

theorem norm_embedXZ (p : Point2) : ‖embedXZ p‖ = ‖p‖ := by
  have hsq : ‖embedXZ p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_point3, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, embedXZ_apply_zero,
      embedXZ_apply_one, embedXZ_apply_two]
    ring
  nlinarith [norm_nonneg (embedXZ p), norm_nonneg p]

theorem embedXZ_add (p q : Point2) : embedXZ (p + q) = embedXZ p + embedXZ q := by
  apply point3_ext <;> simp

theorem embedXZ_sub (p q : Point2) : embedXZ (p - q) = embedXZ p - embedXZ q := by
  apply point3_ext <;> simp

theorem embedXZ_smul (c : ℝ) (p : Point2) : embedXZ (c • p) = c • embedXZ p := by
  apply point3_ext <;> simp

theorem embedXZ_zero : embedXZ 0 = 0 := by
  apply point3_ext <;> simp

theorem embedXZ_injective : Function.Injective embedXZ := fun p q h =>
  point2_ext (by simpa  using congrArg (· 0) h)
    (by simpa  using congrArg (· 2) h)

end EmbedXZHelpers

section UniversalHelpers

/-- Construct a `NonverticalSegment` whose open interior equals a nonempty, bounded, convex,
line-open subset `J ⊆ Point2` lying on the nonvertical line `y = slope * x + intercept`. -/
theorem exists_nonverticalSegment_of_open_convex_line
    {J : Set Point2} {slope intercept : ℝ}
    (hne : J.Nonempty)
    (hline : ∀ p ∈ J, p 1 = slope * p 0 + intercept)
    (hcvx : Convex ℝ J)
    (hbdd : ∃ R : ℝ, ∀ p ∈ J, |p 0| ≤ R)
    (hopen : ∀ p ∈ J, ∃ δ > 0, ∀ x : ℝ, |x - p 0| < δ → mkPoint2 x (slope * x + intercept) ∈ J) :
    ∃ s : NonverticalSegment, s.slope = slope ∧ s.intercept = intercept ∧ s.openSet = J := by
  let proj : Point2 →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Ix : Set ℝ := proj '' J
  have hIx_ne : Ix.Nonempty := hne.image proj
  rcases hbdd with ⟨R, hR⟩
  have hIx_bddB : BddBelow Ix := ⟨-R, by rintro _ ⟨p, hp, rfl⟩; exact (abs_le.mp (hR p hp)).1⟩
  have hIx_bddA : BddAbove Ix := ⟨R, by rintro _ ⟨p, hp, rfl⟩; exact (abs_le.mp (hR p hp)).2⟩
  have hIx_cvx : Convex ℝ Ix := hcvx.linear_image proj
  have hIx_open : IsOpen Ix := by
    rw [Metric.isOpen_iff]
    rintro x ⟨p, hp, rfl⟩
    rcases hopen p hp with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    exact ⟨mkPoint2 y (slope * y + intercept), hball y hy, mkPoint2_zero y _⟩
  set xL := sInf Ix
  set xR := sSup Ix
  have hIx_eq : Ix = Ioo xL xR := by
    ext x; constructor
    · intro hx
      rcases Metric.isOpen_iff.mp hIx_open x hx with ⟨δ, hδ, hb⟩
      have hm : x - δ / 2 ∈ Ix := hb (by
        rw [Metric.mem_ball, Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ)]; linarith)
      have hp : x + δ / 2 ∈ Ix := hb (by
        rw [Metric.mem_ball, Real.dist_eq, show x + δ / 2 - x = δ / 2 by ring,
          abs_of_pos (half_pos hδ)]; linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hIx_bddB hm) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hIx_bddA hp)⟩
    · rintro ⟨h1, h2⟩
      rcases exists_lt_of_csInf_lt hIx_ne h1 with ⟨a, ha, hax⟩
      rcases exists_lt_of_lt_csSup hIx_ne h2 with ⟨b, hb, hxb⟩
      exact hIx_cvx.ordConnected.out ha hb ⟨hax.le, hxb.le⟩
  have hxlt : xL < xR := by
    rcases hIx_ne with ⟨x, hx⟩
    rw [hIx_eq] at hx
    exact lt_trans hx.1 hx.2
  refine ⟨⟨xL, xR, slope, intercept, hxlt⟩, rfl, rfl, ?_⟩
  ext p
  simp only [NonverticalSegment.mem_openSet_iff, NonverticalSegment.eval_eq_linear]
  constructor
  · rintro ⟨hxIoo, hy⟩
    have hxIx : p 0 ∈ Ix := hIx_eq.symm ▸ hxIoo
    rcases hxIx with ⟨q, hq, hq0⟩
    have hq0' : q 0 = p 0 := hq0
    have hpq : p = q := point2_ext hq0'.symm (by rw [hy, hline q hq, hq0'])
    exact hpq ▸ hq
  · intro hp
    exact ⟨hIx_eq ▸ ⟨p, hp, rfl⟩, hline p hp⟩

/-- If the open interiors of two nonvertical segments intersect in at most one point, then their
closed point sets also intersect in at most one point. -/
theorem subsingleton_inter_of_openSet_subsingleton {s₁ s₂ : NonverticalSegment}
    (h : (s₁.openSet ∩ s₂.openSet).Subsingleton) : (s₁.toSet ∩ s₂.toSet).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  have hxne : p 0 ≠ q 0 := fun h0 =>
    hpq (point2_ext h0 (by rw [hp.1.2, hq.1.2, h0]))
  let m₁ : Point2 := (2 / 3 : ℝ) • p + (1 / 3 : ℝ) • q
  let m₂ : Point2 := (1 / 3 : ℝ) • p + (2 / 3 : ℝ) • q
  have hmem : ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 →
      a • p + b • q ∈ s₁.openSet ∩ s₂.openSet := fun a b ha hb hab => by
    have haux : ∀ s : NonverticalSegment, p ∈ s.toSet → q ∈ s.toSet →
        a • p + b • q ∈ s.openSet := fun s hps hqs => by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have : s.xLeft = a * s.xLeft + b * s.xLeft := by linear_combination -(s.xLeft) * hab
          nlinarith [hps.1.1, hqs.1.1]
        · have : s.xLeft = a * s.xLeft + b * s.xLeft := by linear_combination -(s.xLeft) * hab
          nlinarith [hps.1.1, hqs.1.1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have : s.xRight = a * s.xRight + b * s.xRight := by linear_combination -(s.xRight) * hab
          nlinarith [hps.1.2, hqs.1.2]
        · have : s.xRight = a * s.xRight + b * s.xRight := by linear_combination -(s.xRight) * hab
          nlinarith [hps.1.2, hqs.1.2]
      · simp only [NonverticalSegment.eval_eq_linear, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hp1 := hps.2; have hq1 := hqs.2
        simp only [NonverticalSegment.eval_eq_linear] at hp1 hq1
        rw [hp1, hq1]
        linear_combination s.intercept * hab
    exact ⟨haux s₁ hp.1 hq.1, haux s₂ hp.2 hq.2⟩
  have hm1 : m₁ ∈ s₁.openSet ∩ s₂.openSet :=
    hmem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hm2 : m₂ ∈ s₁.openSet ∩ s₂.openSet :=
    hmem (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  have heq := congrArg (· 0) (h hm1 hm2)
  simp only [m₁, m₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq
  exact hxne (by linarith)

/-- `OpenEnvelopeIntersections S₁ S₂` is finite whenever every pair `(s₁, s₂) ∈ S₁ × S₂`
intersects in at most one point. -/
theorem finite_openEnvelopeIntersections_of_subsingleton {S₁ S₂ : Finset NonverticalSegment}
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) :
    (OpenEnvelopeIntersections S₁ S₂).Finite := by
  let Pset : Set (NonverticalSegment × NonverticalSegment) := ↑(S₁ ×ˢ S₂)
  have hsub : OpenEnvelopeIntersections S₁ S₂ ⊆ ⋃ p ∈ Pset, p.1.toSet ∩ p.2.toSet := by
    rintro x ⟨⟨s₁, hs₁, s₂, hs₂, hx1, hx2⟩, _, _⟩
    exact Set.mem_iUnion₂.mpr ⟨(s₁, s₂), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hs₁, hs₂⟩),
      ⟨hx1, hx2⟩⟩
  refine ((Finset.finite_toSet (S₁ ×ˢ S₂)).biUnion fun p hp => ?_).subset hsub
  rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨h1, h2⟩
  exact (hno p.1 h1 p.2 h2).finite

/-- Cover a closed interval `Icc a b` by `N = ⌈2 (b - a) / d⌉ + 2` overlapping open intervals of
length `d > 0`. -/
theorem exists_strip_cover_Icc {a b d : ℝ} (hd : 0 < d) :
    let N : ℕ := Nat.ceil (2 * (b - a) / d) + 2
    let tLo : Fin N → ℝ := fun r => a + (r.val : ℝ) * (d / 2) - d / 4
    ∀ t ∈ Icc a b, ∃ r : Fin N, t ∈ Ioo (tLo r) (tLo r + d) := by
  intro N tLo t ⟨hta, htb⟩
  have hd2 : 0 < d / 2 := half_pos hd
  let q : ℝ := (t - a) / (d / 2)
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hta) hd2.le
  have hq_le : q ≤ 2 * (b - a) / d := by
    have : q = 2 * (t - a) / d := by dsimp only [q]; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  let rn : ℕ := Nat.floor q
  have hrn_lt : rn < N := by
    have hfl : (rn : ℝ) ≤ q := Nat.floor_le hq0
    have hceil : 2 * (b - a) / d ≤ (Nat.ceil (2 * (b - a) / d) : ℝ) := Nat.le_ceil _
    have hlt_real : (rn : ℝ) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    exact_mod_cast hlt_real
  refine ⟨⟨rn, hrn_lt⟩, ?_, ?_⟩
  · have hfl : (rn : ℝ) ≤ q := Nat.floor_le hq0
    have hmul : (rn : ℝ) * (d / 2) ≤ t - a := by
      have := mul_le_mul_of_nonneg_right hfl hd2.le
      rwa [div_mul_cancel₀ _ hd2.ne'] at this
    dsimp only [tLo]; linarith
  · have hlt : q < (rn : ℝ) + 1 := Nat.lt_floor_add_one q
    have hmul : t - a < ((rn : ℝ) + 1) * (d / 2) := by
      have := mul_lt_mul_of_pos_right hlt hd2
      rwa [div_mul_cancel₀ _ hd2.ne'] at this
    dsimp only [tLo]; linarith

/-- **Universal Vertex-Slide Blocking Lemma**: if robot vertex `p` touches obstacle face `T.relint`
at placement `v`, `u ≠ 0` is transverse to `T.normal`, and `p + (τ * s) • u ∈ B.body` for all
`τ ∈ [0, d]`, then every shifted placement `v - (τ * s) • u` (`τ ∈ (0, d)`) is non-free! -/
theorem not_free_of_vertex_slide_segment {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {p u v : Point3} {T : ObstacleTriangle} (hT : T ∈ scene.allFaces)
    (hpT : p + v ∈ T.relint) (hu_ne : u ≠ 0) (hu_tr : inner ℝ T.normal u ≠ 0)
    {s d : ℝ} (hs : s = 1 ∨ s = -1) (hseg : ∀ τ ∈ Icc 0 d, p + (τ * s) • u ∈ B.body)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 d) :
    ¬ IsFreePlacement B.body scene (v - (τ * s) • u) := by
  intro hfree
  rcases Set.mem_iUnion.mp hT with ⟨idx, hTidx⟩
  rcases (scene.obstacles idx).face_inward_halfBall T hTidx (p + v) hpT with ⟨σ, hσ, ε, hε, hball⟩
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  set M : ℝ := σ * s * inner ℝ T.normal u
  have hM_ne : M ≠ 0 := mul_ne_zero (mul_ne_zero hσ_ne hs_ne) hu_tr
  let δ : ℝ := min (min τ (d - τ)) (ε / ‖u‖) / 2
  have hδpos : 0 < δ := by
    have h1 : 0 < τ := hτ.1
    have h2 : 0 < d - τ := sub_pos.mpr hτ.2
    have h3 : 0 < ε / ‖u‖ := div_pos hε hupos
    dsimp only [δ]; positivity
  let sgn : ℝ := if 0 < M then 1 else -1
  let η : ℝ := sgn * δ
  have hη_abs : |η| = δ := by
    dsimp only [η, sgn]; rw [abs_mul, abs_of_pos hδpos]; split_ifs <;> simp
  have hη_le1 : |η| < τ := by
    rw [hη_abs]; dsimp only [δ]
    have h1 : min (min τ (d - τ)) (ε / ‖u‖) ≤ τ :=
      (min_le_left (min τ (d - τ)) (ε / ‖u‖)).trans (min_le_left τ (d - τ))
    have hpos : 0 < τ := hτ.1
    linarith
  have hη_le2 : |η| < d - τ := by
    rw [hη_abs]; dsimp only [δ]
    have h1 : min (min τ (d - τ)) (ε / ‖u‖) ≤ d - τ :=
      (min_le_left (min τ (d - τ)) (ε / ‖u‖)).trans (min_le_right τ (d - τ))
    have hpos : 0 < d - τ := sub_pos.mpr hτ.2
    linarith
  have hη_le3 : |η| * ‖u‖ < ε := by
    rw [hη_abs]; dsimp only [δ]
    have hle : min (min τ (d - τ)) (ε / ‖u‖) ≤ ε / ‖u‖ := min_le_right _ _
    have hlt : min (min τ (d - τ)) (ε / ‖u‖) / 2 < ε / ‖u‖ := by
      have : 0 < ε / ‖u‖ := div_pos hε hupos; linarith
    have hmul := mul_lt_mul_of_pos_right hlt hupos
    rwa [div_mul_cancel₀ _ hupos.ne'] at hmul
  have hτη : τ + η ∈ Icc 0 d := by
    have h := abs_lt.mp hη_le1; have h' := abs_lt.mp hη_le2
    exact ⟨by linarith, by linarith⟩
  let b : Point3 := p + ((τ + η) * s) • u
  have hb : b ∈ B.body := hseg (τ + η) hτη
  have hbv_eq : b + (v - (τ * s) • u) = (p + v) + (η * s) • u := by
    dsimp only [b]; module
  have hbv_int : b + (v - (τ * s) • u) ∈ interior (scene.obstacles idx).body := by
    apply hball
    · rw [hbv_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, habs_s, mul_one]
      exact hη_le3
    · rw [hbv_eq, add_sub_cancel_left, inner_smul_right]
      have hprod : σ * (η * s * inner ℝ T.normal u) = η * M := by dsimp only [M]; ring
      rw [hprod]
      dsimp only [η, sgn]
      split_ifs with hMpos
      · nlinarith
      · have hMneg : M < 0 := lt_of_le_of_ne (not_lt.mp hMpos) hM_ne
        nlinarith
  exact Set.disjoint_left.mp (hfree idx) ⟨b, hb, rfl⟩ hbv_int

/-- **Universal Face-Interior vs. Obstacle-Edge Blocking Lemma**: if a relative interior point `b'`
of robot face `F ∈ B.faces` meets an open obstacle edge `c₀ ∈ eC.openSet` at placement `v'`, and
`eC` is transverse to `F`, then `v'` is non-free! -/
theorem not_free_of_faceRelint_hits_edge {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {F : RobotFace} (hF : F ∈ B.faces) {b' v' c₀ : Point3} (hb' : b' ∈ F.relint)
    {eC : ObstacleEdge} (heC : eC ∈ scene.allEdges) (hc₀ : c₀ ∈ eC.openSet)
    (heq : b' + v' = c₀) (htr : inner ℝ F.normal eC.dir ≠ 0) :
    ¬ IsFreePlacement B.body scene v' := by
  intro hfree
  rcases Set.mem_iUnion.mp heC with ⟨idx, heCidx⟩
  rcases (scene.obstacles idx).edge_inward_wedge eC heCidx c₀ hc₀ with ⟨w, ε, hε, hwedge⟩
  rcases F.relint_open b' hb' with ⟨ρ, hρ, hopenF⟩
  let α : ℝ := -(inner ℝ F.normal w / inner ℝ F.normal eC.dir)
  let K : ℝ := |α| * ‖eC.dir‖ + ‖w‖ + 1
  let L : ℝ := |α| + 1
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hLpos : 0 < L := by dsimp only [L]; positivity
  let t : ℝ := min (ε / (2 * L)) (ρ / (2 * K))
  have htpos : 0 < t := lt_min (by positivity) (by positivity)
  let a : ℝ := α * t
  have ha_lt : |a| < ε := by
    rw [show |a| = |α| * t by dsimp only [a]; rw [abs_mul, abs_of_pos htpos]]
    have ht1 : t ≤ ε / (2 * L) := min_le_left _ _
    have hle1 : |α| * t ≤ L * (ε / (2 * L)) := by
      have : |α| ≤ L := by dsimp only [L]; linarith
      nlinarith
    have hcalc : L * (ε / (2 * L)) = ε / 2 := by field_simp [hLpos.ne']
    linarith
  have ht_lt : t < ε := by
    have ht1 : t ≤ ε / (2 * L) := min_le_left _ _
    have hL1 : 1 ≤ L := by dsimp only [L]; linarith [abs_nonneg α]
    have h2 : ε / (2 * L) ≤ ε / 2 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    linarith
  let δ : Point3 := a • eC.dir + t • w
  have hδ_orth : inner ℝ F.normal δ = 0 := by
    dsimp only [δ, a, α]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    field_simp [htr]; ring
  have hδ_norm : ‖δ‖ < ρ := by
    have ht2 : t ≤ ρ / (2 * K) := min_le_right _ _
    have h1 : ‖δ‖ ≤ |α| * t * ‖eC.dir‖ + t * ‖w‖ := by
      calc ‖a • eC.dir + t • w‖ ≤ ‖a • eC.dir‖ + ‖t • w‖ := norm_add_le _ _
        _ = |a| * ‖eC.dir‖ + |t| * ‖w‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs]
        _ = |α| * t * ‖eC.dir‖ + t * ‖w‖ := by
            rw [show |a| = |α| * t by dsimp only [a]; rw [abs_mul, abs_of_pos htpos],
              abs_of_pos htpos]
    have h2 : |α| * t * ‖eC.dir‖ + t * ‖w‖ < t * K := by
      dsimp only [K]; nlinarith
    have h3 : t * K ≤ (ρ / (2 * K)) * K := mul_le_mul_of_nonneg_right ht2 hKpos.le
    have h4 : (ρ / (2 * K)) * K = ρ / 2 := by field_simp [hKpos.ne']
    linarith
  have hbδ_rel : b' + δ ∈ F.relint := by
    apply hopenF (b' + δ)
    · rw [show b' + δ - F.origin = (b' - F.origin) + δ by abel, inner_add_right,
        F.subset_plane b' (F.relint_subset hb'), hδ_orth, add_zero]
    · rwa [add_sub_cancel_left]
  have hbδ_body : b' + δ ∈ B.body := B.faces_subset F hF (F.relint_subset hbδ_rel)
  have hz_int : (b' + δ) + v' ∈ interior (scene.obstacles idx).body := by
    have hsum : (b' + δ) + v' = c₀ + a • eC.dir + t • w := by
      rw [← heq]; dsimp only [δ]; abel
    rw [hsum]
    exact hwedge a t ha_lt htpos ht_lt
  exact Set.disjoint_left.mp (hfree idx) ⟨b' + δ, hbδ_body, rfl⟩ hz_int

/-- **Universal Robot-Interior vs. Obstacle Blocking Lemma**: if a 3D interior point `b'` of
`B.body` meets any point `q` of an obstacle `(scene.obstacles idx).body` at placement `v'`, then
`v'` is non-free! -/
theorem not_free_of_interior_hits_obstacle {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {idx : Fin scene.numObstacles} {b' v' q : Point3} (hb' : b' ∈ interior B.body)
    (hq : q ∈ (scene.obstacles idx).body) (heq : b' + v' = q) :
    ¬ IsFreePlacement B.body scene v' := by
  intro hfree
  rcases Metric.isOpen_iff.mp isOpen_interior b' hb' with ⟨ε, hε, hball⟩
  have hq_cl : q ∈ closure (interior (scene.obstacles idx).body) := by
    rwa [(scene.obstacles idx).isRegularClosed]
  rcases Metric.mem_closure_iff.mp hq_cl ε hε with ⟨z, hzint, hqz⟩
  have hzb : z - v' ∈ B.body := by
    apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    rw [dist_comm, dist_eq_norm] at hqz
    rwa [show z - v' - b' = z - q by rw [← heq]; abel]
  exact Set.disjoint_left.mp (hfree idx) ⟨z - v', hzb, sub_add_cancel z v'⟩ hzint

end UniversalHelpers

section PolygonHelpers

namespace FullyParallelPolygon

/-- Every vertex `P.verts m` of a fully-parallel `2k`-gon (`k ≥ 2`) admits a chord of length at
least `P.minOppEdgeLen i` contained in `P.body2D` parallel to edge `i`. -/
theorem vertex_slice_segment (P : FullyParallelPolygon) (i m : Fin (2 * P.halfSides)) :
    let u : Point2 := (P.edgeLen i)⁻¹ • P.edgeVec i
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ τ ∈ Icc 0 (P.minOppEdgeLen i), P.verts m + (τ * s) • u ∈ P.body2D := by
  intro u
  have hm_body : P.verts m ∈ P.body2D := subset_convexHull ℝ (Set.range P.verts) ⟨m, rfl⟩
  obtain ⟨qBot, qTop, L, hqBot, hqTop, hLd, hcol, hdiff⟩ := P.slice_length_ge i hm_body
  have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero (P.edgeLen_pos i).ne') (P.edgeVec_ne_zero i)
  have hcol_ex : ∃ α : ℝ, qBot - P.verts m = α • u := by
    have hc : ∃ k : Fin 2, u k ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (point2_ext (hall 0) (hall 1))
    rcases hc with ⟨k, hk⟩
    refine ⟨(qBot - P.verts m) k / u k, ?_⟩
    simp only [det2_eq_coords, PiLp.sub_apply] at hcol
    fin_cases k <;>
      (apply point2_ext <;>
        simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul] at hk ⊢ <;>
        field_simp [hk]; linarith)
  rcases hcol_ex with ⟨α, hα⟩
  have hqBot_eq : qBot = P.verts m + α • u := by rw [← hα]; abel
  have hqTop_eq : qTop = P.verts m + (α + L) • u := by
    have : qTop = qBot + L • u := by rw [← hdiff]; abel
    rw [this, hqBot_eq, add_assoc, ← add_smul]
  have hLpos : 0 < L := lt_of_lt_of_le (P.minOppEdgeLen_pos i) hLd
  have hnot_strict : ¬ (α < 0 ∧ 0 < α + L) := by
    rintro ⟨hαneg, hαLpos⟩
    have hmem : P.verts m ∈ openSegment ℝ qBot qTop := by
      rw [openSegment_eq_image]
      refine ⟨-α / L, ⟨div_pos (by linarith) hLpos, (div_lt_one hLpos).mpr (by linarith)⟩, ?_⟩
      rw [hqBot_eq, hqTop_eq]
      have hcoeff : (1 - -α / L) * α + (-α / L) * (α + L) = 0 := by
        field_simp [hLpos.ne']; ring
      calc (1 - -α / L) • (P.verts m + α • u) + (-α / L) • (P.verts m + (α + L) • u)
          = P.verts m + ((1 - -α / L) * α + (-α / L) * (α + L)) • u := by module
        _ = P.verts m := by rw [hcoeff, zero_smul, add_zero]
    have heq : qBot = P.verts m := (P.verts_mem_extremePoints m).2 hqBot hqTop hmem
    have h0 : α • u = 0 := by
      have : P.verts m + α • u = P.verts m := hqBot_eq.symm.trans heq
      exact add_left_cancel (this.trans (add_zero _).symm)
    exact hαneg.ne ((smul_eq_zero.mp h0).resolve_right hu_ne)
  have hcvxP : Convex ℝ P.body2D := convex_convexHull ℝ _
  by_cases hα0 : 0 ≤ α
  · refine ⟨1, Or.inl rfl, fun τ hτ => ?_⟩
    have hdist : 0 < α + L := by linarith
    have hlam0 : 0 ≤ τ / (α + L) := div_nonneg hτ.1 hdist.le
    have hlam1 : τ / (α + L) ≤ 1 := (div_le_one hdist).mpr (by linarith [hτ.2, hLd])
    have hcomb : P.verts m + (τ * 1) • u =
        (1 - τ / (α + L)) • P.verts m + (τ / (α + L)) • qTop := by
      rw [hqTop_eq, smul_add]
      have hsc : (τ / (α + L)) • ((α + L) • u) = (τ * 1) • u := by
        rw [smul_smul, div_mul_cancel₀ _ hdist.ne', mul_one]
      rw [hsc]; module
    rw [hcomb]
    exact hcvxP hm_body hqTop (by linarith) hlam0 (by ring)
  · have hαL0 : α + L ≤ 0 := by
      by_contra hgt; push Not at hgt; exact hnot_strict ⟨lt_of_not_ge hα0, hgt⟩
    refine ⟨-1, Or.inr rfl, fun τ hτ => ?_⟩
    have hdist : 0 < -α := by linarith
    have hlam0 : 0 ≤ τ / (-α) := div_nonneg hτ.1 hdist.le
    have hlam1 : τ / (-α) ≤ 1 := (div_le_one hdist).mpr (by linarith [hτ.2, hLd])
    have hcomb : P.verts m + (τ * (-1)) • u =
        (1 - τ / (-α)) • P.verts m + (τ / (-α)) • qBot := by
      rw [hqBot_eq, smul_add]
      have hsc : (τ / (-α)) • (α • u) = (τ * (-1)) • u := by
        have hαne : α ≠ 0 := by linarith
        rw [smul_smul]; congr 1; field_simp [hαne]
      rw [hsc]; module
    rw [hcomb]
    exact hcvxP hm_body hqBot (by linarith) hlam0 (by ring)

theorem toRobot_faces_nonempty (P : FullyParallelPolygon) : P.toRobot.faces.Nonempty := by
  rw [P.toRobot_faces]; exact Finset.singleton_nonempty _

theorem toRobot_faces_par_disjoint (P : FullyParallelPolygon) :
    ∀ F₁ ∈ P.toRobot.faces, ∀ F₂ ∈ P.toRobot.faces, F₁ ≠ F₂ →
      AreParallel3 F₁.normal F₂.normal → Disjoint F₁.toSet F₂.toSet := by
  intro F₁ h1 F₂ h2 hne
  rw [P.toRobot_faces, Finset.mem_singleton] at h1 h2
  exact absurd (h1.trans h2.symm) hne

/-- Two edges of `P` are parallel in `ℝ³` if and only if they are identical or opposite. -/
theorem robotEdge_parallel_iff (P : FullyParallelPolygon) (i j : Fin (2 * P.halfSides)) :
    AreParallel3 (P.robotEdge i).dir (P.robotEdge j).dir ↔ j = i ∨ j = P.oppIdx i := by
  rw [P.robotEdge_dir i, P.robotEdge_dir j]
  have hcr : AreParallel3 (embedXZ (P.edgeVec i)) (embedXZ (P.edgeVec j)) ↔
      det2 (P.edgeVec i) (P.edgeVec j) = 0 := by
    simp only [areParallel3_iff, det2_eq_coords]
    constructor
    · intro h
      have h1 := congrArg (· 1) h
      simp only [cross3_one, embedXZ_apply_zero, embedXZ_apply_two, PiLp.zero_apply] at h1
      linarith
    · intro h
      apply point3_ext
      · simp
      · simp; linarith
      · simp
  rw [hcr]
  constructor
  · intro hdet
    by_contra hne; push Not at hne
    rcases hne with ⟨hji, hjopp⟩
    have hk := P.hk; have hi := i.isLt; have hj := j.isLt
    let m : ℕ := (j.val + 2 * P.halfSides - i.val) % (2 * P.halfSides)
    have hm_eq : m = if i.val ≤ j.val then j.val - i.val else j.val + 2 * P.halfSides - i.val := by
      dsimp only [m]
      split_ifs with h
      · rw [show j.val + 2 * P.halfSides - i.val = (j.val - i.val) + 2 * P.halfSides by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hm_ne0 : m ≠ 0 := fun h0 => hji (Fin.ext (by split_ifs at hm_eq <;> omega))
    have hm_nek : m ≠ P.halfSides := fun h0 => hjopp (Fin.ext (by
      simp only [oppIdx_eq]
      by_cases hlt : i.val + P.halfSides < 2 * P.halfSides
      · rw [Nat.mod_eq_of_lt hlt]; split_ifs at hm_eq <;> omega
      · rw [show i.val + P.halfSides = (i.val + P.halfSides - 2 * P.halfSides) +
            2 * P.halfSides by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        split_ifs at hm_eq <;> omega))
    have hm_lt : m < 2 * P.halfSides := Nat.mod_lt _ (by omega)
    have hj_eq : j = ⟨(i.val + m) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
      ext; change j.val = (i.val + m) % (2 * P.halfSides)
      by_cases hlt : i.val + m < 2 * P.halfSides
      · rw [Nat.mod_eq_of_lt hlt]; split_ifs at hm_eq <;> omega
      · rw [show i.val + m = (i.val + m - 2 * P.halfSides) + 2 * P.halfSides by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        split_ifs at hm_eq <;> omega
    rcases lt_or_gt_of_ne hm_nek with hlt | hgt
    · exact (hj_eq ▸ P.det2_edgeVec_pos i m (by omega) hlt).ne' hdet
    · have hop_eq : P.oppIdx j =
          ⟨(i.val + (m - P.halfSides)) % (2 * P.halfSides), Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [oppIdx_eq]
        by_cases h1 : j.val + P.halfSides < 2 * P.halfSides <;>
          by_cases h2 : i.val + (m - P.halfSides) < 2 * P.halfSides
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; split_ifs at hm_eq <;> omega
        · rw [Nat.mod_eq_of_lt h1,
            show i.val + (m - P.halfSides) =
              (i.val + (m - P.halfSides) - 2 * P.halfSides) + 2 * P.halfSides by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          split_ifs at hm_eq <;> omega
        · rw [show j.val + P.halfSides =
              (j.val + P.halfSides - 2 * P.halfSides) + 2 * P.halfSides by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2]
          split_ifs at hm_eq <;> omega
        · rw [show j.val + P.halfSides =
              (j.val + P.halfSides - 2 * P.halfSides) + 2 * P.halfSides by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            show i.val + (m - P.halfSides) =
              (i.val + (m - P.halfSides) - 2 * P.halfSides) + 2 * P.halfSides by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          split_ifs at hm_eq <;> omega
      have hpos := hop_eq ▸ P.det2_edgeVec_pos i (m - P.halfSides) (by omega) (by omega)
      rcases P.edgeVec_oppIdx j with ⟨c, hc, hEq⟩
      rw [hEq] at hpos
      have hlin : det2 (P.edgeVec i) ((-c) • P.edgeVec j) =
          (-c) * det2 (P.edgeVec i) (P.edgeVec j) := by
        simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlin, hdet, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · rintro (rfl | rfl)
    · simp [det2_eq_coords]; ring
    · rcases P.edgeVec_oppIdx i with ⟨c, _, hEq⟩
      rw [hEq]; simp only [det2_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring

/-- Uniform bound on vertex norms of `P` (`≥ 1`), used to bound `P.body2D` in strip covers. -/
noncomputable def maxVertNorm (P : FullyParallelPolygon) : ℝ :=
  1 + (Finset.univ.image fun m : Fin (2 * P.halfSides) => ‖P.verts m‖).max'
    (Finset.image_nonempty.mpr ⟨⟨0, by have := P.hk; omega⟩, Finset.mem_univ _⟩)

theorem maxVertNorm_pos (P : FullyParallelPolygon) : 0 < P.maxVertNorm := by
  have hmem : ‖P.verts ⟨0, by have := P.hk; omega⟩‖ ∈
      Finset.univ.image (fun m : Fin (2 * P.halfSides) => ‖P.verts m‖) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hle := Finset.le_max' _ _ hmem
  dsimp only [maxVertNorm]
  linarith [norm_nonneg (P.verts ⟨0, by have := P.hk; omega⟩)]

theorem norm_le_maxVertNorm (P : FullyParallelPolygon) {p : Point2} (hp : p ∈ P.body2D) :
    ‖p‖ ≤ P.maxVertNorm := by
  have hsub : Set.range P.verts ⊆ Metric.closedBall (0 : Point2) P.maxVertNorm := by
    rintro _ ⟨m, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem : ‖P.verts m‖ ∈ Finset.univ.image (fun r : Fin (2 * P.halfSides) => ‖P.verts r‖) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ m)
    have hle := Finset.le_max' _ _ hmem
    dsimp only [maxVertNorm]; linarith
  have hmem := convexHull_min hsub (convex_closedBall (0 : Point2) P.maxVertNorm) hp
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- Constant `∑_i 2 (⌊L_i / d_i⌋ + 1)` governing 1D sliding bounds for `P`. -/
@[expose] noncomputable def slideRatioSum (P : FullyParallelPolygon) : ℕ :=
  ∑ i : Fin (2 * P.halfSides), 2 * (Nat.floor (P.edgeLen i / P.minOppEdgeLen i) + 1)

theorem slideRatioSum_eq_sum (P : FullyParallelPolygon) :
    P.slideRatioSum =
      ∑ i : Fin (2 * P.halfSides), 2 * (Nat.floor (P.edgeLen i / P.minOppEdgeLen i) + 1) := rfl

/-- Number of overlapping horizontal strips of height `P.minOppEdgeLen i` covering
`[-P.maxVertNorm, P.maxVertNorm]`. -/
@[expose] noncomputable def stripCount (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) : ℕ :=
  Nat.ceil (2 * (2 * P.maxVertNorm) / P.minOppEdgeLen i) + 2

theorem stripCount_eq_ceil (P : FullyParallelPolygon) (i : Fin (2 * P.halfSides)) :
    P.stripCount i = Nat.ceil (2 * (2 * P.maxVertNorm) / P.minOppEdgeLen i) + 2 := rfl

end FullyParallelPolygon

end PolygonHelpers

section ContactSubsets

/-- Triple contacts involving at least one pair of same or parallel robot edges (`main.tex:298`). -/
@[expose] def ParallelEdgeTripleContacts (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ O₁ O₂ O₃ : GenericContactSpec B scene,
      O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
      RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧ RealizesStrictContact O₃ v ∧
      ∃ (e₁ : RobotEdge) (he₁ : e₁ ∈ B.edges) (eC₁ : ObstacleEdge) (heC₁ : eC₁ ∈ scene.allEdges)
        (e₂ : RobotEdge) (he₂ : e₂ ∈ B.edges) (eC₂ : ObstacleEdge) (heC₂ : eC₂ ∈ scene.allEdges),
        O₁ = .edge e₁ he₁ eC₁ heC₁ ∧ O₂ = .edge e₂ he₂ eC₂ heC₂ ∧ AreParallel3 e₁.dir e₂.dir}

/-- Triple contacts involving at least one face contact (`main.tex:290`). -/
@[expose] def FaceContactTripleContacts (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ O₁ O₂ O₃ : GenericContactSpec B scene,
      O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
      RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧ RealizesStrictContact O₃ v ∧
      ∃ (F : RobotFace) (hF : F ∈ B.faces) (q : Point3) (hq : q ∈ scene.allVertices),
        O₁ = .face F hF q hq}

end ContactSubsets

section SlidingAuxiliary

/-- Local preservation of a strict polygon edge contact or face contact under small translation
parallel to `u₃ = embedXZ u₂` (for `i`-th edge direction). -/
theorem preserves_strict_along_u3 (P : FullyParallelPolygon) {scene : ObstacleScene}
    (i : Fin (2 * P.halfSides)) {O : GenericContactSpec P.toRobot scene} {v : Point3}
    (hO : RealizesStrictContact O v)
    (hpar : (∃ F hF q hq, O = .face F hF q hq) ∨
      (∃ j eC heC, (j = i ∨ j = P.oppIdx i) ∧
        O = .edge (P.robotEdge j) ((P.mem_toRobot_edges _).mpr ⟨j, rfl⟩) eC heC)) :
    let u₃ : Point3 := embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i)
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → RealizesStrictContact O (v + t • u₃) := by
  intro u₃
  have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
  have hu3_norm : ‖u₃‖ = 1 := by
    rw [norm_embedXZ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen_pos)]
    exact inv_mul_cancel₀ hlen_pos.ne'
  rcases hpar with ⟨F, hF, q, hq, rfl⟩ | ⟨j, eC, heC, hjpar, rfl⟩
  · have hF_eq : F = P.robotFace := by rw [P.toRobot_faces, Finset.mem_singleton] at hF; exact hF
    subst hF_eq
    rcases hO with ⟨f, hfrel, hfv⟩
    rcases P.robotFace.relint_open f hfrel with ⟨ρ, hρ, hopen⟩
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    refine ⟨f - t • u₃, ?_, by rw [← hfv]; abel⟩
    apply hopen (f - t • u₃)
    · rw [show f - t • u₃ - P.robotFace.origin = (f - P.robotFace.origin) - t • u₃ by abel,
        inner_sub_right, P.robotFace.subset_plane f (P.robotFace.relint_subset hfrel),
        inner_smul_right, P.robotFace_normal, inner_point3]
      simp [u₃]
    · rw [show f - t • u₃ - f = -(t • u₃) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
        hu3_norm, mul_one]
      exact ht
  · rcases hO with ⟨c, ⟨b, hbopen, hbv⟩, hcopen⟩
    rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hbopen
    rcases hbopen with ⟨θ, ⟨hθ0, hθ1⟩, hb_eq⟩
    have hu_dir : ∃ lam : ℝ, lam ≠ 0 ∧ u₃ = lam • (P.robotEdge j).dir := by
      rcases hjpar with hj1 | hj2
      · rw [hj1]
        refine ⟨(P.edgeLen i)⁻¹, inv_ne_zero hlen_pos.ne', ?_⟩
        rw [P.robotEdge_dir i, ← embedXZ_smul]
      · rw [hj2]
        rcases P.edgeVec_oppIdx i with ⟨c0, hc0, hEq⟩
        refine ⟨-(P.edgeLen i * c0)⁻¹, neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hlen_pos.ne'
          hc0.ne')), ?_⟩
        rw [P.robotEdge_dir (P.oppIdx i), hEq, ← embedXZ_smul, smul_smul]
        dsimp only [u₃]; congr 2; rw [inv_eq_one_div]; field_simp [hlen_pos.ne', hc0.ne']
    rcases hu_dir with ⟨lam, hlam, hu_eq⟩
    let δ : ℝ := min θ (1 - θ) / |lam|
    have hδpos : 0 < δ := div_pos (lt_min hθ0 (sub_pos.mpr hθ1)) (abs_pos.mpr hlam)
    refine ⟨δ, hδpos, fun t ht => ?_⟩
    refine ⟨c, ⟨b - t • u₃, ?_, by rw [← hbv]; abel⟩, hcopen⟩
    rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image']
    have hlt : |t * lam| < min θ (1 - θ) := by
      rw [abs_mul]
      have := mul_lt_mul_of_pos_right ht (abs_pos.mpr hlam)
      rwa [div_mul_cancel₀ _ (abs_pos.mpr hlam).ne'] at this
    have h1 := abs_lt.mp (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le hlt (min_le_right _ _))
    refine ⟨θ - t * lam, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← hb_eq, hu_eq, smul_smul]
    change (P.robotEdge j).a + (θ - t * lam) • (P.robotEdge j).dir =
      (P.robotEdge j).a + θ • (P.robotEdge j).dir - (t * lam) • (P.robotEdge j).dir
    module

/-- Blocking dichotomy for a 3rd strict generic contact `O₃` along a 1D sliding line
`γ(α) = v₀ - α • u₃` of a `FullyParallelPolygon P` when `O₁, O₂` are preserved along `u₃`. -/
theorem third_contact_blocks_slide (P : FullyParallelPolygon) {scene : ObstacleScene}
    (hgp : InGeneralPosition P.toRobot scene)
    (i : Fin (2 * P.halfSides))
    {O₁ O₂ O₃ : GenericContactSpec P.toRobot scene}
    (h12 : O₁ ≠ O₂) (h13 : O₁ ≠ O₃) (h23 : O₂ ≠ O₃)
    {v₀ : Point3} {α : ℝ}
    (hO₁_pres : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      RealizesStrictContact O₁ ((v₀ - α • embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i)) +
        t • embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i)))
    (hO₂_pres : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      RealizesStrictContact O₂ ((v₀ - α • embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i)) +
        t • embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i)))
    (hO₃ : RealizesStrictContact O₃ (v₀ - α • embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i))) :
    let u₃ := embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i)
    (∀ τ ∈ Ioo 0 (P.minOppEdgeLen i), ¬ IsFreePlacement P.toRobot.body scene (v₀ - (α + τ) • u₃)) ∨
    (∀ τ ∈ Ioo 0 (P.minOppEdgeLen i),
      ¬ IsFreePlacement P.toRobot.body scene (v₀ - (α - τ) • u₃)) := by
  intro u₃
  set v := v₀ - α • u₃
  have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
  have hu3_ne : u₃ ≠ 0 := by
    intro h
    have h2 : (P.edgeLen i)⁻¹ • P.edgeVec i = 0 :=
      embedXZ_injective (h.trans embedXZ_zero.symm)
    exact P.edgeVec_ne_zero i ((smul_eq_zero.mp h2).resolve_left (inv_ne_zero hlen_pos.ne'))
  cases O₃ with
  | face F hF q hq =>
      exfalso
      rcases hO₁_pres with ⟨δ₁, hδ₁, h1⟩
      rcases hO₂_pres with ⟨δ₂, hδ₂, h2⟩
      rcases preserves_strict_along_u3 P i hO₃ (Or.inl ⟨F, hF, q, hq, rfl⟩) with ⟨δ₃, hδ₃, h3⟩
      let t : ℝ := min δ₁ (min δ₂ δ₃) / 2
      have htpos : 0 < t := by positivity
      have ht1 : |t| < δ₁ := by
        rw [abs_of_pos htpos]; dsimp only [t]
        linarith [min_le_left δ₁ (min δ₂ δ₃)]
      have ht2 : |t| < δ₂ := by
        rw [abs_of_pos htpos]; dsimp only [t]
        linarith [(min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃)]
      have ht3 : |t| < δ₃ := by
        rw [abs_of_pos htpos]; dsimp only [t]
        linarith [(min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃)]
      have hsub := hgp.three_strict_generic_unique O₁ O₂ (.face F hF q hq) h12 h13 h23
      have hv0 : RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
          RealizesStrictContact (.face F hF q hq) v :=
        ⟨by simpa using h1 0 (by simpa), by simpa using h2 0 (by simpa), hO₃⟩
      have hvt : RealizesStrictContact O₁ (v + t • u₃) ∧ RealizesStrictContact O₂ (v + t • u₃) ∧
          RealizesStrictContact (.face F hF q hq) (v + t • u₃) :=
        ⟨h1 t ht1, h2 t ht2, h3 t ht3⟩
      have heq : v = v + t • u₃ := hsub hv0 hvt
      have htu : t • u₃ = 0 := add_left_cancel (heq.symm.trans (add_zero v).symm)
      exact hu3_ne ((smul_eq_zero.mp htu).resolve_left htpos.ne')
  | vertex p hp T hT =>
      rcases (P.mem_toRobot_vertices p).mp hp with ⟨m, rfl⟩
      rcases P.vertex_slice_segment i m with ⟨s, hs, hseg2⟩
      have hseg3 : ∀ τ ∈ Icc 0 (P.minOppEdgeLen i),
          embedXZ (P.verts m) + (τ * s) • u₃ ∈ P.toRobot.body := fun τ hτ => by
        rw [P.toRobot_body]
        exact ⟨P.verts m + (τ * s) • ((P.edgeLen i)⁻¹ • P.edgeVec i), hseg2 τ hτ, by
          rw [embedXZ_add, embedXZ_smul]⟩
      have hu_tr : inner ℝ T.normal u₃ ≠ 0 := by
        have htr := hgp.face_not_parallel_robotEdge T hT (P.robotEdge i)
          ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩)
        rw [show u₃ = (P.edgeLen i)⁻¹ • (P.robotEdge i).dir by
          rw [P.robotEdge_dir i, ← embedXZ_smul], inner_smul_right]
        exact mul_ne_zero (inv_ne_zero hlen_pos.ne') htr
      rcases hs with rfl | rfl
      · left; intro τ hτ
        have hnf := not_free_of_vertex_slide_segment hT hO₃ hu3_ne hu_tr (Or.inl rfl) hseg3 hτ
        have heq : v - (τ * 1) • u₃ = v₀ - (α + τ) • u₃ := by dsimp only [v]; module
        rwa [heq] at hnf
      · right; intro τ hτ
        have hnf := not_free_of_vertex_slide_segment hT hO₃ hu3_ne hu_tr (Or.inr rfl) hseg3 hτ
        have heq : v - (τ * (-1)) • u₃ = v₀ - (α - τ) • u₃ := by dsimp only [v]; module
        rwa [heq] at hnf
  | edge eB heB eC heC =>
      rcases (P.mem_toRobot_edges eB).mp heB with ⟨j, rfl⟩
      by_cases hjpar : j = i ∨ j = P.oppIdx i
      · exfalso
        rcases hO₁_pres with ⟨δ₁, hδ₁, h1⟩
        rcases hO₂_pres with ⟨δ₂, hδ₂, h2⟩
        rcases preserves_strict_along_u3 P i hO₃ (Or.inr ⟨j, eC, heC, hjpar, rfl⟩) with
          ⟨δ₃, hδ₃, h3⟩
        let t : ℝ := min δ₁ (min δ₂ δ₃) / 2
        have htpos : 0 < t := by positivity
        have ht1 : |t| < δ₁ := by
          rw [abs_of_pos htpos]; dsimp only [t]; linarith [min_le_left δ₁ (min δ₂ δ₃)]
        have ht2 : |t| < δ₂ := by
          rw [abs_of_pos htpos]; dsimp only [t]
          linarith [(min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃)]
        have ht3 : |t| < δ₃ := by
          rw [abs_of_pos htpos]; dsimp only [t]
          linarith [(min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃)]
        have hsub := hgp.three_strict_generic_unique O₁ O₂ (.edge (P.robotEdge j) heB eC heC)
          h12 h13 h23
        have hv0 : RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
            RealizesStrictContact (.edge (P.robotEdge j) heB eC heC) v :=
          ⟨by simpa using h1 0 (by simpa), by simpa using h2 0 (by simpa), hO₃⟩
        have hvt : RealizesStrictContact O₁ (v + t • u₃) ∧ RealizesStrictContact O₂ (v + t • u₃) ∧
            RealizesStrictContact (.edge (P.robotEdge j) heB eC heC) (v + t • u₃) :=
          ⟨h1 t ht1, h2 t ht2, h3 t ht3⟩
        have heq : v = v + t • u₃ := hsub hv0 hvt
        have htu : t • u₃ = 0 := add_left_cancel (heq.symm.trans (add_zero v).symm)
        exact hu3_ne ((smul_eq_zero.mp htu).resolve_left htpos.ne')
      · push Not at hjpar
        rcases hO₃ with ⟨c₀, ⟨b₀, hb₀, hbv⟩, hc₀⟩
        rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image] at hb₀
        rcases hb₀ with ⟨θ, hθ, hb₀_eq⟩
        let r : Point2 := (1 - θ) • P.verts j + θ • P.verts (P.nextIdx j)
        have hr_open : r ∈ openSegment ℝ (P.verts j) (P.verts (P.nextIdx j)) := by
          rw [openSegment_eq_image]; exact ⟨θ, hθ, rfl⟩
        have hb₀_emb : b₀ = embedXZ r := by
          rw [← hb₀_eq]; dsimp only [r]
          rw [FullyParallelPolygon.robotEdge_a, FullyParallelPolygon.robotEdge_b,
            embedXZ_add, embedXZ_smul, embedXZ_smul]
        rcases P.edge_slice_push i j hjpar.1 hjpar.2 with ⟨s, hs, hpush⟩
        have hFmem : P.robotFace ∈ P.toRobot.faces := by
          rw [P.toRobot_faces]; exact Finset.mem_singleton_self _
        have htr : inner ℝ P.robotFace.normal eC.dir ≠ 0 :=
          hgp.edge_not_parallel_robotFace eC heC P.robotFace hFmem
        rcases hs with rfl | rfl
        · left; intro τ hτ
          have hb'_rel : b₀ + (τ * 1) • u₃ ∈ P.robotFace.relint := by
            rw [P.robotFace_relint, hb₀_emb, ← embedXZ_smul, ← embedXZ_add]
            exact ⟨r + (τ * 1) • ((P.edgeLen i)⁻¹ • P.edgeVec i), hpush r hr_open τ hτ, rfl⟩
          have hnf := not_free_of_faceRelint_hits_edge hFmem hb'_rel heC hc₀
            (by rw [← hbv]; abel : (b₀ + (τ * 1) • u₃) + (v - (τ * 1) • u₃) = c₀) htr
          have heq : v - (τ * 1) • u₃ = v₀ - (α + τ) • u₃ := by dsimp only [v]; module
          rwa [heq] at hnf
        · right; intro τ hτ
          have hb'_rel : b₀ + (τ * (-1)) • u₃ ∈ P.robotFace.relint := by
            rw [P.robotFace_relint, hb₀_emb, ← embedXZ_smul, ← embedXZ_add]
            exact ⟨r + (τ * (-1)) • ((P.edgeLen i)⁻¹ • P.edgeVec i), hpush r hr_open τ hτ, rfl⟩
          have hnf := not_free_of_faceRelint_hits_edge hFmem hb'_rel heC hc₀
            (by rw [← hbv]; abel : (b₀ + (τ * (-1)) • u₃) + (v - (τ * (-1)) • u₃) = c₀) htr
          have heq : v - (τ * (-1)) • u₃ = v₀ - (α - τ) • u₃ := by dsimp only [v]; module
          rwa [heq] at hnf

end SlidingAuxiliary

section Lemma10

/-- Per-quadruple 1D sliding bound for Lemma 10: for fixed parallel edges `e₁ = P.robotEdge i`,
`e₂ = P.robotEdge j` (`j = i ∨ j = P.oppIdx i`) and obstacle edges `eC₁, eC₂`, the set of free
triple-contact placements realizing both `(e₁, eC₁)` and `(e₂, eC₂)` plus some 3rd strict contact
is finite and has cardinality at most `2 * (⌊P.edgeLen i / P.minOppEdgeLen i⌋ + 1)` (and at most
`2` whenever `P.edgeLen i ≤ P.minOppEdgeLen i`). -/
private lemma card_parallel_edge_quadruple_le (P : FullyParallelPolygon) {scene : ObstacleScene}
    (hgp : InGeneralPosition P.toRobot scene)
    (i j : Fin (2 * P.halfSides)) (hjpar : j = i ∨ j = P.oppIdx i)
    (eC₁ eC₂ : ObstacleEdge) (heC₁ : eC₁ ∈ scene.allEdges) (heC₂ : eC₂ ∈ scene.allEdges) :
    let e₁ := P.robotEdge i
    let e₂ := P.robotEdge j
    let he₁ : e₁ ∈ P.toRobot.edges := (P.mem_toRobot_edges _).mpr ⟨i, rfl⟩
    let he₂ : e₂ ∈ P.toRobot.edges := (P.mem_toRobot_edges _).mpr ⟨j, rfl⟩
    let O₁ : GenericContactSpec P.toRobot scene := .edge e₁ he₁ eC₁ heC₁
    let O₂ : GenericContactSpec P.toRobot scene := .edge e₂ he₂ eC₂ heC₂
    let S : Set Point3 :=
      {v | IsFreePlacement P.toRobot.body scene v ∧
        ∃ O₃ : GenericContactSpec P.toRobot scene,
          O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
          RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧ RealizesStrictContact O₃ v}
    S.Finite ∧
    S.ncard ≤ (if P.edgeLen i ≤ P.minOppEdgeLen i then 2
      else 2 * (Nat.floor (P.edgeLen i / P.minOppEdgeLen i) + 1)) := by
  intro e₁ e₂ he₁ he₂ O₁ O₂ S
  by_cases hCeq : eC₁ = eC₂
  · have hemp : S = ∅ := by
      ext v; simp only [mem_empty_iff_false, iff_false]
      rintro ⟨_, O₃, h12, _, _, hO₁, hO₂, _⟩
      subst hCeq
      rcases hjpar with rfl | rfl
      · exact h12 rfl
      · have hne_e : e₁ ≠ e₂ := by
          intro h
          have ha := congrArg RobotEdge.a h
          have hveq : P.verts i = P.verts (P.oppIdx i) := embedXZ_injective ha
          have hji : P.oppIdx i ≠ i := by
            intro h; have := congrArg Fin.val h; simp only [FullyParallelPolygon.oppIdx_eq] at this
            have hk := P.hk; have hi := i.isLt
            by_cases hlt : i.val + P.halfSides < 2 * P.halfSides
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · rw [show i.val + P.halfSides =
                  (i.val + P.halfSides - 2 * P.halfSides) + 2 * P.halfSides by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
          have hdet := P.strictLeftOfEdge i (P.oppIdx i) hji (by
            have hk := P.hk; have hi := i.isLt; simp only [FullyParallelPolygon.oppIdx_eq]
            by_cases h1 : i.val + P.halfSides < 2 * P.halfSides <;>
              by_cases h2 : i.val + 1 < 2 * P.halfSides
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
            · rw [Nat.mod_eq_of_lt h1, show i.val + 1 = 2 * P.halfSides by omega, Nat.mod_self]
              omega
            · rw [show i.val + P.halfSides =
                  (i.val + P.halfSides - 2 * P.halfSides) + 2 * P.halfSides by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2]; omega
            · rw [show i.val + P.halfSides =
                  (i.val + P.halfSides - 2 * P.halfSides) + 2 * P.halfSides by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                show i.val + 1 = 2 * P.halfSides by omega, Nat.mod_self]; omega)
          rw [← hveq, sub_self] at hdet; simp [det2_eq_coords] at hdet
        have hpar3 : AreParallel3 e₁.dir e₂.dir :=
          (P.robotEdge_parallel_iff i (P.oppIdx i)).mpr (Or.inr rfl)
        have hdet_ne := hgp.parallel_edges_not_same_obstacle_edge e₁ he₁ e₂ he₂ hne_e hpar3
          eC₁ heC₁
        rcases hO₁ with ⟨c₁, ⟨b₁, hb₁, hbv₁⟩, hc₁⟩
        rcases hO₂ with ⟨c₂, ⟨b₂, hb₂, hbv₂⟩, hc₂⟩
        rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hb₁ hb₂
        rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc₁ hc₂
        rcases hb₁ with ⟨t₁, _, rfl⟩; rcases hb₂ with ⟨t₂, _, rfl⟩
        rcases hc₁ with ⟨s₁, _, rfl⟩; rcases hc₂ with ⟨s₂, _, rfl⟩
        rcases P.edgeVec_oppIdx i with ⟨c0, _, hEq⟩
        have he2_dir : e₂.dir = (-c0) • e₁.dir := by
          dsimp only [e₁, e₂]; rw [P.robotEdge_dir, P.robotEdge_dir, hEq, embedXZ_smul]
        have hdiff : e₂.a - e₁.a = (t₁ + t₂ * c0) • e₁.dir + (s₂ - s₁) • eC₁.dir := by
          have hsub : (e₂.a + t₂ • e₂.dir) - (e₁.a + t₁ • e₁.dir) =
              (eC₁.a + s₂ • eC₁.dir) - (eC₁.a + s₁ • eC₁.dir) := by
            have h1 : (e₁.a + t₁ • e₁.dir) + v = eC₁.a + s₁ • eC₁.dir := hbv₁
            have h2 : (e₂.a + t₂ • e₂.dir) + v = eC₁.a + s₂ • eC₁.dir := hbv₂
            calc (e₂.a + t₂ • e₂.dir) - (e₁.a + t₁ • e₁.dir)
                = ((e₂.a + t₂ • e₂.dir) + v) - ((e₁.a + t₁ • e₁.dir) + v) := by abel
              _ = (eC₁.a + s₂ • eC₁.dir) - (eC₁.a + s₁ • eC₁.dir) := by rw [h1, h2]
          rw [he2_dir, smul_smul] at hsub
          have h3 : e₂.a - e₁.a = ((e₂.a + (t₂ * -c0) • e₁.dir) - (e₁.a + t₁ • e₁.dir)) +
              (t₁ + t₂ * c0) • e₁.dir := by module
          rw [h3, hsub]; module
        apply hdet_ne
        rw [hdiff]
        change inner ℝ (cross3 ((t₁ + t₂ * c0) • e₁.dir + (s₂ - s₁) • eC₁.dir) e₁.dir) eC₁.dir = 0
        simp only [cross3_zero, cross3_one, cross3_two, inner_point3, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
    rw [hemp]; simp
  · have hdet_ne : det3 eC₁.dir eC₂.dir e₁.dir ≠ 0 :=
      hgp.edge_proj_nonparallel e₁ he₁ eC₁ heC₁ eC₂ heC₂ hCeq
    let u₂ : Point2 := (P.edgeLen i)⁻¹ • P.edgeVec i
    let u₃ : Point3 := embedXZ u₂
    have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
    have he1_u3 : e₁.dir = P.edgeLen i • u₃ := by
      dsimp only [e₁, u₃, u₂]
      rw [P.robotEdge_dir i, embedXZ_smul, smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
    have hdet_u3 : det3 eC₁.dir eC₂.dir u₃ ≠ 0 := by
      have : det3 eC₁.dir eC₂.dir e₁.dir = P.edgeLen i * det3 eC₁.dir eC₂.dir u₃ := by
        rw [he1_u3, det3_eq_inner, inner_smul_right]; rfl
      intro h0; rw [h0, mul_zero] at this; exact hdet_ne this
    let nW : Point3 := cross3 eC₂.dir u₃
    have h_inner_eC1 : inner ℝ nW eC₁.dir ≠ 0 := by
      have heq : inner ℝ nW eC₁.dir = det3 eC₁.dir eC₂.dir u₃ := by
        dsimp only [nW]
        rw [det3_eq_coords]
        simp only [cross3_zero, cross3_one, cross3_two, inner_point3]; ring
      rw [heq]; exact hdet_u3
    let s₁_val : ℝ := inner ℝ nW ((eC₂.a - eC₁.a) - (e₂.a - e₁.a)) / inner ℝ nW eC₁.dir
    let v₀ : Point3 := (eC₁.a + s₁_val • eC₁.dir) - e₁.a
    let γ : ℝ → Point3 := fun α => v₀ - α • u₃
    have hu3_ne : u₃ ≠ 0 := by
      intro h; have h2 := embedXZ_injective (h.trans embedXZ_zero.symm)
      exact P.edgeVec_ne_zero i ((smul_eq_zero.mp h2).resolve_left (inv_ne_zero hlen_pos.ne'))
    have hγ_inj : Function.Injective γ := fun α₁ α₂ h => by
      have h1 : (α₂ - α₁) • u₃ = 0 := by
        have hsub : (v₀ - α₁ • u₃) - (v₀ - α₂ • u₃) = 0 := sub_eq_zero.mpr h
        have h2 : (v₀ - α₁ • u₃) - (v₀ - α₂ • u₃) = (α₂ - α₁) • u₃ := by module
        rwa [h2] at hsub
      exact (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hu3_ne)).symm
    have hS_on_γ : ∀ v ∈ S, ∃ α ∈ Ioo 0 (P.edgeLen i), γ α = v := by
      intro v hv
      rcases hv.2 with ⟨_, _, _, _, hO₁, hO₂, _⟩
      rcases hO₁ with ⟨c₁, ⟨b₁, hb₁, hbv₁⟩, hc₁⟩
      rcases hO₂ with ⟨c₂, ⟨b₂, hb₂, hbv₂⟩, hc₂⟩
      rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hb₁ hb₂
      rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc₁ hc₂
      rcases hb₁ with ⟨t₁, ht₁, rfl⟩; rcases hb₂ with ⟨t₂, ht₂, rfl⟩
      rcases hc₁ with ⟨s₁, _, rfl⟩; rcases hc₂ with ⟨s₂, _, rfl⟩
      have he2_u3 : ∃ μ : ℝ, e₂.dir = μ • u₃ := by
        rcases hjpar with hj1 | hj2
        · refine ⟨P.edgeLen i, ?_⟩; dsimp only [e₂]; rw [hj1]; exact he1_u3
        · rcases P.edgeVec_oppIdx i with ⟨c0, _, hEq⟩
          refine ⟨-c0 * P.edgeLen i, ?_⟩
          dsimp only [e₂, u₃, u₂]
          rw [hj2, P.robotEdge_dir, hEq, embedXZ_smul, embedXZ_smul, smul_smul]
          congr 2; field_simp [hlen_pos.ne']
      rcases he2_u3 with ⟨μ, hμ⟩
      have hdiff : s₁ • eC₁.dir = (eC₂.a - eC₁.a) - (e₂.a - e₁.a) + s₂ • eC₂.dir +
          (t₁ * P.edgeLen i - t₂ * μ) • u₃ := by
        have h1 : (e₁.a + t₁ • e₁.dir) + v = eC₁.a + s₁ • eC₁.dir := hbv₁
        have h2 : (e₂.a + t₂ • e₂.dir) + v = eC₂.a + s₂ • eC₂.dir := hbv₂
        have hsub : (eC₂.a + s₂ • eC₂.dir) - (eC₁.a + s₁ • eC₁.dir) =
            (e₂.a + t₂ • e₂.dir) - (e₁.a + t₁ • e₁.dir) := by
          rw [← h1, ← h2]; abel
        rw [he1_u3, hμ, smul_smul, smul_smul] at hsub
        rw [← sub_eq_zero] at hsub ⊢
        calc s₁ • eC₁.dir -
              ((eC₂.a - eC₁.a) - (e₂.a - e₁.a) + s₂ • eC₂.dir + (t₁ * P.edgeLen i - t₂ * μ) • u₃)
            = -((eC₂.a + s₂ • eC₂.dir) - (eC₁.a + s₁ • eC₁.dir) -
                ((e₂.a + (t₂ * μ) • u₃) - (e₁.a + (t₁ * P.edgeLen i) • u₃))) := by module
          _ = 0 := by rw [hsub, neg_zero]
      have hs1_eq : s₁ = s₁_val := by
        have h_in := congrArg (inner ℝ nW) hdiff
        have hn1 : inner ℝ nW eC₂.dir = 0 := inner_cross3_left eC₂.dir u₃
        have hn2 : inner ℝ nW u₃ = 0 := inner_cross3_right eC₂.dir u₃
        simp only [inner_add_right, inner_smul_right, hn1, hn2, mul_zero, add_zero] at h_in
        dsimp only [s₁_val]
        rw [← h_in, mul_div_cancel_right₀ _ h_inner_eC1]
      refine ⟨t₁ * P.edgeLen i, ⟨mul_pos ht₁.1 hlen_pos, by nlinarith [ht₁.2, hlen_pos]⟩, ?_⟩
      have h1 : (e₁.a + (t₁ * P.edgeLen i) • u₃) + v = eC₁.a + s₁_val • eC₁.dir := by
        rw [← hs1_eq, ← smul_smul, ← he1_u3]; exact hbv₁
      dsimp only [γ, v₀]
      rw [← h1]; abel
    let T : Set ℝ := γ ⁻¹' S
    have hTsub : T ⊆ Ioo 0 (P.edgeLen i) := fun α hα => by
      rcases hS_on_γ (γ α) hα with ⟨α', hα', heq⟩
      exact hγ_inj heq ▸ hα'
    have hS_eq : S = γ '' T := by
      ext v; constructor
      · intro hv
        rcases hS_on_γ v hv with ⟨α, _, rfl⟩
        exact ⟨α, hv, rfl⟩
      · rintro ⟨α, hα, rfl⟩; exact hα
    have hblock : ∀ α ∈ T,
        Disjoint T (Ioo α (α + P.minOppEdgeLen i)) ∨
        Disjoint T (Ioo (α - P.minOppEdgeLen i) α) := by
      intro α hα
      rcases hα.2 with ⟨O₃, h12, h13, h23, hO₁, hO₂, hO₃⟩
      have h1p := preserves_strict_along_u3 P i hO₁ (Or.inr ⟨i, eC₁, heC₁, Or.inl rfl, rfl⟩)
      have h2p := preserves_strict_along_u3 P i hO₂ (Or.inr ⟨j, eC₂, heC₂, hjpar, rfl⟩)
      rcases third_contact_blocks_slide P hgp i h12 h13 h23 h1p h2p hO₃ with hpos | hneg
      · left
        rw [Set.disjoint_left]
        intro β hβ hβI
        exact hpos (β - α) ⟨sub_pos.mpr hβI.1, by linarith [hβI.2]⟩
          (by simpa [γ, add_sub_cancel] using hβ.1)
      · right
        rw [Set.disjoint_left]
        intro β hβ hβI
        exact hneg (α - β) ⟨sub_pos.mpr hβI.2, by linarith [hβI.1]⟩
          (by simpa [γ, sub_sub_cancel] using hβ.1)
    rw [hS_eq, Set.ncard_image_of_injective T hγ_inj]
    split_ifs with hle
    · have h2 := card_sliding_legal_le_two (a := 0) (b := P.edgeLen i) (d := P.minOppEdgeLen i)
        (by linarith) hTsub hblock
      exact ⟨h2.1.image γ, h2.2⟩
    · have hgen := card_sliding_legal_le (a := 0) (b := P.edgeLen i) (D := P.edgeLen i)
        (d := P.minOppEdgeLen i) (P.minOppEdgeLen_pos i) (by linarith)
        (hTsub.trans Ioo_subset_Icc_self) hblock
      exact ⟨hgen.1.image γ, hgen.2⟩

/-- **Lemma 10** (`\label{lem_parallel_edge_contacts}`, `main.tex:298–304`):
For any fully-parallel convex polygon `P` and obstacle scene `scene` in general position, the set
of triple contacts involving two same or parallel edges of `P` is finite and has size at most
`2 * P.slideRatioSum * scene.edgeCount ^ 2` (`O_P(|E|²)`, hence `O_P(n²)`). -/
theorem card_fullyParallel_parallel_edge_contacts (P : FullyParallelPolygon) (scene : ObstacleScene)
    (hgp : InGeneralPosition P.toRobot scene) :
    (ParallelEdgeTripleContacts P.toRobot scene).Finite ∧
    (ParallelEdgeTripleContacts P.toRobot scene).ncard ≤
      2 * P.slideRatioSum * scene.edgeCount ^ 2 := by
  classical
  have hEfin := scene.finite_allEdges
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  have hEcard : Efin.card = scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
  let idxSet : Finset (Fin (2 * P.halfSides) × Bool × ObstacleEdge × ObstacleEdge) :=
    Finset.univ ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Efin ×ˢ Efin))
  let Fset : (Fin (2 * P.halfSides) × Bool × ObstacleEdge × ObstacleEdge) → Set Point3 :=
    fun q =>
      if h1 : q.2.2.1 ∈ scene.allEdges then
        if h2 : q.2.2.2 ∈ scene.allEdges then
          let i := q.1
          let j := if q.2.1 then i else P.oppIdx i
          let O₁ : GenericContactSpec P.toRobot scene :=
            .edge (P.robotEdge i) ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩) q.2.2.1 h1
          let O₂ : GenericContactSpec P.toRobot scene :=
            .edge (P.robotEdge j) ((P.mem_toRobot_edges _).mpr ⟨j, rfl⟩) q.2.2.2 h2
          {v | IsFreePlacement P.toRobot.body scene v ∧
            ∃ O₃ : GenericContactSpec P.toRobot scene,
              O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
              RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
              RealizesStrictContact O₃ v}
        else ∅
      else ∅
  have hcov : ParallelEdgeTripleContacts P.toRobot scene ⊆ ⋃ q ∈ (idxSet : Set _), Fset q := by
    rintro v ⟨hfree, O₁, O₂, O₃, h12, h13, h23, r1, r2, r3,
      e₁, he₁, eC₁, heC₁, e₂, he₂, eC₂, heC₂, rfl, rfl, hpar⟩
    rcases (P.mem_toRobot_edges e₁).mp he₁ with ⟨i, rfl⟩
    rcases (P.mem_toRobot_edges e₂).mp he₂ with ⟨j, rfl⟩
    have hjpar : j = i ∨ j = P.oppIdx i := (P.robotEdge_parallel_iff i j).mp hpar
    have hmem1 : eC₁ ∈ Efin := hEfin.mem_toFinset.mpr heC₁
    have hmem2 : eC₂ ∈ Efin := hEfin.mem_toFinset.mpr heC₂
    rcases hjpar with hj1 | hj2
    · refine Set.mem_iUnion₂.mpr ⟨(i, true, eC₁, eC₂),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hmem1, hmem2⟩⟩⟩), ?_⟩
      simp only [Fset, heC₁, heC₂, ↓reduceDIte, ↓reduceIte, mem_ofPred_eq]
      subst hj1; exact ⟨hfree, O₃, h12, h13, h23, r1, r2, r3⟩
    · refine Set.mem_iUnion₂.mpr ⟨(i, false, eC₁, eC₂),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hmem1, hmem2⟩⟩⟩), ?_⟩
      simp only [Fset, heC₁, heC₂, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq]
      subst hj2; exact ⟨hfree, O₃, h12, h13, h23, r1, r2, r3⟩
  have hper : ∀ q ∈ idxSet, (Fset q).Finite ∧
      (Fset q).ncard ≤ 2 * (Nat.floor (P.edgeLen q.1 / P.minOppEdgeLen q.1) + 1) := by
    intro q hq
    have h1 : q.2.2.1 ∈ scene.allEdges :=
      hEfin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hq).2).2).1
    have h2 : q.2.2.2 ∈ scene.allEdges :=
      hEfin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hq).2).2).2
    have hquad := card_parallel_edge_quadruple_le P hgp q.1 (if q.2.1 then q.1 else P.oppIdx q.1)
      (by cases q.2.1 <;> simp) q.2.2.1 q.2.2.2 h1 h2
    simp only [Fset, h1, h2, ↓reduceDIte]
    refine ⟨hquad.1, hquad.2.trans ?_⟩
    split_ifs
    · omega
    · exact le_rfl
  have hU := ncard_biUnion_sum_le idxSet Fset (fun q hq => (hper q hq).1)
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans (hU.2.trans ?_)⟩
  calc ∑ q ∈ idxSet, (Fset q).ncard
      ≤ ∑ q ∈ idxSet, (2 * (Nat.floor (P.edgeLen q.1 / P.minOppEdgeLen q.1) + 1)) :=
        Finset.sum_le_sum fun q hq => (hper q hq).2
    _ = ∑ i : Fin (2 * P.halfSides),
          ∑ _b : Bool, ∑ _p ∈ Efin ×ˢ Efin,
            (2 * (Nat.floor (P.edgeLen i / P.minOppEdgeLen i) + 1)) := by
        dsimp only [idxSet]
        rw [Finset.sum_product, Finset.sum_congr rfl fun i _ => by rw [Finset.sum_product]]
    _ = ∑ i : Fin (2 * P.halfSides),
          2 * (Efin.card * Efin.card) *
            (2 * (Nat.floor (P.edgeLen i / P.minOppEdgeLen i) + 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          smul_eq_mul]
        ring
    _ = 2 * P.slideRatioSum * scene.edgeCount ^ 2 := by
        rw [← Finset.mul_sum, hEcard, sq]; dsimp only [FullyParallelPolygon.slideRatioSum]; ring

/-- Sharper **Lemma 10** bound for the canonical unit square (`≤ 2` placements per parallel-edge
quadruple, `main.tex:298–304`): at most `16 * scene.edgeCount ^ 2` placements. -/
theorem card_unitSquare_parallel_edge_contacts (scene : ObstacleScene)
    (hgp : InGeneralPosition FullyParallelPolygon.unitSquareRobot scene) :
    (ParallelEdgeTripleContacts FullyParallelPolygon.unitSquareRobot scene).Finite ∧
    (ParallelEdgeTripleContacts FullyParallelPolygon.unitSquareRobot scene).ncard ≤
      16 * scene.edgeCount ^ 2 := by
  classical
  let P := FullyParallelPolygon.unitSquarePolygon
  have hEfin := scene.finite_allEdges
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  have hEcard : Efin.card = scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
  have hlen1 : ∀ i : Fin (2 * P.halfSides), P.edgeLen i = 1 :=
    FullyParallelPolygon.unitSquarePolygon_edgeLen
  have hmin1 : ∀ i : Fin (2 * P.halfSides), P.edgeLen i ≤ P.minOppEdgeLen i := fun i => by
    simp [FullyParallelPolygon.minOppEdgeLen_eq_min, hlen1]
  let idxSet : Finset (Fin (2 * P.halfSides) × Bool × ObstacleEdge × ObstacleEdge) :=
    Finset.univ ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Efin ×ˢ Efin))
  let Fset : (Fin (2 * P.halfSides) × Bool × ObstacleEdge × ObstacleEdge) →
      Set Point3 := fun q =>
    if h1 : q.2.2.1 ∈ scene.allEdges then
      if h2 : q.2.2.2 ∈ scene.allEdges then
        let i := q.1
        let j := if q.2.1 then i else P.oppIdx i
        let O₁ : GenericContactSpec P.toRobot scene :=
          .edge (P.robotEdge i) ((P.mem_toRobot_edges _).mpr ⟨i, rfl⟩) q.2.2.1 h1
        let O₂ : GenericContactSpec P.toRobot scene :=
          .edge (P.robotEdge j) ((P.mem_toRobot_edges _).mpr ⟨j, rfl⟩) q.2.2.2 h2
        {v | IsFreePlacement P.toRobot.body scene v ∧
          ∃ O₃ : GenericContactSpec P.toRobot scene,
            O₁ ≠ O₂ ∧ O₁ ≠ O₃ ∧ O₂ ≠ O₃ ∧
            RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧ RealizesStrictContact O₃ v}
      else ∅
    else ∅
  have hcov : ParallelEdgeTripleContacts P.toRobot scene ⊆ ⋃ q ∈ (idxSet : Set _), Fset q := by
    rintro v ⟨hfree, O₁, O₂, O₃, h12, h13, h23, r1, r2, r3,
      e₁, he₁, eC₁, heC₁, e₂, he₂, eC₂, heC₂, rfl, rfl, hpar⟩
    rcases (P.mem_toRobot_edges e₁).mp he₁ with ⟨i, rfl⟩
    rcases (P.mem_toRobot_edges e₂).mp he₂ with ⟨j, rfl⟩
    have hjpar := (P.robotEdge_parallel_iff i j).mp hpar
    have hmem1 : eC₁ ∈ Efin := hEfin.mem_toFinset.mpr heC₁
    have hmem2 : eC₂ ∈ Efin := hEfin.mem_toFinset.mpr heC₂
    rcases hjpar with hj1 | hj2
    · refine Set.mem_iUnion₂.mpr ⟨(i, true, eC₁, eC₂),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hmem1, hmem2⟩⟩⟩), ?_⟩
      simp only [Fset, heC₁, heC₂, ↓reduceDIte, ↓reduceIte, mem_ofPred_eq]
      subst hj1; exact ⟨hfree, O₃, h12, h13, h23, r1, r2, r3⟩
    · refine Set.mem_iUnion₂.mpr ⟨(i, false, eC₁, eC₂),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hmem1, hmem2⟩⟩⟩), ?_⟩
      simp only [Fset, heC₁, heC₂, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq]
      subst hj2; exact ⟨hfree, O₃, h12, h13, h23, r1, r2, r3⟩
  have hper : ∀ q ∈ idxSet, (Fset q).Finite ∧ (Fset q).ncard ≤ 2 := by
    intro q hq
    have h1 : q.2.2.1 ∈ scene.allEdges :=
      hEfin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hq).2).2).1
    have h2 : q.2.2.2 ∈ scene.allEdges :=
      hEfin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hq).2).2).2
    have hquad := card_parallel_edge_quadruple_le P hgp q.1
      (if q.2.1 then q.1 else P.oppIdx q.1) (by cases q.2.1 <;> simp)
      q.2.2.1 q.2.2.2 h1 h2
    simp only [Fset, h1, h2, ↓reduceDIte, hmin1 q.1, ↓reduceIte] at hquad ⊢
    exact hquad
  have hU := ncard_biUnion_const_le idxSet Fset 2 (fun q hq => (hper q hq).1)
    (fun q hq => (hper q hq).2)
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans (hU.2.trans ?_)⟩
  have hcard : idxSet.card = 8 * scene.edgeCount ^ 2 := by
    dsimp only [idxSet]
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool, hEcard]
    simp only [P, FullyParallelPolygon.unitSquarePolygon_halfSides]
    ring
  rw [hcard]; omega

end Lemma10

end

end Papers.arxiv_2510_22386
