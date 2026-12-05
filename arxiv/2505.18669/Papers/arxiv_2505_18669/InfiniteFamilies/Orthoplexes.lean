module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference
public import Papers.arxiv_2505_18669.OptimalRatio

import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2505_18669.InfiniteFamilies.Cubes
import Papers.arxiv_2505_18669.InfiniteFamilies.Helpers
import TauCeti.Analysis.Convex.Exposed

/-!
# Regular $n$-Orthoplexes ($n \ge 1$) and Tables 2–4 Optimal GCG Ratios

Formalization of the regular $n$-orthoplex (cross-polytope)
`ConvexBody.euclideanUnitCrosspolytope n = {y | ∑ i, |y i| ≤ 1}` in `EuclideanSpace ℝ (Fin n)`:
ball containment, full-dimensionality, regularity via polar duality with `Convex.symmUnitCube n`,
convex-hull and extreme-point characterizations for $n \ge 1$, edge classification ($n = 1$ and
$n \ge 2$), edge length and parallel diameter ($2$ for $n = 1$, $\sqrt{2}$ for $n \ge 2$), unique
optimal ratio $r_{\mathrm{opt}} = 1/2$ for all $n \ge 1$ via ball separation, and Tables 2–4
specializations (octahedron, 16-cell, 5-orthoplex).

## Main declarations

- `euclideanUnitCrosspolytope_subset_closedBall`, `isFullDimensional_euclideanUnitCrosspolytope`,
  `isRegularPolytope_euclideanUnitCrosspolytope`, `isPolytope_euclideanUnitCrosspolytope`,
  `euclideanUnitCrosspolytope_eq_convexHull`, `extremePoints_euclideanUnitCrosspolytope`,
  `isEdge_euclideanUnitCrosspolytope_one_iff`, `isEdge_euclideanUnitCrosspolytope_iff`,
  `edgeLength_euclideanUnitCrosspolytope_one`, `deltaParallel_euclideanUnitCrosspolytope_one`,
  `edgeLength_euclideanUnitCrosspolytope`, `deltaParallel_euclideanUnitCrosspolytope`,
  `isOptimalRatio_euclideanUnitCrosspolytope`.
- **Tables 2–4 specializations**: `isOptimalRatio_octahedron`, `isOptimalRatio_sixteenCell`,
  `isOptimalRatio_fiveOrthoplex`.

## Source correspondence

Corresponds to `main.tex`, Section 5, Tables 2–4 (lines 483, 501,
518).
-/

public section

open Set TopologicalSpace Metric
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2505_18669

section RegularOrthoplex

private noncomputable abbrev orthoplexSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n)))

private lemma mem_orthoplexSet_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ orthoplexSet n ↔ ∑ i : Fin n, |y i| ≤ 1 := by
  rw [SetLike.mem_coe, ConvexBody.mem_euclideanUnitCrosspolytope]

/-- The unit $n$-orthoplex `ConvexBody.euclideanUnitCrosspolytope n` is contained in the closed unit
ball around `0`. -/
theorem euclideanUnitCrosspolytope_subset_closedBall (n : ℕ) :
    (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.closedBall 0 1 := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsum : ∑ i : Fin n, |y i| ≤ 1 := ConvexBody.mem_euclideanUnitCrosspolytope.mp hy
  have hcoord : ∀ i : Fin n, |y i| ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i)).trans hsum
  have hsq : ‖y‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖y i‖ ^ 2
        = ∑ i : Fin n, |y i| * |y i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.norm_eq_abs, sq]
      _ ≤ ∑ i : Fin n, 1 * |y i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg (y i))
      _ = ∑ i : Fin n, |y i| := by simp
      _ ≤ 1 := hsum
  nlinarith [norm_nonneg y]

/-- `ConvexBody.euclideanUnitCrosspolytope n` is full-dimensional in `EuclideanSpace ℝ (Fin n)`. -/
theorem isFullDimensional_euclideanUnitCrosspolytope (n : ℕ) :
    Convex.IsFullDimensional
      (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) :=
  (ConvexBody.euclideanUnitCrosspolytope n).convex.interior_nonempty_iff_affineSpan_eq_top.mp
    ⟨0, ConvexBody.zero_mem_interior_euclideanUnitCrosspolytope n⟩

private lemma symmUnitCube_eq_coe_euclideanUnitCube (n : ℕ) :
    Convex.symmUnitCube n = (ConvexBody.euclideanUnitCube n : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  rw [Convex.mem_symmUnitCube_iff, SetLike.mem_coe, ConvexBody.mem_euclideanUnitCube]

private lemma coe_euclideanUnitCrosspolytope_eq_polar_symmUnitCube (n : ℕ) :
    (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      InnerProductSpace.oneSidedPolar (Convex.symmUnitCube n) := by
  have hpol := congrArg
    (fun K : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦ (K : Set (EuclideanSpace ℝ (Fin n))))
    (ConvexBody.polarBody_euclideanUnitCube n)
  rw [ConvexBody.coe_polarBody, ← symmUnitCube_eq_coe_euclideanUnitCube n] at hpol
  exact hpol.symm

/-- For every `n : ℕ`, `ConvexBody.euclideanUnitCrosspolytope n` is a regular polytope, obtained via
polar duality from `Convex.symmUnitCube n`. -/
theorem isRegularPolytope_euclideanUnitCrosspolytope (n : ℕ) :
    Convex.IsRegularPolytope
      (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [coe_euclideanUnitCrosspolytope_eq_polar_symmUnitCube n]
  have hcent : Convex.HasCentroidAtOrigin (Convex.symmUnitCube n) := by
    rw [symmUnitCube_eq_euclideanBox, Convex.hasCentroidAtOrigin_euclideanBox_iff]
    exact ⟨fun _ ↦ by norm_num, funext fun _ ↦ by simp⟩
  exact (Convex.polarDual_isRegularPolytope_and_bidual_combinatoriallyEquivalent
    (Convex.symmUnitCube n) (isRegularPolytope_symmUnitCube n)
    (Convex.isFullDimensional_symmUnitCube n) hcent).1

/-- For every `n : ℕ`, `ConvexBody.euclideanUnitCrosspolytope n` is a convex polytope. -/
theorem isPolytope_euclideanUnitCrosspolytope (n : ℕ) :
    Convex.IsPolytope
      (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) :=
  (isRegularPolytope_euclideanUnitCrosspolytope n).1

private lemma single_mem_orthoplexSet {n : ℕ} (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ∈ orthoplexSet n := by
  rw [mem_orthoplexSet_iff]
  have hsum : ∑ j : Fin n, |(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j| =
      1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  exact hsum.le

private lemma neg_single_mem_orthoplexSet {n : ℕ} (i : Fin n) :
    -EuclideanSpace.single i (1 : ℝ) ∈ orthoplexSet n := by
  rw [mem_orthoplexSet_iff]
  simpa using mem_orthoplexSet_iff.mp (single_mem_orthoplexSet i)

/-- For `1 ≤ n`, `ConvexBody.euclideanUnitCrosspolytope n` equals the convex hull of the `2 * n`
signed coordinate unit vectors `± EuclideanSpace.single i 1`. -/
theorem euclideanUnitCrosspolytope_eq_convexHull {n : ℕ} (hn : 1 ≤ n) :
    (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      convexHull ℝ
        {x : EuclideanSpace ℝ (Fin n) |
          ∃ i : Fin n, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1} := by
  let V : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∃ i : Fin n, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1}
  change orthoplexSet n = convexHull ℝ V
  refine Subset.antisymm ?_ (convexHull_min ?_ (ConvexBody.euclideanUnitCrosspolytope n).convex)
  · intro y hy
    rw [mem_orthoplexSet_iff] at hy
    let i₀ : Fin n := ⟨0, hn⟩
    let S : ℝ := ∑ i : Fin n, |y i|
    let r : ℝ := (1 - S) / 2
    have hr_nn : 0 ≤ r := by dsimp [r, S]; linarith
    let a : Fin n → ℝ := fun i ↦ max (y i) 0 + if i = i₀ then r else 0
    let b : Fin n → ℝ := fun i ↦ max (-y i) 0 + if i = i₀ then r else 0
    have ha_nn (i : Fin n) : 0 ≤ a i := by
      dsimp [a]; split_ifs <;> linarith [le_max_right (y i) 0]
    have hb_nn (i : Fin n) : 0 ≤ b i := by
      dsimp [b]; split_ifs <;> linarith [le_max_right (-y i) 0]
    have hab_sub (i : Fin n) : a i - b i = y i := by
      dsimp [a, b]
      rcases le_total 0 (y i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hab_add (i : Fin n) : a i + b i = |y i| + if i = i₀ then 2 * r else 0 := by
      dsimp [a, b]
      rcases le_total 0 (y i) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; split_ifs <;> ring
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; split_ifs <;> ring
    have hsum_w : (∑ i : Fin n, a i) + ∑ i : Fin n, b i = 1 := by
      calc (∑ i : Fin n, a i) + ∑ i : Fin n, b i
          = ∑ i : Fin n, (a i + b i) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin n, (|y i| + if i = i₀ then 2 * r else 0) :=
            Finset.sum_congr rfl fun i _ ↦ hab_add i
        _ = (∑ i : Fin n, |y i|) + ∑ i : Fin n, (if i = i₀ then 2 * r else 0) :=
            Finset.sum_add_distrib
        _ = S + 2 * r := by simp [S]
        _ = 1 := by dsimp [r]; ring
    have hy_sum :
        ∑ i : Fin n, (a i • EuclideanSpace.single i (1 : ℝ) +
          b i • (-EuclideanSpace.single i (1 : ℝ))) = y := by
      ext j
      have hterm (i : Fin n) :
          (a i • EuclideanSpace.single i (1 : ℝ) +
            b i • (-EuclideanSpace.single i (1 : ℝ))) j = if i = j then y i else 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, PiLp.single_apply]
        by_cases hij : j = i
        · subst hij; simp only [↓reduceIte, mul_one, mul_neg, ← sub_eq_add_neg, hab_sub]
        · simp [hij, Ne.symm hij]
      have hsum_apply (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n)) :
          (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
      rw [hsum_apply]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let f : Fin n × Bool → EuclideanSpace ℝ (Fin n) := fun p ↦
      if p.2 then EuclideanSpace.single p.1 1 else -EuclideanSpace.single p.1 1
    let w : Fin n × Bool → ℝ := fun p ↦ if p.2 then a p.1 else b p.1
    have hw_nn : ∀ p ∈ (Finset.univ : Finset (Fin n × Bool)), 0 ≤ w p := fun p _ ↦ by
      cases hp : p.2 <;> simp [w, hp, ha_nn, hb_nn]
    have hw_sum : ∑ p ∈ (Finset.univ : Finset (Fin n × Bool)), w p = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ ↦ Fintype.sum_bool _]
      simpa [w, Finset.sum_add_distrib] using hsum_w
    have hf_mem : ∀ p ∈ (Finset.univ : Finset (Fin n × Bool)), f p ∈ V := fun p _ ↦ by
      refine ⟨p.1, ?_⟩
      cases hp : p.2 <;> [right; left] <;> simp [f, hp]
    have hmem := (convex_convexHull ℝ V).sum_mem hw_nn hw_sum
      fun p hp ↦ subset_convexHull ℝ V (hf_mem p hp)
    have hsum_vec : ∑ p : Fin n × Bool, w p • f p = y := by
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ ↦ Fintype.sum_bool _]
      simpa [w, f] using hy_sum
    rwa [hsum_vec] at hmem
  · rintro _ ⟨i, rfl | rfl⟩
    exacts [single_mem_orthoplexSet i, neg_single_mem_orthoplexSet i]

/-- For `1 ≤ n`, the extreme points of `ConvexBody.euclideanUnitCrosspolytope n` are precisely the
`2 * n` signed coordinate unit vectors `± EuclideanSpace.single i 1`. -/
theorem extremePoints_euclideanUnitCrosspolytope {n : ℕ} (hn : 1 ≤ n) :
    (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ =
      {x : EuclideanSpace ℝ (Fin n) |
        ∃ i : Fin n, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1} := by
  let V : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∃ i : Fin n, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1}
  refine Subset.antisymm ?_ ?_
  · rw [euclideanUnitCrosspolytope_eq_convexHull hn]
    exact extremePoints_convexHull_subset
  · have hext_basis (s : ℝ) (hs : s = 1 ∨ s = -1) (i : Fin n) :
        s • EuclideanSpace.single i (1 : ℝ) ∈ (orthoplexSet n).extremePoints ℝ := by
      have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hmem : s • EuclideanSpace.single i (1 : ℝ) ∈ orthoplexSet n := by
        rcases hs with rfl | rfl
        · simpa using single_mem_orthoplexSet i
        · simpa using neg_single_mem_orthoplexSet i
      refine mem_extremePoints.mpr ⟨hmem, fun y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
      rw [mem_orthoplexSet_iff] at hy₁ hy₂
      have hsum_le (y : EuclideanSpace ℝ (Fin n)) (hy : ∑ j : Fin n, |y j| ≤ 1) :
          |y i| ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i)).trans hy
      have hy₁i : -1 ≤ y₁ i ∧ y₁ i ≤ 1 := abs_le.mp (hsum_le y₁ hy₁)
      have hy₂i : -1 ≤ y₂ i ∧ y₂ i ≤ 1 := abs_le.mp (hsum_le y₂ hy₂)
      have hmix_i : a * y₁ i + b * y₂ i = s := by
        have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hmix
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] using h
      have hyi_eq : y₁ i = s ∧ y₂ i = s := by
        rcases hs with rfl | rfl
        · exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      have hcoord_eq (y : EuclideanSpace ℝ (Fin n)) (hy : ∑ j : Fin n, |y j| ≤ 1)
          (hyi : y i = s) : y = s • EuclideanSpace.single i (1 : ℝ) := by
        have hrest : ∑ j ∈ Finset.univ.erase i, |y j| = 0 := by
          have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun j ↦ |y j|)
            (Finset.mem_univ i)
          have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |y j| :=
            Finset.sum_nonneg fun j _ ↦ abs_nonneg (y j)
          rw [hyi, hs_abs] at hadd
          linarith
        have hzero : ∀ j : Fin n, j ≠ i → y j = 0 := fun j hji ↦ abs_eq_zero.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg (y k))).mp hrest j
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        ext j
        by_cases hji : j = i
        · subst hji; simp [hyi]
        · simp [hzero j hji, hji]
      exact ⟨hcoord_eq y₁ hy₁ hyi_eq.1, hcoord_eq y₂ hy₂ hyi_eq.2⟩
    rintro _ ⟨i, rfl | rfl⟩
    · simpa using hext_basis 1 (Or.inl rfl) i
    · simpa using hext_basis (-1) (Or.inr rfl) i

private lemma single_ne_neg_single {n : ℕ} (i j : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ≠ -EuclideanSpace.single j (1 : ℝ) := fun h ↦ by
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h
  by_cases hij : i = j
  · subst hij; simp at hi; norm_num at hi
  · simp [hij] at hi

/-- Edge classification in dimension `1`: for extreme points `u, v` of
`ConvexBody.euclideanUnitCrosspolytope 1`, `segment ℝ u v` is an edge if and only if `u ≠ v`. -/
theorem isEdge_euclideanUnitCrosspolytope_one_iff {u v : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ (ConvexBody.euclideanUnitCrosspolytope 1 :
      Set (EuclideanSpace ℝ (Fin 1))).extremePoints ℝ)
    (hv : v ∈ (ConvexBody.euclideanUnitCrosspolytope 1 :
      Set (EuclideanSpace ℝ (Fin 1))).extremePoints ℝ) :
    Convex.IsEdge
      (ConvexBody.euclideanUnitCrosspolytope 1 : Set (EuclideanSpace ℝ (Fin 1)))
      (segment ℝ u v) ↔ u ≠ v := by
  constructor
  · exact fun hedge ↦ ne_of_isEdge_segment hedge
  · intro huv
    rw [extremePoints_euclideanUnitCrosspolytope (by omega)] at hu hv
    have hseg : segment ℝ u v = orthoplexSet 1 := by
      have hpts : ({u, v} : Set (EuclideanSpace ℝ (Fin 1))) =
          {x | ∃ i : Fin 1, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1} := by
        ext x; simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, Fin.exists_fin_one]
        rcases hu with ⟨i, rfl | rfl⟩ <;> rcases hv with ⟨j, rfl | rfl⟩
        · exact False.elim (huv (by congr 1; exact Fin.eq_zero i |>.trans (Fin.eq_zero j).symm))
        · fin_cases i; fin_cases j; tauto
        · fin_cases i; fin_cases j; tauto
        · exact False.elim (huv (by congr 2; exact Fin.eq_zero i |>.trans (Fin.eq_zero j).symm))
      rw [← convexHull_pair, hpts, ← euclideanUnitCrosspolytope_eq_convexHull (by omega)]
    rw [Convex.isEdge_iff, Convex.isKFace_iff, hseg]
    refine ⟨Convex.isFace_self _, ⟨u, by rw [← hseg]; exact left_mem_segment ℝ u v⟩, ?_⟩
    rw [(isFullDimensional_euclideanUnitCrosspolytope 1).affineDim_eq, finrank_euclideanSpace_fin]

/-- Edge classification for `2 ≤ n`: for extreme points `u, v` of
`ConvexBody.euclideanUnitCrosspolytope n`, `segment ℝ u v` is an edge if and only if
`u ≠ v ∧ u ≠ -v`. -/
theorem isEdge_euclideanUnitCrosspolytope_iff {n : ℕ} (hn : 2 ≤ n)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (ConvexBody.euclideanUnitCrosspolytope n :
      Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ)
    (hv : v ∈ (ConvexBody.euclideanUnitCrosspolytope n :
      Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ) :
    Convex.IsEdge
      (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n)))
      (segment ℝ u v) ↔ u ≠ v ∧ u ≠ -v := by
  rw [extremePoints_euclideanUnitCrosspolytope (by omega)] at hu hv
  constructor
  · intro hedge
    refine ⟨ne_of_isEdge_segment hedge, fun hneg ↦ ?_⟩
    obtain ⟨i, hi⟩ := hu
    have hk_ex : ∃ k : Fin n, k ≠ i := by
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      by_cases h0 : i = i0
      · exact ⟨i1, fun h ↦ by have := congrArg Fin.val (h.trans h0); simp [i0, i1] at this⟩
      · exact ⟨i0, fun h ↦ h0 h.symm⟩
    obtain ⟨k, hki⟩ := hk_ex
    have huk : u k = 0 := by
      rcases hi with rfl | rfl <;> simp [hki]
    let w₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
    let w₂ : EuclideanSpace ℝ (Fin n) := -EuclideanSpace.single k 1
    have h0_seg : (0 : EuclideanSpace ℝ (Fin n)) ∈ segment ℝ u v := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hneg]; module
    have h0_open : (0 : EuclideanSpace ℝ (Fin n)) ∈ openSegment ℝ w₁ w₂ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp [w₁, w₂]; module
    have hext := ((isPolytope_euclideanUnitCrosspolytope n).isFace_iff_convex_and_isExtreme.mp
      hedge.1).2
    have hw₁_seg : w₁ ∈ segment ℝ u v :=
      hext.2 (single_mem_orthoplexSet k) (neg_single_mem_orthoplexSet k) h0_seg h0_open
    obtain ⟨a, b, -, -, -, hw₁_eq⟩ := hw₁_seg
    have hk_eq := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) hw₁_eq
    have hvk : v k = 0 := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) hneg
      rw [PiLp.neg_apply] at h; linarith
    simp [w₁, huk, hvk] at hk_eq
  · rintro ⟨huv, hu_neg_v⟩
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    have hij : i ≠ j := by
      rintro rfl
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact huv rfl
      · exact hu_neg_v (by simp)
      · exact hu_neg_v (by simp)
      · exact huv rfl
    let s₁ : ℝ := u i
    let s₂ : ℝ := v j
    have hs₁_sq : s₁ ^ 2 = 1 := by rcases hi with rfl | rfl <;> simp [s₁]
    have hs₂_sq : s₂ ^ 2 = 1 := by rcases hj with rfl | rfl <;> simp [s₂]
    have hs₁_abs : |s₁| = 1 := by rcases hi with rfl | rfl <;> simp [s₁]
    have hs₂_abs : |s₂| = 1 := by rcases hj with rfl | rfl <;> simp [s₂]
    have hu_vec : u = s₁ • EuclideanSpace.single i 1 := by
      rcases hi with rfl | rfl <;> simp [s₁]
    have hv_vec : v = s₂ • EuclideanSpace.single j 1 := by
      rcases hj with rfl | rfl <;> simp [s₂]
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ (u + v)
    have hsingle (k : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
        ⟪EuclideanSpace.single k (1 : ℝ), y⟫ = y k := by
      rw [PiLp.inner_apply, Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [hmk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have hf_eval (x : EuclideanSpace ℝ (Fin n)) : f x = s₁ * x i + s₂ * x j := by
      dsimp only [f]
      rw [innerSL_apply_apply, hu_vec, hv_vec, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hsingle i x, hsingle j x]
    have hP_le : ∀ x ∈ orthoplexSet n, f x ≤ 1 := fun x hx ↦ by
      rw [mem_orthoplexSet_iff] at hx
      rw [hf_eval x]
      have h1 : s₁ * x i ≤ |x i| := by
        calc s₁ * x i ≤ |s₁ * x i| := le_abs_self _
          _ = |s₁| * |x i| := abs_mul s₁ (x i)
          _ = |x i| := by rw [hs₁_abs, one_mul]
      have h2 : s₂ * x j ≤ |x j| := by
        calc s₂ * x j ≤ |s₂ * x j| := le_abs_self _
          _ = |s₂| * |x j| := abs_mul s₂ (x j)
          _ = |x j| := by rw [hs₂_abs, one_mul]
      have hpair : |x i| + |x j| ≤ ∑ m : Fin n, |x m| := by
        simpa [Finset.sum_pair hij] using Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset (Fin n)))
          (fun m _ _ ↦ abs_nonneg (x m))
      linarith
    have hf_u : f u = 1 := by
      rw [hf_eval u]; rcases hi with rfl | rfl <;> simp [s₁, hij]
    have hf_v : f v = 1 := by
      rw [hf_eval v]; rcases hj with rfl | rfl <;> simp [s₂, hij.symm]
    have hface_iff : ∀ x ∈ orthoplexSet n, x ∈ segment ℝ u v ↔ f x = 1 := fun x hx ↦ by
      constructor
      · rintro ⟨a, b, -, -, hab, rfl⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf_u, hf_v]; linarith
      · intro hfx
        rw [mem_orthoplexSet_iff] at hx
        rw [hf_eval x] at hfx
        have h1 : s₁ * x i ≤ |x i| := by
          calc s₁ * x i ≤ |s₁ * x i| := le_abs_self _
            _ = |x i| := by rw [abs_mul, hs₁_abs, one_mul]
        have h2 : s₂ * x j ≤ |x j| := by
          calc s₂ * x j ≤ |s₂ * x j| := le_abs_self _
            _ = |x j| := by rw [abs_mul, hs₂_abs, one_mul]
        have hsdiff :
            |x i| + |x j| + ∑ m ∈ Finset.univ \ {i, j}, |x m| = ∑ m : Fin n, |x m| := by
          have hs := Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset (Fin n)))
            (f := fun m ↦ |x m|)
          rw [Finset.sum_pair hij] at hs
          linarith
        have hrest_nn : 0 ≤ ∑ m ∈ Finset.univ \ {i, j}, |x m| :=
          Finset.sum_nonneg fun m _ ↦ abs_nonneg (x m)
        have hrest_zero : ∑ m ∈ Finset.univ \ {i, j}, |x m| = 0 := by linarith
        have hxm_zero : ∀ m : Fin n, m ≠ i → m ≠ j → x m = 0 := fun m hmi hmj ↦
          abs_eq_zero.mp <|
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg (x k))).mp hrest_zero m
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, by simp [hmi, hmj]⟩)
        have ha_eq : s₁ * x i = |x i| := by linarith
        have hb_eq : s₂ * x j = |x j| := by linarith
        refine ⟨s₁ * x i, s₂ * x j, by linarith [abs_nonneg (x i)],
          by linarith [abs_nonneg (x j)], by linarith, ?_⟩
        ext m
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu_vec, hv_vec, PiLp.single_apply]
        by_cases hmi : m = i <;> by_cases hmj : m = j
        · exact absurd (hmi.symm.trans hmj) hij
        · split_ifs
          rw [hmi]
          calc s₁ * x i * (s₁ * 1) + s₂ * x j * (s₂ * 0) = s₁ ^ 2 * x i := by ring
            _ = x i := by rw [hs₁_sq, one_mul]
        · split_ifs
          rw [hmj]
          calc s₁ * x i * (s₁ * 0) + s₂ * x j * (s₂ * 1) = s₂ ^ 2 * x j := by ring
            _ = x j := by rw [hs₂_sq, one_mul]
        · simp [hmi, hmj, hxm_zero m hmi hmj]
    have hseg_sub : segment ℝ u v ⊆ orthoplexSet n :=
      (ConvexBody.euclideanUnitCrosspolytope n).convex.segment_subset
        (by rcases hi with rfl | rfl; exacts [single_mem_orthoplexSet i,
          neg_single_mem_orthoplexSet i])
        (by rcases hj with rfl | rfl; exacts [single_mem_orthoplexSet j,
          neg_single_mem_orthoplexSet j])
    have hface : Convex.IsFace (orthoplexSet n) (segment ℝ u v) :=
      isFace_linearFunctional_eq_iff_subset f hP_le hface_iff hseg_sub
    rw [Convex.isEdge_iff, Convex.isKFace_iff]
    refine ⟨hface, ⟨u, left_mem_segment ℝ u v⟩, ?_⟩
    rw [Convex.affineDim_def, ifVectorSpan_segment_eq_span_singleton,
      finrank_span_singleton (sub_ne_zero.mpr huv.symm)]

private noncomputable def orthoplexVert1 (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1

private lemma orthoplexVert1_mem_extremePoints (b : Bool) :
    orthoplexVert1 b ∈ (orthoplexSet 1).extremePoints ℝ := by
  rw [extremePoints_euclideanUnitCrosspolytope (by omega)]
  refine ⟨0, ?_⟩
  cases b <;> [right; left] <;> rfl

private lemma isEdge_orthoplexVert1 :
    Convex.IsEdge (orthoplexSet 1) (segment ℝ (orthoplexVert1 false) (orthoplexVert1 true)) := by
  refine (isEdge_euclideanUnitCrosspolytope_one_iff (orthoplexVert1_mem_extremePoints false)
    (orthoplexVert1_mem_extremePoints true)).mpr fun h ↦ ?_
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
  simp [orthoplexVert1] at h0; norm_num at h0

/-- Edge length of the 1D cross-polytope `ConvexBody.euclideanUnitCrosspolytope 1`: $\ell = 2$. -/
theorem edgeLength_euclideanUnitCrosspolytope_one :
    edgeLength (ConvexBody.euclideanUnitCrosspolytope 1 : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
  have hdist : dist (orthoplexVert1 false) (orthoplexVert1 true) = 2 := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp [orthoplexVert1]; norm_num
  rw [← hdist]
  exact (dist_eq_edgeLength_of_isRegularPolytope (isRegularPolytope_euclideanUnitCrosspolytope 1)
    (isFullDimensional_euclideanUnitCrosspolytope 1) (by rw [finrank_euclideanSpace_fin])
    (orthoplexVert1_mem_extremePoints false) (orthoplexVert1_mem_extremePoints true)
    isEdge_orthoplexVert1).symm

/-- Parallel diameter of the 1D cross-polytope `ConvexBody.euclideanUnitCrosspolytope 1`:
$\delta_\parallel = 2$. -/
theorem deltaParallel_euclideanUnitCrosspolytope_one :
    deltaParallel (ConvexBody.euclideanUnitCrosspolytope 1 : Set (EuclideanSpace ℝ (Fin 1))) =
      2 := by
  let u := orthoplexVert1 false
  let v := orthoplexVert1 true
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope
      (isRegularPolytope_euclideanUnitCrosspolytope 1)
      (isFullDimensional_euclideanUnitCrosspolytope 1) (by rw [finrank_euclideanSpace_fin])
      (orthoplexVert1_mem_extremePoints false) (orthoplexVert1_mem_extremePoints true)
      isEdge_orthoplexVert1,
    directionalWidth_eq_extremePoints (isPolytope_euclideanUnitCrosspolytope 1),
    extremePoints_euclideanUnitCrosspolytope (by omega), directionalWidth_def]
  have hvu : v - u = (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext i; fin_cases i; simp [u, v, orthoplexVert1]; ring
  have hnorm : ‖v - u‖ = 2 := by
    rw [← dist_eq_norm, dist_comm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [u, v, orthoplexVert1]; norm_num
  have hdir : ‖v - u‖⁻¹ • (v - u) = EuclideanSpace.single (0 : Fin 1) 1 := by
    rw [hnorm, hvu, smul_smul]; norm_num
  rw [hdir]
  have himg :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, EuclideanSpace.single (0 : Fin 1) 1⟫) ''
        {x : EuclideanSpace ℝ (Fin 1) |
          ∃ i : Fin 1, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1} =
        ({-1, 1} : Set ℝ) := by
    ext r; simp only [mem_image, mem_ofPred_eq, Fin.exists_fin_one, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · right; simp
      · left; simp
    · rintro (rfl | rfl)
      · exact ⟨-EuclideanSpace.single 0 1, Or.inr rfl, by simp⟩
      · exact ⟨EuclideanSpace.single 0 1, Or.inl rfl, by simp⟩
  rw [himg, csSup_pair, csInf_pair, max_eq_right (by norm_num), min_eq_left (by norm_num)]
  norm_num

private noncomputable def orthoplexE0 {n : ℕ} (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, by omega⟩ 1

private noncomputable def orthoplexE1 {n : ℕ} (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨1, by omega⟩ 1

private lemma orthoplexE0_mem_extremePoints {n : ℕ} (hn : 2 ≤ n) :
    orthoplexE0 hn ∈ (orthoplexSet n).extremePoints ℝ := by
  rw [extremePoints_euclideanUnitCrosspolytope (by omega)]
  exact ⟨⟨0, by omega⟩, Or.inl rfl⟩

private lemma orthoplexE1_mem_extremePoints {n : ℕ} (hn : 2 ≤ n) :
    orthoplexE1 hn ∈ (orthoplexSet n).extremePoints ℝ := by
  rw [extremePoints_euclideanUnitCrosspolytope (by omega)]
  exact ⟨⟨1, by omega⟩, Or.inl rfl⟩

private lemma isEdge_orthoplexE0_E1 {n : ℕ} (hn : 2 ≤ n) :
    Convex.IsEdge (orthoplexSet n) (segment ℝ (orthoplexE0 hn) (orthoplexE1 hn)) := by
  refine (isEdge_euclideanUnitCrosspolytope_iff hn (orthoplexE0_mem_extremePoints hn)
    (orthoplexE1_mem_extremePoints hn)).mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩) h
    simp [orthoplexE0, orthoplexE1] at h0
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩) h
    simp [orthoplexE0, orthoplexE1] at h0

private lemma dist_orthoplexE0_E1 {n : ℕ} (hn : 2 ≤ n) :
    dist (orthoplexE0 hn) (orthoplexE1 hn) = Real.sqrt 2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin n, ‖(orthoplexE0 hn - orthoplexE1 hn) i‖ ^ 2 = 2 := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hterm (i : Fin n) :
        ‖(orthoplexE0 hn - orthoplexE1 hn) i‖ ^ 2 =
          (if i = ⟨0, by omega⟩ then (1 : ℝ) else 0) +
            if i = ⟨1, by omega⟩ then 1 else 0 := by
      simp only [orthoplexE0, orthoplexE1, PiLp.sub_apply, PiLp.single_apply, Real.norm_eq_abs,
        sq_abs]
      by_cases h0 : i = ⟨0, by omega⟩ <;> by_cases h1 : i = ⟨1, by omega⟩
      · exact absurd (h0.symm.trans h1) h01
      · simp [h0]
      · simp [h1]
      · simp [h0, h1]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [hsum]

/-- Edge length of the regular `n`-orthoplex `ConvexBody.euclideanUnitCrosspolytope n` (`2 ≤ n`):
$\ell = \sqrt{2}$. -/
theorem edgeLength_euclideanUnitCrosspolytope {n : ℕ} (hn : 2 ≤ n) :
    edgeLength (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      Real.sqrt 2 := by
  rw [← dist_orthoplexE0_E1 hn]
  exact (dist_eq_edgeLength_of_isRegularPolytope (isRegularPolytope_euclideanUnitCrosspolytope n)
    (isFullDimensional_euclideanUnitCrosspolytope n) (by rw [finrank_euclideanSpace_fin]; omega)
    (orthoplexE0_mem_extremePoints hn) (orthoplexE1_mem_extremePoints hn)
    (isEdge_orthoplexE0_E1 hn)).symm

/-- Parallel diameter of the regular `n`-orthoplex `ConvexBody.euclideanUnitCrosspolytope n`
(`2 ≤ n`): $\delta_\parallel = \sqrt{2}$. -/
theorem deltaParallel_euclideanUnitCrosspolytope {n : ℕ} (hn : 2 ≤ n) :
    deltaParallel (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      Real.sqrt 2 := by
  let u := orthoplexE0 hn
  let v := orthoplexE1 hn
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope
      (isRegularPolytope_euclideanUnitCrosspolytope n)
      (isFullDimensional_euclideanUnitCrosspolytope n) (by rw [finrank_euclideanSpace_fin]; omega)
      (orthoplexE0_mem_extremePoints hn) (orthoplexE1_mem_extremePoints hn)
      (isEdge_orthoplexE0_E1 hn),
    directionalWidth_eq_extremePoints (isPolytope_euclideanUnitCrosspolytope n),
    extremePoints_euclideanUnitCrosspolytope (by omega), directionalWidth_def]
  have hnorm : ‖v - u‖ = Real.sqrt 2 := by
    rw [← dist_eq_norm, dist_comm]; exact dist_orthoplexE0_E1 hn
  let d : EuclideanSpace ℝ (Fin n) := ‖v - u‖⁻¹ • (v - u)
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hinner (x : EuclideanSpace ℝ (Fin n)) :
      ⟪x, d⟫ = (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) / Real.sqrt 2 := by
    dsimp [d]
    rw [real_inner_smul_right, hnorm, inner_sub_right, div_eq_inv_mul]
    congr 1
    simp only [u, v, orthoplexE0, orthoplexE1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let V : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∃ i : Fin n, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1}
  have hV_sub : V ⊆ orthoplexSet n := by
    rintro _ ⟨i, rfl | rfl⟩
    exacts [single_mem_orthoplexSet i, neg_single_mem_orthoplexSet i]
  have hn1 : 1 ≤ n := by omega
  have hV_fin : ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, d⟫) '' V).Finite := by
    dsimp only [V]
    rw [← extremePoints_euclideanUnitCrosspolytope hn1]
    exact (isPolytope_euclideanUnitCrosspolytope n).extremePoints_finite.image _
  have hv_inner : ⟪v, d⟫ = 1 / Real.sqrt 2 := by
    rw [hinner v]; simp [v, orthoplexE1]
  have hu_inner : ⟪u, d⟫ = -(1 / Real.sqrt 2) := by
    rw [hinner u]; simp [u, orthoplexE0]; ring
  have hv_mem : 1 / Real.sqrt 2 ∈ (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, d⟫) '' V :=
    ⟨v, ⟨⟨1, by omega⟩, Or.inl rfl⟩, hv_inner⟩
  have hu_mem : -(1 / Real.sqrt 2) ∈ (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, d⟫) '' V :=
    ⟨u, ⟨⟨0, by omega⟩, Or.inl rfl⟩, hu_inner⟩
  have hbound (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ V) :
      |x ⟨1, by omega⟩ - x ⟨0, by omega⟩| ≤ 1 := by
    have hsum : ∑ i : Fin n, |x i| ≤ 1 := mem_orthoplexSet_iff.mp (hV_sub hx)
    have hpair : |x ⟨1, by omega⟩| + |x ⟨0, by omega⟩| ≤ ∑ i : Fin n, |x i| := by
      simpa [Finset.sum_pair h01.symm] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({⟨1, by omega⟩, ⟨0, by omega⟩} : Finset (Fin n)))
        (fun i _ _ ↦ abs_nonneg (x i))
    exact (abs_sub _ _).trans (hpair.trans hsum)
  have hsup : sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, d⟫) '' V) = 1 / Real.sqrt 2 := by
    refine le_antisymm (csSup_le ⟨_, hv_mem⟩ ?_) (le_csSup hV_fin.bddAbove hv_mem)
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [hinner x]
    exact div_le_div_of_nonneg_right (le_abs_self _ |>.trans (hbound x hx)) hs2.le
  have hinf : sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, d⟫) '' V) = -(1 / Real.sqrt 2) := by
    refine le_antisymm (csInf_le hV_fin.bddBelow hu_mem) (le_csInf ⟨_, hu_mem⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [hinner x, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hbound x hx)).1]) hs2.le
  change sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, d⟫) '' V) -
    sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, d⟫) '' V) = Real.sqrt 2
  rw [hsup, hinf]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs2.ne']
  nlinarith [hsq2]

/-- Optimal ratio of the regular `n`-orthoplex `ConvexBody.euclideanUnitCrosspolytope n`
(`1 ≤ n`): $\delta_\parallel = \ell$, $r_{\mathrm{opt}} = 1/2$ (unique), proved via ball
separation. -/
theorem isOptimalRatio_euclideanUnitCrosspolytope {n : ℕ} (hn : 1 ≤ n) :
    deltaParallel
        (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      edgeLength
        (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) ∧
      optimalRatioFormula
        (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) = 1 / 2 ∧
      IsOptimalRatio
        (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio
        (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) r ↔
        r = 1 / 2 := by
  have hreg := isRegularPolytope_euclideanUnitCrosspolytope n
  have hfull := isFullDimensional_euclideanUnitCrosspolytope n
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hℓ := edgeLength_euclideanUnitCrosspolytope_one
    have hδ := deltaParallel_euclideanUnitCrosspolytope_one
    have hopt : optimalRatioFormula (orthoplexSet 1) = 1 / 2 := by
      rw [optimalRatioFormula_def, hδ, hℓ]; norm_num
    have hsep : ∀ u ∈ (orthoplexSet 1).extremePoints ℝ,
        ∀ v ∈ (orthoplexSet 1).extremePoints ℝ, u ≠ v →
        ¬ Convex.IsEdge (orthoplexSet 1) (segment ℝ u v) →
        2 * (1 : ℝ) ≤ (deltaParallel (orthoplexSet 1) / edgeLength (orthoplexSet 1)) *
          dist u v := fun u hu v hv huv hnot ↦
      False.elim (hnot ((isEdge_euclideanUnitCrosspolytope_one_iff hu hv).mpr huv))
    have hmain := isOptimalRatio_optimalRatioFormula_of_ball_separation hreg hfull hdim
      (euclideanUnitCrosspolytope_subset_closedBall 1) hsep
    have huniq := isOptimalRatio_iff_eq_of_ball_separation hreg hfull hdim
      (euclideanUnitCrosspolytope_subset_closedBall 1) hsep
    rw [hopt] at hmain huniq
    exact ⟨hδ.trans hℓ.symm, hopt, hmain, huniq⟩
  · have hn2' : 2 ≤ n := hn2
    have hℓ := edgeLength_euclideanUnitCrosspolytope hn2'
    have hδ := deltaParallel_euclideanUnitCrosspolytope hn2'
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hopt : optimalRatioFormula (orthoplexSet n) = 1 / 2 := by
      rw [optimalRatioFormula_def, hδ, hℓ]; field_simp [hs2]; ring
    have hsep : ∀ u ∈ (orthoplexSet n).extremePoints ℝ,
        ∀ v ∈ (orthoplexSet n).extremePoints ℝ, u ≠ v →
        ¬ Convex.IsEdge (orthoplexSet n) (segment ℝ u v) →
        2 * (1 : ℝ) ≤ (deltaParallel (orthoplexSet n) / edgeLength (orthoplexSet n)) *
          dist u v := by
      intro u hu v hv huv hnot
      have hneg : u = -v := by
        by_contra hne
        exact hnot ((isEdge_euclideanUnitCrosspolytope_iff hn2' hu hv).mpr ⟨huv, hne⟩)
      rw [extremePoints_euclideanUnitCrosspolytope (by omega)] at hv
      obtain ⟨j, rfl | rfl⟩ := hv
      · have hnorm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
          simp
        have hdist : dist u (EuclideanSpace.single j (1 : ℝ)) = 2 := by
          rw [hneg, dist_eq_norm, show -EuclideanSpace.single j (1 : ℝ) -
            EuclideanSpace.single j (1 : ℝ) = (-2 : ℝ) • EuclideanSpace.single j (1 : ℝ) by
              module,
            norm_smul, hnorm]; norm_num
        rw [hδ, hℓ, div_self hs2, one_mul, hdist]; norm_num
      · have hnorm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
          simp
        have hdist : dist u (-EuclideanSpace.single j (1 : ℝ)) = 2 := by
          rw [hneg, neg_neg, dist_eq_norm, show EuclideanSpace.single j (1 : ℝ) -
            (-EuclideanSpace.single j (1 : ℝ)) = (2 : ℝ) • EuclideanSpace.single j (1 : ℝ) by
              module,
            norm_smul, hnorm]; norm_num
        rw [hδ, hℓ, div_self hs2, one_mul, hdist]; norm_num
    have hmain := isOptimalRatio_optimalRatioFormula_of_ball_separation hreg hfull hdim
      (euclideanUnitCrosspolytope_subset_closedBall n) hsep
    have huniq := isOptimalRatio_iff_eq_of_ball_separation hreg hfull hdim
      (euclideanUnitCrosspolytope_subset_closedBall n) hsep
    rw [hopt] at hmain huniq
    exact ⟨hδ.trans hℓ.symm, hopt, hmain, huniq⟩

/-- Table 2 (Regular octahedron, $n = 3$): $\delta_\parallel = \ell = \sqrt{2}$ and
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_octahedron :
    edgeLength (ConvexBody.euclideanUnitCrosspolytope 3 : Set (EuclideanSpace ℝ (Fin 3))) =
        Real.sqrt 2 ∧
      deltaParallel (ConvexBody.euclideanUnitCrosspolytope 3 : Set (EuclideanSpace ℝ (Fin 3))) =
        Real.sqrt 2 ∧
      deltaParallel (ConvexBody.euclideanUnitCrosspolytope 3 : Set (EuclideanSpace ℝ (Fin 3))) =
        edgeLength (ConvexBody.euclideanUnitCrosspolytope 3 : Set (EuclideanSpace ℝ (Fin 3))) ∧
      optimalRatioFormula
        (ConvexBody.euclideanUnitCrosspolytope 3 : Set (EuclideanSpace ℝ (Fin 3))) = 1 / 2 ∧
      IsOptimalRatio
        (ConvexBody.euclideanUnitCrosspolytope 3 : Set (EuclideanSpace ℝ (Fin 3))) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio
        (ConvexBody.euclideanUnitCrosspolytope 3 : Set (EuclideanSpace ℝ (Fin 3))) r ↔
        r = 1 / 2 :=
  ⟨edgeLength_euclideanUnitCrosspolytope (by omega),
    deltaParallel_euclideanUnitCrosspolytope (by omega),
    isOptimalRatio_euclideanUnitCrosspolytope (by omega)⟩

/-- Table 3 (Regular 16-cell, $n = 4$): $\delta_\parallel = \ell = \sqrt{2}$ and
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_sixteenCell :
    edgeLength (ConvexBody.euclideanUnitCrosspolytope 4 : Set (EuclideanSpace ℝ (Fin 4))) =
        Real.sqrt 2 ∧
      deltaParallel (ConvexBody.euclideanUnitCrosspolytope 4 : Set (EuclideanSpace ℝ (Fin 4))) =
        Real.sqrt 2 ∧
      deltaParallel (ConvexBody.euclideanUnitCrosspolytope 4 : Set (EuclideanSpace ℝ (Fin 4))) =
        edgeLength (ConvexBody.euclideanUnitCrosspolytope 4 : Set (EuclideanSpace ℝ (Fin 4))) ∧
      optimalRatioFormula
        (ConvexBody.euclideanUnitCrosspolytope 4 : Set (EuclideanSpace ℝ (Fin 4))) = 1 / 2 ∧
      IsOptimalRatio
        (ConvexBody.euclideanUnitCrosspolytope 4 : Set (EuclideanSpace ℝ (Fin 4))) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio
        (ConvexBody.euclideanUnitCrosspolytope 4 : Set (EuclideanSpace ℝ (Fin 4))) r ↔
        r = 1 / 2 :=
  ⟨edgeLength_euclideanUnitCrosspolytope (by omega),
    deltaParallel_euclideanUnitCrosspolytope (by omega),
    isOptimalRatio_euclideanUnitCrosspolytope (by omega)⟩

/-- Table 4 (Regular 5-orthoplex, $n = 5$): $\delta_\parallel = \ell = \sqrt{2}$ and
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_fiveOrthoplex :
    edgeLength (ConvexBody.euclideanUnitCrosspolytope 5 : Set (EuclideanSpace ℝ (Fin 5))) =
        Real.sqrt 2 ∧
      deltaParallel (ConvexBody.euclideanUnitCrosspolytope 5 : Set (EuclideanSpace ℝ (Fin 5))) =
        Real.sqrt 2 ∧
      deltaParallel (ConvexBody.euclideanUnitCrosspolytope 5 : Set (EuclideanSpace ℝ (Fin 5))) =
        edgeLength (ConvexBody.euclideanUnitCrosspolytope 5 : Set (EuclideanSpace ℝ (Fin 5))) ∧
      optimalRatioFormula
        (ConvexBody.euclideanUnitCrosspolytope 5 : Set (EuclideanSpace ℝ (Fin 5))) = 1 / 2 ∧
      IsOptimalRatio
        (ConvexBody.euclideanUnitCrosspolytope 5 : Set (EuclideanSpace ℝ (Fin 5))) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio
        (ConvexBody.euclideanUnitCrosspolytope 5 : Set (EuclideanSpace ℝ (Fin 5))) r ↔
        r = 1 / 2 :=
  ⟨edgeLength_euclideanUnitCrosspolytope (by omega),
    deltaParallel_euclideanUnitCrosspolytope (by omega),
    isOptimalRatio_euclideanUnitCrosspolytope (by omega)⟩

end RegularOrthoplex

end Papers.arxiv_2505_18669
