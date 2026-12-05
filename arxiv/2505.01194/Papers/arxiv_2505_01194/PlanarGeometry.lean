module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Basic

/-!
# Planar Convex Hull Geometry and Witness Triangles (`arXiv:2505.01194`, Section 2)

Planar Euclidean geometry foundations for the formalization of van der Hoog, Rotenberg, and
Rutschmann, *"A Combinatorial Proof of Universal Optimality for Computing a Planar Convex Hull"*
(`arXiv:2505.01194`).

## Main definitions

* `Papers.arxiv_2505_01194.Point2D`: planar points `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2505_01194.orient`: twice the signed area `det(b - a, c - a)`.
* `Papers.arxiv_2505_01194.InGeneralPosition`: no collinear triples in a finite planar set.
* `Papers.arxiv_2505_01194.convexHullRegion`, `Papers.arxiv_2505_01194.hullVertices`:
  $\mathrm{CH}(P)$ and $\mathrm{ch}(P)$ (`main.tex:202-208`).
* `Papers.arxiv_2505_01194.IsTriangleWitness`: triangle witness for an internal point
  (`main.tex:216-218`).
* `Papers.arxiv_2505_01194.lexLt`, `Papers.arxiv_2505_01194.lexLe`,
  `Papers.arxiv_2505_01194.leftmost`, `Papers.arxiv_2505_01194.rightmost`:
  lexicographic ordering and extreme endpoints.
* `Papers.arxiv_2505_01194.canonicalHullOrder`: canonical clockwise cyclic listing of
  $\mathrm{ch}(P)$ starting at the leftmost vertex (`main.tex:228-231`).

## Main results

* `Papers.arxiv_2505_01194.mem_interior_triangle_iff_orient`: characterization of strict
  triangle containment via signed orientations.
* `Papers.arxiv_2505_01194.notMem_frontier_iff_exists_witness`: Observation (`main.tex:220-222`),
  a point $p \in P$ lies off $\partial \mathrm{CH}(P)$ iff it admits a triangle witness in $P$.
-/

public section

namespace Papers.arxiv_2505_01194

/-- Planar points in $\mathbb{R}^2$, using Mathlib's canonical Euclidean carrier. -/
abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `Point2D`. -/
@[expose] noncomputable def mkPoint (x y : ℝ) : Point2D :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := rfl
@[simp] theorem mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := rfl

/-- Coordinate extensionality for `Point2D`. -/
theorem point2D_ext_iff {p q : Point2D} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Twice the signed area of the ordered triangle `(a, b, c)`, positive iff `(a, b, c)` is
counterclockwise (i.e., `c` lies strictly to the left of the directed line `a → b`). -/
@[expose] noncomputable def orient (a b c : Point2D) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Coordinate determinant formula for `orient`. -/
theorem orient_eq_det (a b c : Point2D) :
    orient a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := rfl

theorem orient_cyclic (a b c : Point2D) : orient a b c = orient b c a := by
  simp only [orient]; ring

theorem orient_swap_bc (a b c : Point2D) : orient a c b = -orient a b c := by
  simp only [orient]; ring

theorem orient_swap_ab (a b c : Point2D) : orient b a c = -orient a b c := by
  simp only [orient]; ring

@[simp] theorem orient_self_left (a b : Point2D) : orient a a b = 0 := by
  simp only [orient]; ring

@[simp] theorem orient_self_right (a b : Point2D) : orient a b b = 0 := by
  simp only [orient]; ring

@[simp] theorem orient_self_outer (a b : Point2D) : orient a b a = 0 := by
  simp only [orient]; ring

theorem orient_barycentric_sum (a b c x : Point2D) :
    orient b c x + orient c a x + orient a b x = orient a b c := by
  simp only [orient]; ring

theorem orient_barycentric_smul (a b c x : Point2D) :
    orient b c x • a + orient c a x • b + orient a b x • c = orient a b c • x := by
  rw [point2D_ext_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orient]
  constructor <;> ring

theorem orient_affine_comb (p q : Point2D) {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (z : ι → Point2D) (hsum : ∑ i ∈ s, w i = 1) :
    orient p q (∑ i ∈ s, w i • z i) = ∑ i ∈ s, w i * orient p q (z i) := by
  have hcoord : ∀ j : Fin 2, (∑ i ∈ s, w i • z i) j = ∑ i ∈ s, w i * z i j := by
    intro j
    change (WithLp.ofLp (∑ i ∈ s, w i • z i)) j = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hx : (∑ i ∈ s, w i • z i) 0 - p 0 = ∑ i ∈ s, w i * (z i 0 - p 0) := by
    calc (∑ i ∈ s, w i • z i) 0 - p 0
        = (∑ i ∈ s, w i * z i 0) - (∑ i ∈ s, w i) * p 0 := by rw [hcoord 0, hsum, one_mul]
      _ = ∑ i ∈ s, (w i * z i 0 - w i * p 0) := by rw [Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ i ∈ s, w i * (z i 0 - p 0) := Finset.sum_congr rfl fun i _ ↦ by ring
  have hy : (∑ i ∈ s, w i • z i) 1 - p 1 = ∑ i ∈ s, w i * (z i 1 - p 1) := by
    calc (∑ i ∈ s, w i • z i) 1 - p 1
        = (∑ i ∈ s, w i * z i 1) - (∑ i ∈ s, w i) * p 1 := by rw [hcoord 1, hsum, one_mul]
      _ = ∑ i ∈ s, (w i * z i 1 - w i * p 1) := by rw [Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ i ∈ s, w i * (z i 1 - p 1) := Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [orient, hx, hy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem orient_affine_comb_three (p q a b c : Point2D) {wa wb wc : ℝ}
    (hsum : wa + wb + wc = 1) :
    orient p q (wa • a + wb • b + wc • c) =
      wa * orient p q a + wb * orient p q b + wc * orient p q c := by
  have hx : (wa • a + wb • b + wc • c) 0 - p 0 =
      wa * (a 0 - p 0) + wb * (b 0 - p 0) + wc * (c 0 - p 0) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination p 0 * hsum
  have hy : (wa • a + wb • b + wc • c) 1 - p 1 =
      wa * (a 1 - p 1) + wb * (b 1 - p 1) + wc * (c 1 - p 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination p 1 * hsum
  simp only [orient, hx, hy]
  ring

theorem orient_neg_points (a b c : Point2D) : orient (-a) (-b) (-c) = orient a b c := by
  simp only [orient, PiLp.neg_apply]; ring

/-- Non-vanishing of `orient` is equivalent to affine independence of the three points. -/
theorem orient_ne_zero_iff_affineIndependent (a b c : Point2D) :
    orient a b c ≠ 0 ↔ AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  constructor
  · intro hne g hg i
    have hsum : ∑ x : {x : Fin 3 // x ≠ 0}, g x • (![a, b, c] x -ᵥ ![a, b, c] 0) =
        g ⟨1, by decide⟩ • (b - a) + g ⟨2, by decide⟩ • (c - a) := by
      rw [huniv, Finset.sum_pair (by decide)]
      rfl
    rw [hsum] at hg
    have hx := congr_arg (fun v : Point2D ↦ v 0) hg
    have hy := congr_arg (fun v : Point2D ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul] at hx hy
    have hg1 : g ⟨1, by decide⟩ * orient a b c = 0 := by
      simp only [orient]; linear_combination (c 1 - a 1) * hx - (c 0 - a 0) * hy
    have hg2 : g ⟨2, by decide⟩ * orient a b c = 0 := by
      simp only [orient]; linear_combination -(b 1 - a 1) * hx + (b 0 - a 0) * hy
    rcases mul_eq_zero.mp hg1 with h1' | hne'
    · rcases mul_eq_zero.mp hg2 with h2' | hne''
      · rcases i with ⟨k, hk⟩
        fin_cases k
        · exact absurd rfl hk
        · exact h1'
        · exact h2'
      · exact absurd hne'' hne
    · exact absurd hne' hne
  · intro hind hor
    by_cases hab : b = a
    · subst hab
      let g₀ : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ if x.1 = 1 then 1 else 0
      have hsum0 : ∑ x : {x : Fin 3 // x ≠ 0}, g₀ x • (![b, b, c] x -ᵥ ![b, b, c] 0) = 0 := by
        rw [huniv, Finset.sum_pair (by decide)]
        simp [g₀, vsub_eq_sub]
      have h1 := hind g₀ hsum0 ⟨1, by decide⟩
      simp [g₀] at h1
    · have hba : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hab
        rw [point2D_ext_iff]
        exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
      let g : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦
        if x.1 = 1 then
          (if b 0 - a 0 ≠ 0 then -(c 0 - a 0) else -(c 1 - a 1))
        else
          (if b 0 - a 0 ≠ 0 then b 0 - a 0 else b 1 - a 1)
      have hsum : ∑ x : {x : Fin 3 // x ≠ 0}, g x • (![a, b, c] x -ᵥ ![a, b, c] 0) = 0 := by
        rw [huniv, Finset.sum_pair (by decide)]
        rw [point2D_ext_iff]
        have hv2 : (![a, b, c] : Fin 3 → Point2D) 2 = c := rfl
        have hv1 : (![a, b, c] : Fin 3 → Point2D) 1 = b := rfl
        have hv0 : (![a, b, c] : Fin 3 → Point2D) 0 = a := rfl
        simp only [g, hv0, hv1, hv2, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, ↓reduceIte, Fin.reduceEq]
        simp only [orient] at hor
        split_ifs with h0
        · constructor
          · ring
          · linear_combination hor
        · constructor
          · linear_combination -hor
          · ring
      have h2 := hind g hsum ⟨2, by decide⟩
      simp only [g, Fin.reduceEq, ↓reduceIte] at h2
      split_ifs at h2 with h0
      · exact h0 h2
      · rcases hba with h0' | h1'
        · exact h0 h0'
        · exact h1' h2

/-- Collinearity of three planar points is equivalent to `orient a b c = 0`. -/
theorem orient_eq_zero_iff_collinear (a b c : Point2D) :
    orient a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set Point2D) := by
  have hiff := orient_ne_zero_iff_affineIndependent a b c
  rw [← not_iff_not]
  change orient a b c ≠ 0 ↔ ¬ Collinear ℝ ({a, b, c} : Set Point2D)
  exact hiff.trans affineIndependent_iff_not_collinear_set

/-- A finite planar point set `P` is in *general position* (`main.tex:197-198`) if it contains
no collinear triples. -/
def InGeneralPosition (P : Finset Point2D) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set Point2D)

theorem inGeneralPosition_iff_orient {P : Finset Point2D} :
    InGeneralPosition P ↔
      ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → orient a b c ≠ 0 := by
  constructor
  · intro h a ha b hb c hc hab hac hbc hor
    exact h a ha b hb c hc hab hac hbc ((orient_eq_zero_iff_collinear a b c).mp hor)
  · intro h a ha b hb c hc hab hac hbc hcol
    exact h a ha b hb c hc hab hac hbc ((orient_eq_zero_iff_collinear a b c).mpr hcol)

theorem InGeneralPosition.orient_ne_zero {P : Finset Point2D} (hP : InGeneralPosition P)
    {a b c : Point2D} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : orient a b c ≠ 0 :=
  (inGeneralPosition_iff_orient.mp hP) a ha b hb c hc hab hac hbc

theorem InGeneralPosition.subset {P Q : Finset Point2D} (hP : InGeneralPosition P) (hQP : Q ⊆ P) :
    InGeneralPosition Q :=
  fun a ha b hb c hc ↦ hP a (hQP ha) b (hQP hb) c (hQP hc)

theorem InGeneralPosition.neg {P : Finset Point2D} (hP : InGeneralPosition P) :
    InGeneralPosition (P.image (fun p ↦ -p)) := by
  rw [inGeneralPosition_iff_orient] at hP ⊢
  intro a ha b hb c hc hab hac hbc
  rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
  rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
  rw [orient_neg_points]
  exact hP a' ha' b' hb' c' hc' (fun h ↦ hab (congrArg _ h))
    (fun h ↦ hac (congrArg _ h)) (fun h ↦ hbc (congrArg _ h))

/-- The convex hull region $\mathrm{CH}(P)$ of a planar point set (`main.tex:202-204`). -/
@[expose] def convexHullRegion (P : Finset Point2D) : Set Point2D :=
  convexHull ℝ (P : Set Point2D)

/-- Characterization of `convexHullRegion` as `convexHull ℝ (P : Set Point2D)`. -/
theorem convexHullRegion_eq_convexHull (P : Finset Point2D) :
    convexHullRegion P = convexHull ℝ (P : Set Point2D) := rfl

/-- The convex hull vertices $\mathrm{ch}(P)$ of a planar point set: points in `P` lying on the
boundary (`frontier`) of $\mathrm{CH}(P)$ (`main.tex:206-208`). -/
noncomputable def hullVertices (P : Finset Point2D) : Finset Point2D := by
  classical
  exact P.filter (fun p ↦ p ∈ frontier (convexHullRegion P))

theorem mem_hullVertices_iff {P : Finset Point2D} {p : Point2D} :
    p ∈ hullVertices P ↔ p ∈ P ∧ p ∈ frontier (convexHullRegion P) := by
  classical
  simp [hullVertices]

theorem hullVertices_subset (P : Finset Point2D) : hullVertices P ⊆ P := fun _ hp ↦
  (mem_hullVertices_iff.mp hp).1

/-- A triangle `(a, b, c)` with corners in `P` is a *witness* of `p` if `p` lies in the interior
of `convexHull ℝ {a, b, c}` (`main.tex:216-218`). -/
def IsTriangleWitness (P : Finset Point2D) (p a b c : Point2D) : Prop :=
  a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ p ∈ interior (convexHull ℝ ({a, b, c} : Set Point2D))

theorem isTriangleWitness_iff {P : Finset Point2D} {p a b c : Point2D} :
    IsTriangleWitness P p a b c ↔
      a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ p ∈ interior (convexHull ℝ ({a, b, c} : Set Point2D)) :=
  Iff.rfl

private lemma mem_interior_ball_iff {s : Set Point2D} {p : Point2D} :
    p ∈ interior s ↔ ∃ ε > 0, Metric.ball p ε ⊆ s := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]

/-- Helper: a subset contained in a line (`orient a b q = 0` for all `q ∈ s`) with `a ≠ b` has
empty interior. -/
private lemma not_mem_interior_of_orient_eq_zero {s : Set Point2D} {a b p : Point2D}
    (hab : a ≠ b) (hall : ∀ q ∈ s, orient a b q = 0) (hp : p ∈ interior s) : False := by
  rcases mem_interior_ball_iff.mp hp with ⟨ε, hε, hball⟩
  let u : Point2D := mkPoint (-(b 1 - a 1)) (b 0 - a 0)
  have hu_ne : ‖u‖ ≠ 0 := by
    intro hnu
    have hu0 : u = 0 := norm_eq_zero.mp hnu
    apply hab
    rw [point2D_ext_iff]
    have h0' := congr_arg (fun v : Point2D ↦ v 0) hu0
    have h1' := congr_arg (fun v : Point2D ↦ v 1) hu0
    simp only [u, mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h0' h1'
    exact ⟨(sub_eq_zero.mp h1').symm, (sub_eq_zero.mp (neg_eq_zero.mp h0')).symm⟩
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) hu_ne.symm
  let q : Point2D := p + (ε / (2 * ‖u‖)) • u
  have hqball : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hε (by positivity))]
    have : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp [hu_ne]
    linarith
  have hor_p := hall p (hball (Metric.mem_ball_self hε))
  have hor_q := hall q (hball hqball)
  have hdiff : orient a b q - orient a b p =
      (ε / (2 * ‖u‖)) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
    simp only [orient, q, u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPoint_zero,
      mkPoint_one]
    ring
  have hsq : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    have : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, u]
      ring
    rw [this]; positivity
  have hpos : 0 < (ε / (2 * ‖u‖)) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) :=
    mul_pos (div_pos hε (by positivity)) hsq
  linarith

/-- Strict triangle containment is characterized by positive barycentric coordinates. -/
theorem mem_interior_convexHull_triple_iff_barycentric {a b c p : Point2D} :
    p ∈ interior (convexHull ℝ ({a, b, c} : Set Point2D)) ↔
      orient a b c ≠ 0 ∧ ∃ wa wb wc : ℝ, 0 < wa ∧ 0 < wb ∧ 0 < wc ∧
        wa + wb + wc = 1 ∧ wa • a + wb • b + wc • c = p := by
  constructor
  · intro hp
    have hor : orient a b c ≠ 0 := by
      intro h0
      have hconv_line : ∀ u v : Point2D, Convex ℝ {q : Point2D | orient u v q = 0} := by
        intro u v x hx y hy r s _ _ hrs
        have hlin := orient_affine_comb_three u v x y 0 (wa := r) (wb := s) (wc := 0) (by linarith)
        simp only [zero_smul, add_zero, zero_mul] at hlin
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [hlin, hx, hy]; ring
      by_cases hab : a = b
      · subst hab
        by_cases hac : a = c
        · subst hac
          rcases mem_interior_ball_iff.mp hp with ⟨ε, hε, hball⟩
          simp only [Set.pair_eq_singleton, convexHull_singleton] at hball
          let q : Point2D := p + mkPoint (ε / 2) 0
          have hqdist : dist q p < ε := by
            rw [dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
            simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hε)]
            linarith
          have hqp : q = a := hball hqdist
          have hpa : p = a := hball (Metric.mem_ball_self hε)
          have hq0 := congr_arg (fun v : Point2D ↦ v 0) (hqp.trans hpa.symm)
          simp [q] at hq0
          linarith
        · refine not_mem_interior_of_orient_eq_zero hac (fun q hq ↦ ?_) hp
          refine convexHull_min (fun x hx ↦ ?_) (hconv_line a c) hq
          rcases hx with rfl | rfl | rfl <;> simp
      · refine not_mem_interior_of_orient_eq_zero hab (fun q hq ↦ ?_) hp
        refine convexHull_min (fun x hx ↦ ?_) (hconv_line a b) hq
        rcases hx with rfl | rfl | rfl
        · simp
        · simp
        · exact h0
    let wa := orient b c p / orient a b c
    let wb := orient c a p / orient a b c
    let wc := orient a b p / orient a b c
    have hsum : wa + wb + wc = 1 := by
      simp only [wa, wb, wc]
      rw [← add_div, ← add_div, orient_barycentric_sum, div_self hor]
    have hcomb : wa • a + wb • b + wc • c = p := by
      have hsmul := orient_barycentric_smul a b c p
      have := congr_arg (fun v : Point2D ↦ (orient a b c)⁻¹ • v) hsmul
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hor, one_smul] at this
      simpa [wa, wb, wc, div_eq_inv_mul] using this
    have hnonneg : ∀ q ∈ convexHull ℝ ({a, b, c} : Set Point2D),
        0 ≤ orient b c q / orient a b c ∧
        0 ≤ orient c a q / orient a b c ∧
        0 ≤ orient a b q / orient a b c := by
      intro q hq
      have hconv : Convex ℝ {x : Point2D | 0 ≤ orient b c x / orient a b c ∧
          0 ≤ orient c a x / orient a b c ∧ 0 ≤ orient a b x / orient a b c} := by
        intro x hx y hy r s hr hs hrs
        have hor_lin : ∀ u v : Point2D,
            orient u v (r • x + s • y) = r * orient u v x + s * orient u v y := by
          intro u v
          have := orient_affine_comb_three u v x y (0 : Point2D) (wa := r) (wb := s) (wc := 0)
            (by linarith)
          simpa using this
        refine ⟨?_, ?_, ?_⟩
        · rw [hor_lin, add_div, mul_div_assoc, mul_div_assoc]
          exact add_nonneg (mul_nonneg hr hx.1) (mul_nonneg hs hy.1)
        · rw [hor_lin, add_div, mul_div_assoc, mul_div_assoc]
          exact add_nonneg (mul_nonneg hr hx.2.1) (mul_nonneg hs hy.2.1)
        · rw [hor_lin, add_div, mul_div_assoc, mul_div_assoc]
          exact add_nonneg (mul_nonneg hr hx.2.2) (mul_nonneg hs hy.2.2)
      have hsub : ({a, b, c} : Set Point2D) ⊆ {x : Point2D |
          0 ≤ orient b c x / orient a b c ∧ 0 ≤ orient c a x / orient a b c ∧
          0 ≤ orient a b x / orient a b c} := by
        intro x hx
        rcases hx with hx | hx | hx <;> rw [hx]
        · refine ⟨?_, by simp, by simp⟩
          rw [show orient b c a = orient a b c by simp only [orient]; ring, div_self hor]
          exact zero_le_one
        · refine ⟨by simp, ?_, by simp⟩
          rw [show orient c a b = orient a b c by simp only [orient]; ring, div_self hor]
          exact zero_le_one
        · exact ⟨by simp, by simp, by rw [div_self hor]; exact zero_le_one⟩
      exact convexHull_min hsub hconv hq
    rcases mem_interior_ball_iff.mp hp with ⟨ε, hε, hball⟩
    have hpos_coord : ∀ (u v w : Point2D), orient u v w = orient a b c →
        (∀ q ∈ convexHull ℝ ({a, b, c} : Set Point2D), 0 ≤ orient u v q / orient a b c) →
        0 < orient u v p / orient a b c := by
      intro u v w huvw hge
      have hge_p := hge p (hball (Metric.mem_ball_self hε))
      by_contra hnot
      have hzero : orient u v p = 0 := by
        have hle : orient u v p / orient a b c ≤ 0 := not_lt.mp hnot
        exact (div_eq_zero_iff.mp (le_antisymm hle hge_p)).resolve_right hor
      let d : Point2D := w - u
      have hd_ne : ‖d‖ ≠ 0 := by
        intro hnd
        have hwu : w = u := sub_eq_zero.mp (norm_eq_zero.mp hnd)
        subst hwu; simp at huvw; exact hor huvw.symm
      have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) hd_ne.symm
      let q : Point2D := p - (ε / (2 * ‖d‖)) • d
      have hqball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hε (by positivity))]
        have : ε / (2 * ‖d‖) * ‖d‖ = ε / 2 := by field_simp [hd_ne]
        linarith
      have hqge := hge q (hball hqball)
      have hor_q : orient u v q = -(ε / (2 * ‖d‖)) * orient a b c := by
        have hcalc : orient u v q = orient u v p - (ε / (2 * ‖d‖)) * orient u v w := by
          simp only [orient, q, d, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hcalc, hzero, huvw, zero_sub, neg_mul]
      rw [hor_q, mul_div_cancel_right₀ _ hor] at hqge
      have : 0 < ε / (2 * ‖d‖) := div_pos hε (by positivity)
      linarith
    refine ⟨hor, wa, wb, wc, ?_, ?_, ?_, hsum, hcomb⟩
    · exact hpos_coord b c a (by simp only [orient]; ring)
        (fun q hq ↦ (hnonneg q hq).1)
    · exact hpos_coord c a b (by simp only [orient]; ring) (fun q hq ↦ (hnonneg q hq).2.1)
    · exact hpos_coord a b c rfl (fun q hq ↦ (hnonneg q hq).2.2)
  · rintro ⟨hor, wa, wb, wc, hwa, hwb, hwc, hsum, rfl⟩
    let f₁ : Point2D → ℝ := fun q ↦ orient b c q / orient a b c
    let f₂ : Point2D → ℝ := fun q ↦ orient c a q / orient a b c
    let f₃ : Point2D → ℝ := fun q ↦ orient a b q / orient a b c
    have hcont_orient : ∀ u v : Point2D, Continuous (fun q : Point2D ↦ orient u v q) := by
      intro u v
      unfold orient
      have hc0 : Continuous (fun q : Point2D ↦ q 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      have hc1 : Continuous (fun q : Point2D ↦ q 1) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      fun_prop
    have hf₁ : Continuous f₁ := (hcont_orient b c).div_const _
    have hf₂ : Continuous f₂ := (hcont_orient c a).div_const _
    have hf₃ : Continuous f₃ := (hcont_orient a b).div_const _
    let U : Set Point2D := {q | 0 < f₁ q} ∩ {q | 0 < f₂ q} ∩ {q | 0 < f₃ q}
    have hUopen : IsOpen U :=
      ((isOpen_lt continuous_const hf₁).inter (isOpen_lt continuous_const hf₂)).inter
        (isOpen_lt continuous_const hf₃)
    have hUsub : U ⊆ convexHull ℝ ({a, b, c} : Set Point2D) := by
      intro q ⟨⟨hq1, hq2⟩, hq3⟩
      have h1 : f₁ q + f₂ q + f₃ q = 1 := by
        simp only [f₁, f₂, f₃]
        rw [← add_div, ← add_div, orient_barycentric_sum, div_self hor]
      have hqeq : f₁ q • a + f₂ q • b + f₃ q • c = q := by
        have hsmul := orient_barycentric_smul a b c q
        have := congr_arg (fun v : Point2D ↦ (orient a b c)⁻¹ • v) hsmul
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hor, one_smul] at this
        simpa [f₁, f₂, f₃, div_eq_inv_mul] using this
      rw [← hqeq]
      have ha : a ∈ convexHull ℝ ({a, b, c} : Set Point2D) := subset_convexHull ℝ _ (by simp)
      have hb : b ∈ convexHull ℝ ({a, b, c} : Set Point2D) := subset_convexHull ℝ _ (by simp)
      have hc : c ∈ convexHull ℝ ({a, b, c} : Set Point2D) := subset_convexHull ℝ _ (by simp)
      have hconv := convex_convexHull ℝ ({a, b, c} : Set Point2D)
      have hab : (f₁ q / (f₁ q + f₂ q)) • a + (f₂ q / (f₁ q + f₂ q)) • b ∈
          convexHull ℝ ({a, b, c} : Set Point2D) :=
        hconv ha hb (div_nonneg hq1.le (add_pos hq1 hq2).le)
          (div_nonneg hq2.le (add_pos hq1 hq2).le)
          (by rw [← add_div, div_self (add_pos hq1 hq2).ne'])
      have hfinal := hconv hab hc (add_pos hq1 hq2).le hq3.le h1
      have hsimp : (f₁ q + f₂ q) • ((f₁ q / (f₁ q + f₂ q)) • a + (f₂ q / (f₁ q + f₂ q)) • b) +
          f₃ q • c = f₁ q • a + f₂ q • b + f₃ q • c := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (add_pos hq1 hq2).ne',
          mul_div_cancel₀ _ (add_pos hq1 hq2).ne']
      rwa [hsimp] at hfinal
    have hpU : wa • a + wb • b + wc • c ∈ U := by
      have hf1p : f₁ (wa • a + wb • b + wc • c) = wa := by
        simp only [f₁, orient_affine_comb_three b c a b c hsum, orient_self_right,
          orient_self_outer, mul_zero, add_zero]
        rw [show orient b c a = orient a b c by simp only [orient]; ring,
          mul_div_cancel_right₀ _ hor]
      have hf2p : f₂ (wa • a + wb • b + wc • c) = wb := by
        simp only [f₂, orient_affine_comb_three c a a b c hsum, orient_self_right,
          orient_self_outer, mul_zero, zero_add, add_zero]
        rw [show orient c a b = orient a b c by simp only [orient]; ring,
          mul_div_cancel_right₀ _ hor]
      have hf3p : f₃ (wa • a + wb • b + wc • c) = wc := by
        simp only [f₃, orient_affine_comb_three a b a b c hsum, orient_self_right,
          orient_self_outer, mul_zero, zero_add]
        rw [mul_div_cancel_right₀ _ hor]
      exact ⟨⟨show 0 < f₁ _ from hf1p.symm ▸ hwa, show 0 < f₂ _ from hf2p.symm ▸ hwb⟩,
        show 0 < f₃ _ from hf3p.symm ▸ hwc⟩
    exact mem_interior.mpr ⟨U, hUsub, hUopen, hpU⟩

/-- Strict triangle containment characterized purely by the signs of `orient`. -/
theorem mem_interior_triangle_iff_orient {a b c p : Point2D} :
    p ∈ interior (convexHull ℝ ({a, b, c} : Set Point2D)) ↔
      (0 < orient b c p ∧ 0 < orient c a p ∧ 0 < orient a b p) ∨
      (orient b c p < 0 ∧ orient c a p < 0 ∧ orient a b p < 0) := by
  rw [mem_interior_convexHull_triple_iff_barycentric]
  constructor
  · rintro ⟨hor, wa, wb, wc, hwa, hwb, hwc, hsum, rfl⟩
    have h1 : orient b c (wa • a + wb • b + wc • c) = wa * orient a b c := by
      rw [orient_affine_comb_three b c a b c hsum]
      simp only [orient_self_outer, orient_self_right, mul_zero, add_zero]
      rw [show orient b c a = orient a b c by simp only [orient]; ring]
    have h2 : orient c a (wa • a + wb • b + wc • c) = wb * orient a b c := by
      rw [orient_affine_comb_three c a a b c hsum]
      simp only [orient_self_outer, orient_self_right, mul_zero, zero_add, add_zero]
      rw [show orient c a b = orient a b c by simp only [orient]; ring]
    have h3 : orient a b (wa • a + wb • b + wc • c) = wc * orient a b c := by
      rw [orient_affine_comb_three a b a b c hsum]
      simp
    rcases lt_or_gt_of_ne hor with hneg | hpos
    · right
      exact ⟨h1 ▸ mul_neg_of_pos_of_neg hwa hneg,
        h2 ▸ mul_neg_of_pos_of_neg hwb hneg,
        h3 ▸ mul_neg_of_pos_of_neg hwc hneg⟩
    · left
      exact ⟨h1 ▸ mul_pos hwa hpos, h2 ▸ mul_pos hwb hpos, h3 ▸ mul_pos hwc hpos⟩
  · intro h
    have hsum_o := orient_barycentric_sum a b c p
    have hor : orient a b c ≠ 0 := by
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
    refine ⟨hor, orient b c p / orient a b c, orient c a p / orient a b c,
      orient a b p / orient a b c, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact div_pos h1 (by linarith)
      · exact div_pos_of_neg_of_neg h1 (by linarith)
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact div_pos h2 (by linarith)
      · exact div_pos_of_neg_of_neg h2 (by linarith)
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact div_pos h3 (by linarith)
      · exact div_pos_of_neg_of_neg h3 (by linarith)
    · rw [← add_div, ← add_div, hsum_o, div_self hor]
    · have hsmul := orient_barycentric_smul a b c p
      have := congr_arg (fun v : Point2D ↦ (orient a b c)⁻¹ • v) hsmul
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hor, one_smul] at this
      simpa [div_eq_inv_mul] using this

/-- **Observation (Section 2, `main.tex:220-222`)**: For a finite planar point set `P` in general
position, a point `p ∈ P` does not lie on the boundary of $\mathrm{CH}(P)$ if and only if there
exists at least one triangle witness of `p` in `P`. -/
theorem notMem_frontier_iff_exists_witness {P : Finset Point2D} (hP : InGeneralPosition P)
    {p : Point2D} (hp : p ∈ P) :
    p ∉ frontier (convexHullRegion P) ↔ ∃ a b c, IsTriangleWitness P p a b c := by
  classical
  constructor
  · intro hnotfr
    have hp_ch : p ∈ convexHullRegion P := subset_convexHull ℝ (P : Set Point2D) hp
    have hp_int : p ∈ interior (convexHullRegion P) := by
      by_contra hni
      exact hnotfr ⟨subset_closure hp_ch, hni⟩
    have hp_not_ext : p ∉ (convexHullRegion P).extremePoints ℝ := by
      intro hext
      rcases mem_interior_ball_iff.mp hp_int with ⟨ε, hε, hball⟩
      let v : Point2D := mkPoint (ε / 2) 0
      have hv_norm : ‖v‖ = ε / 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [v, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hε)]
      have h1 : p + v ∈ convexHullRegion P := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith)
      have h2 : p - v ∈ convexHullRegion P := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith)
      have hmid : p ∈ openSegment ℝ (p + v) (p - v) := by
        refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
        rw [point2D_ext_iff]
        simp [v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        constructor <;> ring
      have heq := (mem_extremePoints.mp hext).2 (p + v) h1 (p - v) h2 hmid
      have hv0 : v 0 = 0 := by
        have := congr_arg (fun x : Point2D ↦ x 0) heq.1
        simp only [PiLp.add_apply] at this
        linarith
      simp [v] at hv0
      linarith
    have hp_in_sdiff : p ∈ convexHull ℝ ((P.erase p : Finset Point2D) : Set Point2D) := by
      have hcomp : IsCompact (convexHullRegion P) :=
        Set.Finite.isCompact_convexHull (𝕜 := ℝ) P.finite_toSet
      have hkm := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ (P : Set Point2D))
      have hext_sub : (convexHullRegion P).extremePoints ℝ ⊆
          ((P.erase p : Finset Point2D) : Set Point2D) := by
        intro q hq
        have hqP : q ∈ (P : Set Point2D) := extremePoints_convexHull_subset hq
        have hqp : q ≠ p := fun heq ↦ hp_not_ext (heq ▸ hq)
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqp, Finset.mem_coe.mp hqP⟩)
      have hch_sub : convexHull ℝ ((convexHullRegion P).extremePoints ℝ) ⊆
          convexHull ℝ ((P.erase p : Finset Point2D) : Set Point2D) :=
        convexHull_mono hext_sub
      have hclosed_sdiff : IsClosed (convexHull ℝ ((P.erase p : Finset Point2D) : Set Point2D)) :=
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (P.erase p).finite_toSet).isClosed
      have hcl_sub : closure (convexHull ℝ ((convexHullRegion P).extremePoints ℝ)) ⊆
          convexHull ℝ ((P.erase p : Finset Point2D) : Set Point2D) :=
        closure_minimal hch_sub hclosed_sdiff
      rw [hkm] at hcl_sub
      exact hcl_sub hp_ch
    obtain ⟨ι, hfin, z, w, hrange, hind, hwpos, hwsum, hwcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hp_in_sdiff
    have hcard_le : Fintype.card ι ≤ 3 := by
      have h1 := hind.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ Point2D :=
        Submodule.finrank_le _
      have hfr : Module.finrank ℝ Point2D = 2 := by
        rw [finrank_euclideanSpace_fin (𝕜 := ℝ)]
      omega
    have hne : Nonempty ι := by
      by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      simp at hwsum
    have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
    have hcard_eq : Fintype.card ι = 3 := by
      by_contra hne3
      have hle2 : Fintype.card ι ≤ 2 := by omega
      rcases Nat.le_succ_iff.mp (show Fintype.card ι ≤ 1 + 1 from hle2) with hle1 | h2
      · have h1 : Fintype.card ι = 1 := by omega
        obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
        have hw1 : w i₀ = 1 := by
          have : ∑ i : ι, w i = w i₀ := Fintype.sum_eq_single i₀ fun i hi ↦ absurd (hi₀ i) hi
          linarith
        have hpz : p = z i₀ := by
          have : ∑ i : ι, w i • z i = w i₀ • z i₀ :=
            Fintype.sum_eq_single i₀ fun i hi ↦ absurd (hi₀ i) hi
          rw [this, hw1, one_smul] at hwcomb
          exact hwcomb.symm
        have hzmem : z i₀ ∈ ((P.erase p : Finset Point2D) : Set Point2D) := hrange ⟨i₀, rfl⟩
        rw [Finset.mem_coe, Finset.mem_erase] at hzmem
        exact hzmem.1 hpz.symm
      · let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq h2
        let a := z (e.symm 0)
        let b := z (e.symm 1)
        let wa := w (e.symm 0)
        let wb := w (e.symm 1)
        have ha_mem : a ∈ P.erase p := Finset.mem_coe.mp (hrange ⟨e.symm 0, rfl⟩)
        have hb_mem : b ∈ P.erase p := Finset.mem_coe.mp (hrange ⟨e.symm 1, rfl⟩)
        have haP : a ∈ P := (Finset.mem_erase.mp ha_mem).2
        have hbP : b ∈ P := (Finset.mem_erase.mp hb_mem).2
        have hap : a ≠ p := (Finset.mem_erase.mp ha_mem).1
        have hbp : b ≠ p := (Finset.mem_erase.mp hb_mem).1
        have hab : a ≠ b := fun h ↦ by
          have h01 : e.symm 0 = e.symm 1 := hind.injective h
          exact (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective h01)
        have hsum2 : wa + wb = 1 := by
          rw [← hwsum, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
        have hcomb2 : wa • a + wb • b = p := by
          rw [← hwcomb, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
        have hor0 : orient a b p = 0 := by
          have := orient_affine_comb_three a b a b (0 : Point2D) (wa := wa) (wb := wb) (wc := 0)
            (by linarith)
          simp only [zero_smul, add_zero, hcomb2, orient_self_outer, orient_self_right,
            mul_zero, zero_mul] at this
          exact this
        exact hP.orient_ne_zero haP hbP hp hab hap hbp hor0
    let e : ι ≃ Fin 3 := Fintype.equivFinOfCardEq hcard_eq
    let a := z (e.symm 0)
    let b := z (e.symm 1)
    let c := z (e.symm 2)
    let wa := w (e.symm 0)
    let wb := w (e.symm 1)
    let wc := w (e.symm 2)
    have haP : a ∈ P := (Finset.mem_erase.mp (Finset.mem_coe.mp (hrange ⟨e.symm 0, rfl⟩))).2
    have hbP : b ∈ P := (Finset.mem_erase.mp (Finset.mem_coe.mp (hrange ⟨e.symm 1, rfl⟩))).2
    have hcP : c ∈ P := (Finset.mem_erase.mp (Finset.mem_coe.mp (hrange ⟨e.symm 2, rfl⟩))).2
    have hab : a ≠ b := fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (e.symm.injective (hind.injective h))
    have hac : a ≠ c := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (e.symm.injective (hind.injective h))
    have hbc : b ≠ c := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (e.symm.injective (hind.injective h))
    have hor : orient a b c ≠ 0 := hP.orient_ne_zero haP hbP hcP hab hac hbc
    have hsum3 : wa + wb + wc = 1 := by
      rw [← hwsum, ← Equiv.sum_comp e.symm, Fin.sum_univ_three]
    have hcomb3 : wa • a + wb • b + wc • c = p := by
      rw [← hwcomb, ← Equiv.sum_comp e.symm, Fin.sum_univ_three]
    refine ⟨a, b, c, haP, hbP, hcP, ?_⟩
    rw [mem_interior_convexHull_triple_iff_barycentric]
    exact ⟨hor, wa, wb, wc, hwpos _, hwpos _, hwpos _, hsum3, hcomb3⟩
  · rintro ⟨a, b, c, ha, hb, hc, hpint⟩ hfr
    have hsub : convexHull ℝ ({a, b, c} : Set Point2D) ⊆ convexHullRegion P := by
      apply convexHull_mono
      intro x hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
    exact hfr.2 (interior_mono hsub hpint)

/-! ### Lexicographic Order and Canonical Clockwise Hull Order -/

/-- Strict lexicographic order on `Point2D`: `(x₁, y₁) < (x₂, y₂)`. -/
@[expose] def lexLt (p q : Point2D) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

/-- Coordinate characterization of `lexLt`. -/
theorem lexLt_iff_coords (p q : Point2D) :
    lexLt p q ↔ p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1) := Iff.rfl

/-- Weak lexicographic order on `Point2D`: `(x₁, y₁) ≤ (x₂, y₂)`. -/
@[expose] def lexLe (p q : Point2D) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1)

/-- Coordinate characterization of `lexLe`. -/
theorem lexLe_iff_coords (p q : Point2D) :
    lexLe p q ↔ p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1) := Iff.rfl

theorem lexLe_refl (p : Point2D) : lexLe p p := Or.inr ⟨rfl, le_rfl⟩

theorem lexLe_trans {p q r : Point2D} (hpq : lexLe p q) (hqr : lexLe q r) : lexLe p r := by
  rcases hpq with h1 | ⟨hx1, hy1⟩ <;> rcases hqr with h2 | ⟨hx2, hy2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (hx2 ▸ h1)
  · exact Or.inl (hx1.symm ▸ h2)
  · exact Or.inr ⟨hx1.trans hx2, hy1.trans hy2⟩

theorem lexLe_antisymm {p q : Point2D} (hpq : lexLe p q) (hqp : lexLe q p) : p = q := by
  rw [point2D_ext_iff]
  rcases hpq with h1 | ⟨hx1, hy1⟩ <;> rcases hqp with h2 | ⟨hx2, hy2⟩
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd (hx2 ▸ h1) (lt_irrefl _)
  · exact absurd (hx1 ▸ h2) (lt_irrefl _)
  · exact ⟨hx1, le_antisymm hy1 hy2⟩

theorem lexLe_total (p q : Point2D) : lexLe p q ∨ lexLe q p := by
  rcases lt_trichotomy (p 0) (q 0) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (p 1) (q 1) with hy | hy
    · exact Or.inl (Or.inr ⟨h, hy⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hy⟩)
  · exact Or.inr (Or.inl h)

theorem lexLt_iff_lexLe_and_ne {p q : Point2D} : lexLt p q ↔ lexLe p q ∧ p ≠ q := by
  constructor
  · rintro (h | ⟨hx, hy⟩)
    · exact ⟨Or.inl h, fun heq ↦ ne_of_lt h (congrArg (fun v : Point2D ↦ v 0) heq)⟩
    · exact ⟨Or.inr ⟨hx, hy.le⟩, fun heq ↦ ne_of_lt hy (congrArg (fun v : Point2D ↦ v 1) heq)⟩
  · rintro ⟨h | ⟨hx, hy⟩, hne⟩
    · exact Or.inl h
    · refine Or.inr ⟨hx, lt_of_le_of_ne hy ?_⟩
      intro hy'
      exact hne (point2D_ext_iff.mpr ⟨hx, hy'⟩)

theorem lexLt_irrefl (p : Point2D) : ¬ lexLt p p := fun h ↦ (lexLt_iff_lexLe_and_ne.mp h).2 rfl

theorem lexLt_trans {p q r : Point2D} (hpq : lexLt p q) (hqr : lexLt q r) : lexLt p r := by
  rw [lexLt_iff_lexLe_and_ne] at hpq hqr ⊢
  refine ⟨lexLe_trans hpq.1 hqr.1, fun hpr ↦ ?_⟩
  subst hpr
  exact hpq.2 (lexLe_antisymm hpq.1 hqr.1)

theorem lexLt_asymm {p q : Point2D} (hpq : lexLt p q) : ¬ lexLt q p :=
  fun hqp ↦ lexLt_irrefl p (lexLt_trans hpq hqp)

theorem lexLt_or_eq_or_gt (p q : Point2D) : lexLt p q ∨ p = q ∨ lexLt q p := by
  by_cases h : p = q
  · exact Or.inr (Or.inl h)
  · rcases lexLe_total p q with hle | hle
    · exact Or.inl (lexLt_iff_lexLe_and_ne.mpr ⟨hle, h⟩)
    · exact Or.inr (Or.inr (lexLt_iff_lexLe_and_ne.mpr ⟨hle, Ne.symm h⟩))

theorem lexLe_iff_not_lexLt {p q : Point2D} : lexLe p q ↔ ¬ lexLt q p := by
  constructor
  · intro hpq hqp
    rw [lexLt_iff_lexLe_and_ne] at hqp
    exact hqp.2 (lexLe_antisymm hqp.1 hpq)
  · intro h
    rcases lexLe_total p q with hle | hle
    · exact hle
    · by_cases heq : q = p
      · subst heq; exact lexLe_refl q
      · exact absurd (lexLt_iff_lexLe_and_ne.mpr ⟨hle, heq⟩) h

theorem lexLt_neg_iff {p q : Point2D} : lexLt (-p) (-q) ↔ lexLt q p := by
  simp only [lexLt, PiLp.neg_apply, neg_lt_neg_iff, neg_inj]
  constructor
  · rintro (h | ⟨hx, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx.symm, hy⟩
  · rintro (h | ⟨hx, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx.symm, hy⟩

theorem lexLe_neg_iff {p q : Point2D} : lexLe (-p) (-q) ↔ lexLe q p := by
  rw [lexLe_iff_not_lexLt, lexLe_iff_not_lexLt, lexLt_neg_iff]

/-- Every nonempty finite set of planar points has a unique lexicographically smallest point. -/
theorem existsUnique_leftmost {P : Finset Point2D} (hP : P.Nonempty) :
    ∃! p ∈ P, ∀ q ∈ P, lexLe p q := by
  classical
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, ⟨by simp, fun q hq ↦ ?_⟩, fun y hy ↦ by simpa using hy.1⟩
    simp only [Finset.mem_singleton] at hq
    rw [hq]; exact lexLe_refl a
  | cons a s has hs ih =>
    rcases ih with ⟨m, ⟨hm, hmin⟩, huniq⟩
    rcases lexLe_total a m with ham | hma
    · refine ⟨a, ⟨by simp, fun q hq ↦ ?_⟩, fun y ⟨hy, hymin⟩ ↦ ?_⟩
      · rcases Finset.mem_cons.mp hq with hqa | hqs
        · rw [hqa]; exact lexLe_refl a
        · exact lexLe_trans ham (hmin q hqs)
      · exact lexLe_antisymm (hymin a (by simp))
          (by rcases Finset.mem_cons.mp hy with hya | hys
              · rw [hya]; exact lexLe_refl a
              · exact lexLe_trans ham (hmin y hys))
    · refine ⟨m, ⟨Finset.mem_cons_of_mem hm, fun q hq ↦ ?_⟩, fun y ⟨hy, hymin⟩ ↦ ?_⟩
      · rcases Finset.mem_cons.mp hq with hqa | hqs
        · rw [hqa]; exact hma
        · exact hmin q hqs
      · exact lexLe_antisymm (hymin m (Finset.mem_cons_of_mem hm))
          (by rcases Finset.mem_cons.mp hy with hya | hys
              · rw [hya]; exact hma
              · exact hmin y hys)

/-- Every nonempty finite set of planar points has a unique lexicographically largest point. -/
theorem existsUnique_rightmost {P : Finset Point2D} (hP : P.Nonempty) :
    ∃! p ∈ P, ∀ q ∈ P, lexLe q p := by
  classical
  have hneg : (P.image (fun p ↦ -p)).Nonempty := hP.image _
  rcases existsUnique_leftmost hneg with ⟨m, ⟨hm, hmin⟩, huniq⟩
  rcases Finset.mem_image.mp hm with ⟨r, hrP, rfl⟩
  refine ⟨r, ⟨hrP, fun q hq ↦ ?_⟩, fun y ⟨hy, hymax⟩ ↦ ?_⟩
  · exact lexLe_neg_iff.mp (hmin (-q) (Finset.mem_image_of_mem _ hq))
  · have hmy : -y = -r := huniq (-y) ⟨Finset.mem_image_of_mem _ hy, fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
      exact lexLe_neg_iff.mpr (hymax q hq)⟩
    exact neg_inj.mp hmy

/-- The unique lexicographically leftmost point of a nonempty finite planar point set. -/
noncomputable def leftmost (P : Finset Point2D) (hP : P.Nonempty) : Point2D :=
  (existsUnique_leftmost hP).choose

/-- The unique lexicographically rightmost point of a nonempty finite planar point set. -/
noncomputable def rightmost (P : Finset Point2D) (hP : P.Nonempty) : Point2D :=
  (existsUnique_rightmost hP).choose

theorem leftmost_mem {P : Finset Point2D} (hP : P.Nonempty) : leftmost P hP ∈ P :=
  (existsUnique_leftmost hP).choose_spec.1.1

theorem leftmost_le {P : Finset Point2D} (hP : P.Nonempty) {q : Point2D} (hq : q ∈ P) :
    lexLe (leftmost P hP) q :=
  (existsUnique_leftmost hP).choose_spec.1.2 q hq

theorem eq_leftmost_of_le {P : Finset Point2D} (hP : P.Nonempty) {p : Point2D}
    (hp : p ∈ P) (hle : ∀ q ∈ P, lexLe p q) : p = leftmost P hP :=
  (existsUnique_leftmost hP).choose_spec.2 p ⟨hp, hle⟩

theorem rightmost_mem {P : Finset Point2D} (hP : P.Nonempty) : rightmost P hP ∈ P :=
  (existsUnique_rightmost hP).choose_spec.1.1

theorem le_rightmost {P : Finset Point2D} (hP : P.Nonempty) {q : Point2D} (hq : q ∈ P) :
    lexLe q (rightmost P hP) :=
  (existsUnique_rightmost hP).choose_spec.1.2 q hq

theorem eq_rightmost_of_ge {P : Finset Point2D} (hP : P.Nonempty) {p : Point2D}
    (hp : p ∈ P) (hge : ∀ q ∈ P, lexLe q p) : p = rightmost P hP :=
  (existsUnique_rightmost hP).choose_spec.2 p ⟨hp, hge⟩

/-- The leftmost point always lies on the boundary of $\mathrm{CH}(P)$. -/
theorem leftmost_mem_hullVertices {P : Finset Point2D} (hP : P.Nonempty) :
    leftmost P hP ∈ hullVertices P := by
  rw [mem_hullVertices_iff]
  refine ⟨leftmost_mem hP, subset_closure (subset_convexHull ℝ _ (leftmost_mem hP)), ?_⟩
  intro hint
  rcases mem_interior_ball_iff.mp hint with ⟨ε, hε, hball⟩
  let q : Point2D := leftmost P hP - mkPoint (ε / 2) 0
  have hq : q ∈ convexHullRegion P := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hε)]
    linarith)
  have hmin : ∀ x ∈ convexHullRegion P, leftmost P hP 0 ≤ x 0 := by
    have hconv : Convex ℝ {x : Point2D | leftmost P hP 0 ≤ x 0} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc leftmost P hP 0 = (a + b) * leftmost P hP 0 := by rw [hab, one_mul]
        _ = a * leftmost P hP 0 + b * leftmost P hP 0 := add_mul a b _
        _ ≤ a * x 0 + b * y 0 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
    have hsub : (P : Set Point2D) ⊆ {x : Point2D | leftmost P hP 0 ≤ x 0} := by
      intro x hx
      rcases leftmost_le hP (Finset.mem_coe.mp hx) with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    exact convexHull_min hsub hconv
  have hq0 := hmin q hq
  simp [q] at hq0
  linarith

/-- The rightmost point always lies on the boundary of $\mathrm{CH}(P)$. -/
theorem rightmost_mem_hullVertices {P : Finset Point2D} (hP : P.Nonempty) :
    rightmost P hP ∈ hullVertices P := by
  rw [mem_hullVertices_iff]
  refine ⟨rightmost_mem hP, subset_closure (subset_convexHull ℝ _ (rightmost_mem hP)), ?_⟩
  intro hint
  rcases mem_interior_ball_iff.mp hint with ⟨ε, hε, hball⟩
  let q : Point2D := rightmost P hP + mkPoint (ε / 2) 0
  have hq : q ∈ convexHullRegion P := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hε)]
    linarith)
  have hmax : ∀ x ∈ convexHullRegion P, x 0 ≤ rightmost P hP 0 := by
    have hconv : Convex ℝ {x : Point2D | x 0 ≤ rightmost P hP 0} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc a * x 0 + b * y 0 ≤ a * rightmost P hP 0 + b * rightmost P hP 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * rightmost P hP 0 := (add_mul a b _).symm
        _ = rightmost P hP 0 := by rw [hab, one_mul]
    have hsub : (P : Set Point2D) ⊆ {x : Point2D | x 0 ≤ rightmost P hP 0} := by
      intro x hx
      rcases le_rightmost hP (Finset.mem_coe.mp hx) with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    exact convexHull_min hsub hconv
  have hq0 := hmax q hq
  simp [q] at hq0
  linarith

/-- Clockwise slope key around `o`: `⊤` for vertical points (`p 0 = o 0`), else
`(p 1 - o 1) / (p 0 - o 0)`. -/
noncomputable def cwSlopeKey (o p : Point2D) : WithTop ℝ := by
  classical
  exact if p 0 = o 0 then ⊤ else ((p 1 - o 1) / (p 0 - o 0) : ℝ)

/-- Total linear order on `Point2D` sorting by decreasing slope around `o`, breaking ties
lexicographically. On any general-position set with leftmost point `o`, this coincides with
clockwise angular order (`orient o p q ≤ 0`). -/
def cwOrderLe (o p q : Point2D) : Prop :=
  cwSlopeKey o q < cwSlopeKey o p ∨ (cwSlopeKey o q = cwSlopeKey o p ∧ lexLe p q)

theorem cwOrderLe_refl (o p : Point2D) : cwOrderLe o p p :=
  Or.inr ⟨rfl, lexLe_refl p⟩

/-- Strictly larger clockwise slope key around `o` implies `cwOrderLe o p q`. -/
theorem cwOrderLe_of_lt {o p q : Point2D} (h : cwSlopeKey o q < cwSlopeKey o p) :
    cwOrderLe o p q := Or.inl h

theorem cwOrderLe_trans {o p q r : Point2D} (hpq : cwOrderLe o p q) (hqr : cwOrderLe o q r) :
    cwOrderLe o p r := by
  rcases hpq with h1 | ⟨e1, l1⟩ <;> rcases hqr with h2 | ⟨e2, l2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e2.trans e1, lexLe_trans l1 l2⟩

theorem cwOrderLe_antisymm {o p q : Point2D} (hpq : cwOrderLe o p q) (hqp : cwOrderLe o q p) :
    p = q := by
  rcases hpq with h1 | ⟨e1, l1⟩ <;> rcases hqp with h2 | ⟨e2, l2⟩
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd (e2 ▸ h1) (lt_irrefl _)
  · exact absurd (e1 ▸ h2) (lt_irrefl _)
  · exact lexLe_antisymm l1 l2

theorem cwOrderLe_total (o p q : Point2D) : cwOrderLe o p q ∨ cwOrderLe o q p := by
  rcases lt_trichotomy (cwSlopeKey o q) (cwSlopeKey o p) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lexLe_total p q with l | l
    · exact Or.inl (Or.inr ⟨h, l⟩)
    · exact Or.inr (Or.inr ⟨h.symm, l⟩)
  · exact Or.inr (Or.inl h)

/-- For `lexLt o p` and `lexLt o q`, `cwSlopeKey o q < cwSlopeKey o p` holds iff
`orient o p q < 0`. -/
theorem cwSlopeKey_lt_iff_orient_neg {o p q : Point2D} (hp : lexLt o p) (hq : lexLt o q) :
    cwSlopeKey o q < cwSlopeKey o p ↔ orient o p q < 0 := by
  classical
  unfold cwSlopeKey
  rcases hp with hpx | ⟨hpx, hpy⟩ <;> rcases hq with hqx | ⟨hqx, hqy⟩
  · have h1 : p 0 ≠ o 0 := ne_of_gt hpx
    have h2 : q 0 ≠ o 0 := ne_of_gt hqx
    simp only [h1, h2, ↓reduceIte, WithTop.coe_lt_coe]
    have dp : 0 < p 0 - o 0 := sub_pos.mpr hpx
    have dq : 0 < q 0 - o 0 := sub_pos.mpr hqx
    rw [div_lt_div_iff₀ dq dp]
    simp only [orient]
    constructor <;> intro h <;> linarith
  · have hq0 : q 0 = o 0 := hqx.symm
    simp only [hq0, ↓reduceIte, not_top_lt, false_iff, not_lt]
    have : orient o p q = (p 0 - o 0) * (q 1 - o 1) := by
      simp only [orient, hq0]; ring
    rw [this]
    exact mul_nonneg (sub_pos.mpr hpx).le (sub_pos.mpr hqy).le
  · have hp0 : p 0 = o 0 := hpx.symm
    have h2 : q 0 ≠ o 0 := ne_of_gt hqx
    simp only [hp0, h2, ↓reduceIte, WithTop.coe_lt_top, true_iff]
    have : orient o p q = -((p 1 - o 1) * (q 0 - o 0)) := by
      simp only [orient, hp0]; ring
    rw [this]
    exact neg_lt_zero.mpr (mul_pos (sub_pos.mpr hpy) (sub_pos.mpr hqx))
  · have hp0 : p 0 = o 0 := hpx.symm
    have hq0 : q 0 = o 0 := hqx.symm
    simp only [hp0, hq0, ↓reduceIte, lt_self_iff_false, false_iff, not_lt]
    simp only [orient, hp0, hq0, sub_self, zero_mul, mul_zero, le_rfl]

theorem orient_le_zero_of_cwOrderLe {o p q : Point2D} (hp : lexLt o p) (hq : lexLt o q)
    (h : cwOrderLe o p q) : orient o p q ≤ 0 := by
  rcases h with hlt | ⟨heq, _⟩
  · exact ((cwSlopeKey_lt_iff_orient_neg hp hq).mp hlt).le
  · have h1 : ¬ orient o p q < 0 := by
      rw [← cwSlopeKey_lt_iff_orient_neg hp hq, heq]; exact lt_irrefl _
    have h2 : ¬ orient o q p < 0 := by
      rw [← cwSlopeKey_lt_iff_orient_neg hq hp, heq]; exact lt_irrefl _
    rw [orient_swap_bc] at h2
    linarith

/-- Canonical clockwise cyclic listing of `hullVertices P` starting from `leftmost P`
(`main.tex:228-231`). -/
noncomputable def canonicalHullOrder (P : Finset Point2D) : List Point2D := by
  classical
  exact if hP : P.Nonempty then
    let o := leftmost P hP
    let rest := (hullVertices P).erase o
    have : IsTrans Point2D (cwOrderLe o) := ⟨fun _ _ _ ↦ cwOrderLe_trans⟩
    have : Std.Antisymm (cwOrderLe o) := ⟨fun _ _ ↦ cwOrderLe_antisymm⟩
    have : Std.Total (cwOrderLe o) := ⟨cwOrderLe_total o⟩
    o :: rest.sort (cwOrderLe o)
  else
    []

theorem canonicalHullOrder_nodup (P : Finset Point2D) :
    (canonicalHullOrder P).Nodup := by
  classical
  unfold canonicalHullOrder
  split_ifs with hne
  · let o := leftmost P hne
    have : IsTrans Point2D (cwOrderLe o) := ⟨fun _ _ _ ↦ cwOrderLe_trans⟩
    have : Std.Antisymm (cwOrderLe o) := ⟨fun _ _ ↦ cwOrderLe_antisymm⟩
    have : Std.Total (cwOrderLe o) := ⟨cwOrderLe_total o⟩
    refine List.nodup_cons.mpr ⟨?_, Finset.sort_nodup _ _⟩
    intro hmem
    have ho : o ∈ (hullVertices P).erase o := (Finset.mem_sort (cwOrderLe o)).mp hmem
    exact (Finset.mem_erase.mp ho).1 rfl
  · exact List.nodup_nil

theorem mem_canonicalHullOrder_iff {P : Finset Point2D} {p : Point2D} :
    p ∈ canonicalHullOrder P ↔ p ∈ hullVertices P := by
  classical
  unfold canonicalHullOrder
  split_ifs with hne
  · let o := leftmost P hne
    have : IsTrans Point2D (cwOrderLe o) := ⟨fun _ _ _ ↦ cwOrderLe_trans⟩
    have : Std.Antisymm (cwOrderLe o) := ⟨fun _ _ ↦ cwOrderLe_antisymm⟩
    have : Std.Total (cwOrderLe o) := ⟨cwOrderLe_total o⟩
    simp only [List.mem_cons]
    rw [Finset.mem_sort, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hp⟩)
      · exact leftmost_mem_hullVertices hne
      · exact hp
    · intro hp
      by_cases h : p = o
      · exact Or.inl h
      · exact Or.inr ⟨h, hp⟩
  · have hP0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hP0
    simp [hullVertices]

theorem length_canonicalHullOrder (P : Finset Point2D) :
    (canonicalHullOrder P).length = (hullVertices P).card := by
  classical
  have h1 : (canonicalHullOrder P).toFinset = hullVertices P := by
    ext x
    simp [mem_canonicalHullOrder_iff]
  rw [← h1, List.toFinset_card_of_nodup (canonicalHullOrder_nodup P)]

theorem canonicalHullOrder_head {P : Finset Point2D} (hP : P.Nonempty) :
    (canonicalHullOrder P).head? = some (leftmost P hP) := by
  classical
  simp [canonicalHullOrder, hP]

/-- `canonicalHullOrder` of the empty set is `[]`. -/
theorem canonicalHullOrder_empty : canonicalHullOrder ∅ = [] := by
  classical
  simp [canonicalHullOrder]

/-- The tail of `canonicalHullOrder P` is sorted by `cwOrderLe (leftmost P hP)`. -/
theorem canonicalHullOrder_tail_pairwise {P : Finset Point2D} (hP : P.Nonempty) :
    (canonicalHullOrder P).tail.Pairwise (cwOrderLe (leftmost P hP)) := by
  classical
  have : IsTrans Point2D (cwOrderLe (leftmost P hP)) := ⟨fun _ _ _ ↦ cwOrderLe_trans⟩
  have : Std.Antisymm (cwOrderLe (leftmost P hP)) := ⟨fun _ _ ↦ cwOrderLe_antisymm⟩
  have : Std.Total (cwOrderLe (leftmost P hP)) := ⟨cwOrderLe_total _⟩
  unfold canonicalHullOrder
  rw [dite_eq_left hP]
  exact Finset.pairwise_sort _ _

end Papers.arxiv_2505_01194
