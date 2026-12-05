module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Manuilov (V. Manuilov), "Inverse semigroup of metrics on a double is fundamental",
arXiv:2512.14918v1 (2025), https://arxiv.org/abs/2512.14918v1. Original paper copyright (c) 2025
Vladimir Manuilov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2512_14918.HalfLineHomeomorph

/-!
# The Inverse Semigroup of Coarse Equivalence Classes of Metrics on a Double

Formalization of the set $\mathcal{M}(X)$ of metrics on a double $X \times \{0, 1\}$ of a metric
space $X$, coarse equivalence $d_1 \sim d_2$ via homeomorphisms of $[0, \infty)$, the quotient
$M(X) = \mathcal{M}(X) / {\sim}$, its inverse monoid-with-zero structure under the infimum
composition formula, and the geometric characterization of its natural partial order
(`arXiv:2512.14918v1`, lines 124--151).

## Main declarations

- `DoubleMetric`: metrics on `X × Bool` restricting to `dist` on both copies and separated by a
  positive gap between `X × {false}` and `X × {true}`.
- `DoubleMetric.cross`, `DoubleMetric.ofCross`, `DoubleMetric.star`, `DoubleMetric.comp`,
  `DoubleMetric.one`, `DoubleMetric.zeroAt`: cross-copy distance, canonical builder, involution,
  infimum composition, multiplicative identity, and basepoint zero.
- `DoubleMetric.abs_cross_sub_cross_le`, `DoubleMetric.continuous_cross`: Lipschitz bound and
  continuity of cross-copy distance on `X × X`.
- `DoubleMetric.CoarseEquiv`, `DoubleMetric.coarseSetoid`, `DoubleMetricQuotient`,
  `DoubleMetricQuotient.mk`: coarse equivalence on $\mathcal{M}(X)$ and the quotient $M(X)$.
- `DoubleMetricQuotient.instInverseSemigroup`, `DoubleMetricQuotient.instMonoidWithZero`:
  inverse monoid-with-zero structure on $M(X)$.
- `DoubleMetricQuotient.naturalLE_iff`: geometric characterization
  `[d] ⪯ [b] ↔ ∃ φ : [0, ∞) ≃ₜ [0, ∞), ∀ x y, b(x, y') ≤ φ(d(x, y'))`.
- `DoubleMetricQuotient.reflectionReal`, `DoubleMetricQuotient.zero_ne_one_real`,
  `DoubleMetricQuotient.not_isIdempotentElem_reflectionReal`: nontriviality and non-idempotent
  witnesses on `ℝ`.

## Source correspondence

- `Semigroup_fundamental.tex` (`arXiv:2512.14918v1`,
  lines 124–151, Eq. `\label{composition}`): definitions of $\mathcal{M}(X)$, coarse equivalence,
  $M(X) = \mathcal{M}(X) / {\sim}$, composition formula `(1)`, inverse monoid-with-zero structure
  on $M(X)$, and geometric characterization of the natural partial order on $M(X)$.

## Formalization notes

None for the material formalized in this module; see `Papers/arxiv_2512_14918/README.md`
(`## Formalization Notes`) for statement discrepancies in later sections of the source.
-/

@[expose] public section

namespace Papers.arxiv_2512_14918

open Filter Set

section DoubleMetricDefs

/-- A metric on the double `X × Bool` of a metric space `X` whose restriction to each copy
`X × {false}` and `X × {true}` equals `dist` on `X`, and such that the distance between the two
copies is bounded below by a positive constant. -/
structure DoubleMetric (X : Type*) [MetricSpace X] where
  /-- The underlying metric space structure on `X × Bool`. -/
  toMetricSpace : MetricSpace (X × Bool)
  /-- Restriction to the first copy `X × {false}` coincides with `dist` on `X`. -/
  dist_false_false :
    ∀ x y : X, @dist (X × Bool) toMetricSpace.toDist (x, false) (y, false) = dist x y
  /-- Restriction to the second copy `X × {true}` coincides with `dist` on `X`. -/
  dist_true_true :
    ∀ x y : X, @dist (X × Bool) toMetricSpace.toDist (x, true) (y, true) = dist x y
  /-- Uniform positive separation between the two copies `X × {false}` and `X × {true}`. -/
  pos_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : X,
      c ≤ @dist (X × Bool) toMetricSpace.toDist (x, false) (y, true)

namespace DoubleMetric

section BasicAPI

variable {X : Type*} [MetricSpace X]

/-- Cross-copy distance `d(x, y')` between `(x, false)` and `(y, true)`. -/
def cross (d : DoubleMetric X) (x y : X) : ℝ :=
  @dist (X × Bool) d.toMetricSpace.toDist (x, false) (y, true)

lemma cross_def (d : DoubleMetric X) (x y : X) :
    d.cross x y = @dist (X × Bool) d.toMetricSpace.toDist (x, false) (y, true) := rfl

/-- Cross-copy distance is nonnegative. -/
theorem cross_nonneg (d : DoubleMetric X) (x y : X) : 0 ≤ d.cross x y := by
  let _ : MetricSpace (X × Bool) := d.toMetricSpace
  exact dist_nonneg

/-- Cross-copy distance belongs to `Set.Ici (0 : ℝ)`. -/
lemma cross_mem_ici (d : DoubleMetric X) (x y : X) : d.cross x y ∈ Set.Ici (0 : ℝ) :=
  Set.mem_Ici.mpr (d.cross_nonneg x y)

/-- Cross-copy distance is bounded below by a uniform positive constant. -/
theorem pos_gap_cross (d : DoubleMetric X) : ∃ c : ℝ, 0 < c ∧ ∀ x y : X, c ≤ d.cross x y :=
  d.pos_gap

/-- Cross-copy distance is strictly positive. -/
theorem cross_pos (d : DoubleMetric X) (x y : X) : 0 < d.cross x y := by
  obtain ⟨c, hc, hle⟩ := d.pos_gap
  exact hc.trans_le (hle x y)

/-- Left triangle inequality `d(x, y') ≤ d_X(x, z) + d(z, y')`. -/
theorem cross_le_dist_add_cross (d : DoubleMetric X) (x z y : X) :
    d.cross x y ≤ dist x z + d.cross z y := by
  let _ : MetricSpace (X × Bool) := d.toMetricSpace
  calc d.cross x y = dist (x, false) (y, true) := rfl
    _ ≤ dist (x, false) (z, false) + dist (z, false) (y, true) := dist_triangle _ _ _
    _ = dist x z + d.cross z y := by rw [d.dist_false_false]; rfl

/-- Right triangle inequality `d(x, y') ≤ d(x, w') + d_X(w, y)`. -/
theorem cross_le_cross_add_dist (d : DoubleMetric X) (x y w : X) :
    d.cross x y ≤ d.cross x w + dist w y := by
  let _ : MetricSpace (X × Bool) := d.toMetricSpace
  calc d.cross x y = dist (x, false) (y, true) := rfl
    _ ≤ dist (x, false) (w, true) + dist (w, true) (y, true) := dist_triangle _ _ _
    _ = d.cross x w + dist w y := by rw [d.dist_true_true]; rfl

/-- Lipschitz-type bound `|d(x₁, y₁') - d(x₂, y₂')| ≤ d_X(x₁, x₂) + d_X(y₁, y₂)`. -/
theorem abs_cross_sub_cross_le (d : DoubleMetric X) (x₁ y₁ x₂ y₂ : X) :
    |d.cross x₁ y₁ - d.cross x₂ y₂| ≤ dist x₁ x₂ + dist y₁ y₂ := by
  have h1 : d.cross x₁ y₁ - d.cross x₂ y₂ ≤ dist x₁ x₂ + dist y₁ y₂ := by
    have hL := d.cross_le_dist_add_cross x₁ x₂ y₁
    have hR := d.cross_le_cross_add_dist x₂ y₁ y₂
    rw [dist_comm y₂ y₁] at hR
    linarith
  have h2 : d.cross x₂ y₂ - d.cross x₁ y₁ ≤ dist x₁ x₂ + dist y₁ y₂ := by
    have hL := d.cross_le_dist_add_cross x₂ x₁ y₂
    have hR := d.cross_le_cross_add_dist x₁ y₂ y₁
    rw [dist_comm x₂ x₁] at hL
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Cross-copy distance `(x, y) ↦ d.cross x y` is continuous on `X × X`. -/
theorem continuous_cross (d : DoubleMetric X) :
    Continuous (fun p : X × X ↦ d.cross p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq] at hq
  have hq1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
  have hq2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
  rw [Real.dist_eq]
  exact (d.abs_cross_sub_cross_le q.1 q.2 p.1 p.2).trans_lt (by linarith)

/-- Left copy separation inequality `d_X(x, z) ≤ d(x, y') + d(z, y')`. -/
theorem dist_le_cross_add_cross_right (d : DoubleMetric X) (x z y : X) :
    dist x z ≤ d.cross x y + d.cross z y := by
  let _ : MetricSpace (X × Bool) := d.toMetricSpace
  calc dist x z = dist (x, false) (z, false) := (d.dist_false_false x z).symm
    _ ≤ dist (x, false) (y, true) + dist (y, true) (z, false) := dist_triangle _ _ _
    _ = d.cross x y + d.cross z y := by rw [dist_comm (y, true) (z, false)]; rfl

/-- Right copy separation inequality `d_X(y, w) ≤ d(x, y') + d(x, w')`. -/
theorem dist_le_cross_add_cross_left (d : DoubleMetric X) (x y w : X) :
    dist y w ≤ d.cross x y + d.cross x w := by
  let _ : MetricSpace (X × Bool) := d.toMetricSpace
  calc dist y w = dist (y, true) (w, true) := (d.dist_true_true y w).symm
    _ ≤ dist (y, true) (x, false) + dist (x, false) (w, true) := dist_triangle _ _ _
    _ = d.cross x y + d.cross x w := by rw [dist_comm (y, true) (x, false)]; rfl

/-- Two metrics on a double coincide iff their cross-copy distances coincide everywhere. -/
@[ext] theorem ext {d₁ d₂ : DoubleMetric X} (h : ∀ x y : X, d₁.cross x y = d₂.cross x y) :
    d₁ = d₂ := by
  have hdist : d₁.toMetricSpace.toDist = d₂.toMetricSpace.toDist := by
    let m₁ := d₁.toMetricSpace
    let m₂ := d₂.toMetricSpace
    ext ⟨x, b₁⟩ ⟨y, b₂⟩
    cases b₁ <;> cases b₂
    · exact (d₁.dist_false_false x y).trans (d₂.dist_false_false x y).symm
    · exact h x y
    · exact (@dist_comm _ m₁.toPseudoMetricSpace (x, true) (y, false)).trans
        ((h y x).trans (@dist_comm _ m₂.toPseudoMetricSpace (y, false) (x, true)))
    · exact (d₁.dist_true_true x y).trans (d₂.dist_true_true x y).symm
  cases d₁; cases d₂; congr; exact MetricSpace.ext hdist

/-- Raw distance function on `X × Bool` induced by a cross-copy distance `cross`. -/
def rawDoubleDist (cross : X → X → ℝ) : (X × Bool) → (X × Bool) → ℝ
  | (x, false), (y, false) => dist x y
  | (x, true), (y, true) => dist x y
  | (x, false), (y, true) => cross x y
  | (x, true), (y, false) => cross y x

/-- Canonical constructor of a `DoubleMetric X` from a cross-copy distance function `cross`
satisfying the four cross-copy triangle inequalities and a uniform positive lower bound. -/
def ofCross (cross : X → X → ℝ) {c : ℝ} (hc : 0 < c) (hgap : ∀ x y : X, c ≤ cross x y)
    (htri1 : ∀ x z y : X, cross x y ≤ dist x z + cross z y)
    (htri2 : ∀ x y w : X, cross x y ≤ cross x w + dist w y)
    (htri3 : ∀ x z y : X, dist x z ≤ cross x y + cross z y)
    (htri4 : ∀ x y w : X, dist y w ≤ cross x y + cross x w) : DoubleMetric X where
  toMetricSpace :=
    { dist := rawDoubleDist cross
      dist_self := fun ⟨x, b⟩ ↦ by cases b <;> simp [rawDoubleDist]
      dist_comm := fun ⟨x, b₁⟩ ⟨y, b₂⟩ ↦ by
        cases b₁ <;> cases b₂ <;> simp [rawDoubleDist, dist_comm]
      dist_triangle := fun ⟨x, b₁⟩ ⟨y, b₂⟩ ⟨z, b₃⟩ ↦ by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [rawDoubleDist]
        · exact dist_triangle x y z
        · exact htri1 x y z
        · linarith [htri3 x z y]
        · linarith [htri2 x z y]
        · rw [dist_comm y z]; linarith [htri1 z y x]
        · linarith [htri4 y x z]
        · rw [dist_comm x y]; linarith [htri2 z x y]
        · exact dist_triangle x y z
      eq_of_dist_eq_zero := fun {p q} h ↦ by
        rcases p with ⟨x, b₁⟩; rcases q with ⟨y, b₂⟩
        cases b₁ <;> cases b₂ <;> simp only [rawDoubleDist] at h
        · exact Prod.ext (eq_of_dist_eq_zero h) rfl
        · exfalso; linarith [hgap x y]
        · exfalso; linarith [hgap y x]
        · exact Prod.ext (eq_of_dist_eq_zero h) rfl }
  dist_false_false _ _ := rfl
  dist_true_true _ _ := rfl
  pos_gap := ⟨c, hc, hgap⟩

/-- Cross-copy evaluation of `DoubleMetric.ofCross`. -/
@[simp, grind =] theorem cross_ofCross (cross : X → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x y : X, c ≤ cross x y)
    (htri1 : ∀ x z y : X, cross x y ≤ dist x z + cross z y)
    (htri2 : ∀ x y w : X, cross x y ≤ cross x w + dist w y)
    (htri3 : ∀ x z y : X, dist x z ≤ cross x y + cross z y)
    (htri4 : ∀ x y w : X, dist y w ≤ cross x y + cross x w) (x y : X) :
    (ofCross cross hc hgap htri1 htri2 htri3 htri4).cross x y = cross x y := rfl

end BasicAPI

section Operations

variable {X : Type*} [MetricSpace X]

/-- Sheet-swap involution `d*(x, y') = d(y, x')` on `DoubleMetric X`. -/
noncomputable def star (d : DoubleMetric X) : DoubleMetric X :=
  let c := Classical.choose d.pos_gap
  have hc : 0 < c := (Classical.choose_spec d.pos_gap).1
  have hgap : ∀ x y : X, c ≤ d.cross y x := fun x y ↦ (Classical.choose_spec d.pos_gap).2 y x
  ofCross (fun x y ↦ d.cross y x) hc hgap
    (fun x z y ↦ by rw [add_comm, dist_comm x z]; exact d.cross_le_cross_add_dist y x z)
    (fun x y w ↦ by rw [add_comm, dist_comm w y]; exact d.cross_le_dist_add_cross y w x)
    (fun x z y ↦ d.dist_le_cross_add_cross_left y x z)
    (fun x y w ↦ d.dist_le_cross_add_cross_right y w x)

/-- Cross-copy distance of `d.star`. -/
@[simp, grind =] theorem cross_star (d : DoubleMetric X) (x y : X) :
    d.star.cross x y = d.cross y x := rfl

/-- The infimum defining `DoubleMetric.comp` is bounded below by the sum of the positive gaps. -/
lemma comp_bddBelow (d₁ d₂ : DoubleMetric X) (x y : X) :
    BddBelow (Set.range fun u : X ↦ d₁.cross x u + d₂.cross u y) := by
  obtain ⟨c₁, hc₁, h₁⟩ := d₁.pos_gap_cross
  obtain ⟨c₂, hc₂, h₂⟩ := d₂.pos_gap_cross
  exact ⟨c₁ + c₂, by rintro _ ⟨u, rfl⟩; exact add_le_add (h₁ x u) (h₂ u y)⟩

/-- Infimum composition `(d₁ d₂)(x, y') = ⨅ u, (d₁(x, u') + d₂(u, y'))` on `DoubleMetric X`
(with the unique empty double metric when `X` is empty). -/
noncomputable def comp (d₁ d₂ : DoubleMetric X) : DoubleMetric X := by
  classical
  exact if hX : Nonempty X then
    let c₁ := Classical.choose d₁.pos_gap_cross
    let c₂ := Classical.choose d₂.pos_gap_cross
    have hc₁ : 0 < c₁ := (Classical.choose_spec d₁.pos_gap_cross).1
    have h₁ : ∀ x y : X, c₁ ≤ d₁.cross x y := (Classical.choose_spec d₁.pos_gap_cross).2
    have hc₂ : 0 < c₂ := (Classical.choose_spec d₂.pos_gap_cross).1
    have h₂ : ∀ x y : X, c₂ ≤ d₂.cross x y := (Classical.choose_spec d₂.pos_gap_cross).2
    ofCross (fun x y ↦ ⨅ u : X, d₁.cross x u + d₂.cross u y) (add_pos hc₁ hc₂)
      (fun x y ↦ le_ciInf fun u ↦ add_le_add (h₁ x u) (h₂ u y))
      (fun x z y ↦ by
        have hsub : (⨅ v : X, d₁.cross x v + d₂.cross v y) - dist x z ≤
            ⨅ u : X, d₁.cross z u + d₂.cross u y :=
          le_ciInf fun u ↦ by
            have hv := ciInf_le (comp_bddBelow d₁ d₂ x y) u
            linarith [d₁.cross_le_dist_add_cross x z u]
        linarith)
      (fun x y w ↦ by
        have hsub : (⨅ v : X, d₁.cross x v + d₂.cross v y) - dist w y ≤
            ⨅ u : X, d₁.cross x u + d₂.cross u w :=
          le_ciInf fun u ↦ by
            have hv := ciInf_le (comp_bddBelow d₁ d₂ x y) u
            linarith [d₂.cross_le_cross_add_dist u y w]
        linarith)
      (fun x z y ↦ by
        have hstep : ∀ u : X,
            dist x z - (d₁.cross x u + d₂.cross u y) ≤
              ⨅ v : X, d₁.cross z v + d₂.cross v y := fun u ↦ le_ciInf fun v ↦ by
          have htri : dist x z ≤ d₁.cross x u + dist u v + d₁.cross z v := by
            let _ : MetricSpace (X × Bool) := d₁.toMetricSpace
            calc dist x z = dist (x, false) (z, false) := (d₁.dist_false_false x z).symm
              _ ≤ dist (x, false) (u, true) + dist (u, true) (v, true) +
                    dist (v, true) (z, false) := dist_triangle4 _ _ _ _
              _ = d₁.cross x u + dist u v + d₁.cross z v := by
                  rw [d₁.dist_true_true, dist_comm (v, true) (z, false)]; rfl
          have huv : dist u v ≤ d₂.cross u y + d₂.cross v y :=
            d₂.dist_le_cross_add_cross_right u v y
          linarith
        have hstep2 : dist x z - (⨅ v : X, d₁.cross z v + d₂.cross v y) ≤
            ⨅ u : X, d₁.cross x u + d₂.cross u y :=
          le_ciInf fun u ↦ by linarith [hstep u]
        linarith)
      (fun x y w ↦ by
        have hstep : ∀ u : X,
            dist y w - (d₁.cross x u + d₂.cross u y) ≤
              ⨅ v : X, d₁.cross x v + d₂.cross v w := fun u ↦ le_ciInf fun v ↦ by
          have htri : dist y w ≤ d₂.cross u y + dist u v + d₂.cross v w := by
            let _ : MetricSpace (X × Bool) := d₂.toMetricSpace
            calc dist y w = dist (y, true) (w, true) := (d₂.dist_true_true y w).symm
              _ ≤ dist (y, true) (u, false) + dist (u, false) (v, false) +
                    dist (v, false) (w, true) := dist_triangle4 _ _ _ _
              _ = d₂.cross u y + dist u v + d₂.cross v w := by
                  rw [d₂.dist_false_false, dist_comm (y, true) (u, false)]; rfl
          have huv : dist u v ≤ d₁.cross x u + d₁.cross x v :=
            d₁.dist_le_cross_add_cross_left x u v
          linarith
        have hstep2 : dist y w - (⨅ v : X, d₁.cross x v + d₂.cross v w) ≤
            ⨅ u : X, d₁.cross x u + d₂.cross u y :=
          le_ciInf fun u ↦ by linarith [hstep u]
        linarith)
  else
    ofCross (fun x _ ↦ False.elim (hX ⟨x⟩)) zero_lt_one (fun x _ ↦ False.elim (hX ⟨x⟩))
      (fun x _ _ ↦ False.elim (hX ⟨x⟩)) (fun x _ _ ↦ False.elim (hX ⟨x⟩))
      (fun x _ _ ↦ False.elim (hX ⟨x⟩)) (fun x _ _ ↦ False.elim (hX ⟨x⟩))

/-- Cross-copy formula for `DoubleMetric.comp`. -/
@[simp, grind =] theorem cross_comp (d₁ d₂ : DoubleMetric X) (x y : X) :
    (d₁.comp d₂).cross x y = ⨅ u : X, d₁.cross x u + d₂.cross u y := by
  have : Nonempty X := ⟨x⟩
  dsimp only [comp]
  split_ifs
  rfl

variable (X) in
/-- Canonical unit double metric `d₁(x, y') = dist x y + 1` in $\mathcal{M}(X)$. -/
def one : DoubleMetric X :=
  ofCross (fun x y ↦ dist x y + 1) zero_lt_one
    (fun x y ↦ by linarith [dist_nonneg (x := x) (y := y)])
    (fun x z y ↦ by linarith [dist_triangle x z y])
    (fun x y w ↦ by linarith [dist_triangle x w y])
    (fun x z y ↦ by linarith [dist_triangle x y z, dist_comm z y])
    (fun x y w ↦ by linarith [dist_triangle y x w, dist_comm y x])

@[simp, grind =] theorem cross_one (x y : X) : (one X).cross x y = dist x y + 1 := rfl

/-- Canonical basepoint zero double metric `d₀(x, y') = dist x x₀ + 1 + dist x₀ y`. -/
def zeroAt (x₀ : X) : DoubleMetric X :=
  ofCross (fun x y ↦ dist x x₀ + 1 + dist x₀ y) zero_lt_one
    (fun x y ↦ by linarith [dist_nonneg (x := x) (y := x₀), dist_nonneg (x := x₀) (y := y)])
    (fun x z y ↦ by linarith [dist_triangle x z x₀])
    (fun x y w ↦ by linarith [dist_triangle x₀ w y])
    (fun x z y ↦ by
      linarith [dist_triangle x x₀ z, dist_comm z x₀, dist_nonneg (x := x₀) (y := y)])
    (fun x y w ↦ by
      linarith [dist_triangle y x₀ w, dist_comm y x₀, dist_nonneg (x := x) (y := x₀)])

@[simp, grind =] theorem cross_zeroAt (x₀ x y : X) :
    (zeroAt x₀).cross x y = dist x x₀ + 1 + dist x₀ y := rfl

end Operations

section CoarseEquivalence

variable {X : Type*} [MetricSpace X]

/-- Two metrics `d₁, d₂ ∈ \mathcal{M}(X)` on the double of `X` are **coarsely equivalent** if
there exists a homeomorphism `φ` of `[0, ∞)` such that
`φ⁻¹(d₁(x, y')) ≤ d₂(x, y') ≤ φ(d₁(x, y'))` for all `x, y ∈ X`. -/
def CoarseEquiv (d₁ d₂ : DoubleMetric X) : Prop :=
  ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ), ∀ x y : X,
    (φ.symm ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ) ≤ d₂.cross x y ∧
      d₂.cross x y ≤ (φ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ)

lemma coarseEquiv_def (d₁ d₂ : DoubleMetric X) :
    CoarseEquiv d₁ d₂ =
      (∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ), ∀ x y : X,
        (φ.symm ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ) ≤ d₂.cross x y ∧
          d₂.cross x y ≤ (φ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ)) := rfl

@[simp, grind =] theorem coarseEquiv_iff (d₁ d₂ : DoubleMetric X) :
    CoarseEquiv d₁ d₂ ↔
      ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ), ∀ x y : X,
        (φ.symm ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ) ≤ d₂.cross x y ∧
          d₂.cross x y ≤ (φ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ) := Iff.rfl

/-- Reflexivity of `DoubleMetric.CoarseEquiv`. -/
theorem CoarseEquiv.refl (d : DoubleMetric X) : CoarseEquiv d d :=
  ⟨Homeomorph.refl _, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Symmetry of `DoubleMetric.CoarseEquiv`. -/
theorem CoarseEquiv.symm {d₁ d₂ : DoubleMetric X} (h : CoarseEquiv d₁ d₂) :
    CoarseEquiv d₂ d₁ := by
  obtain ⟨φ, hφ⟩ := h
  let ψ := HalfLineHomeomorph.addIciZero φ φ.symm
  refine ⟨ψ, fun x y ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hφ x y
  refine ⟨?_, ?_⟩
  · refine (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ
      (hx := d₂.cross_mem_ici x y) (hy := d₁.cross_mem_ici x y)).mpr ?_
    have hnn : 0 ≤ (φ.symm ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ) :=
      Set.mem_Ici.mp (φ.symm ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩).2
    change d₂.cross x y ≤ (φ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ) +
      (φ.symm ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ)
    linarith
  · have hd₁ : d₁.cross x y ≤ (φ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ) :=
      (HalfLineHomeomorph.coe_iciZero_symm_le_iff φ
        (hx := d₁.cross_mem_ici x y) (hy := d₂.cross_mem_ici x y)).mp h1
    have hnn : 0 ≤ (φ.symm ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ) :=
      Set.mem_Ici.mp (φ.symm ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩).2
    change d₁.cross x y ≤ (φ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ) +
      (φ.symm ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ)
    linarith

/-- Transitivity of `DoubleMetric.CoarseEquiv`. -/
theorem CoarseEquiv.trans {d₁ d₂ d₃ : DoubleMetric X}
    (h₁₂ : CoarseEquiv d₁ d₂) (h₂₃ : CoarseEquiv d₂ d₃) : CoarseEquiv d₁ d₃ := by
  obtain ⟨φ₁, hφ₁⟩ := h₁₂
  obtain ⟨φ₂, hφ₂⟩ := h₂₃
  let ψ := HalfLineHomeomorph.addIciZero (φ₁.trans φ₂) (φ₂.trans φ₁)
  refine ⟨ψ, fun x y ↦ ?_⟩
  obtain ⟨a₁, b₁⟩ := hφ₁ x y
  obtain ⟨a₂, b₂⟩ := hφ₂ x y
  constructor
  · refine (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ
      (hx := d₁.cross_mem_ici x y) (hy := d₃.cross_mem_ici x y)).mpr ?_
    have hd₂ : d₁.cross x y ≤ (φ₁ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ) :=
      (HalfLineHomeomorph.coe_iciZero_symm_le_iff φ₁
        (hx := d₁.cross_mem_ici x y) (hy := d₂.cross_mem_ici x y)).mp a₁
    have hd₃ : d₂.cross x y ≤ (φ₂ ⟨d₃.cross x y, d₃.cross_mem_ici x y⟩ : ℝ) :=
      (HalfLineHomeomorph.coe_iciZero_symm_le_iff φ₂
        (hx := d₂.cross_mem_ici x y) (hy := d₃.cross_mem_ici x y)).mp a₂
    have hsub : (⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : Set.Ici (0 : ℝ)) ≤
        φ₂ ⟨d₃.cross x y, d₃.cross_mem_ici x y⟩ :=
      Subtype.coe_le_coe.mp hd₃
    have hstep : (φ₁ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ) ≤
        (φ₁ (φ₂ ⟨d₃.cross x y, d₃.cross_mem_ici x y⟩) : ℝ) :=
      Subtype.coe_le_coe.mpr (HalfLineHomeomorph.monotone_of_iciZero φ₁ hsub)
    have hnn : 0 ≤ (φ₂ (φ₁ ⟨d₃.cross x y, d₃.cross_mem_ici x y⟩) : ℝ) :=
      Set.mem_Ici.mp (φ₂ (φ₁ ⟨d₃.cross x y, d₃.cross_mem_ici x y⟩)).2
    change d₁.cross x y ≤ (φ₂ (φ₁ ⟨d₃.cross x y, d₃.cross_mem_ici x y⟩) : ℝ) +
      (φ₁ (φ₂ ⟨d₃.cross x y, d₃.cross_mem_ici x y⟩) : ℝ)
    linarith
  · have hsub : (⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : Set.Ici (0 : ℝ)) ≤
        φ₁ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ :=
      Subtype.coe_le_coe.mp b₁
    have hstep : (φ₂ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ) ≤
        (φ₂ (φ₁ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩) : ℝ) :=
      Subtype.coe_le_coe.mpr (HalfLineHomeomorph.monotone_of_iciZero φ₂ hsub)
    have hnn : 0 ≤ (φ₁ (φ₂ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩) : ℝ) :=
      Set.mem_Ici.mp (φ₁ (φ₂ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩)).2
    change d₃.cross x y ≤ (φ₂ (φ₁ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩) : ℝ) +
      (φ₁ (φ₂ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩) : ℝ)
    linarith

/-- `DoubleMetric.CoarseEquiv` is an equivalence relation on `DoubleMetric X`. -/
theorem coarseEquiv_equivalence : Equivalence (CoarseEquiv (X := X)) :=
  ⟨CoarseEquiv.refl, CoarseEquiv.symm, CoarseEquiv.trans⟩

variable (X) in
/-- Setoid of coarse equivalence on `DoubleMetric X`. -/
def coarseSetoid : Setoid (DoubleMetric X) :=
  ⟨CoarseEquiv, coarseEquiv_equivalence⟩

/-- Sheet-swap involution `DoubleMetric.star` respects `DoubleMetric.CoarseEquiv`. -/
lemma coarseEquiv_star {d₁ d₂ : DoubleMetric X} (h : CoarseEquiv d₁ d₂) :
    CoarseEquiv d₁.star d₂.star := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun x y ↦ hφ y x⟩

/-- Two double metrics are coarsely equivalent whenever each cross-copy distance is bounded by a
half-line homeomorphism applied to the other. -/
lemma coarseEquiv_of_bound {d₁ d₂ : DoubleMetric X}
    (φ₁ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    (h₁ : ∀ x y : X, d₂.cross x y ≤ (φ₁ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ))
    (φ₂ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    (h₂ : ∀ x y : X, d₁.cross x y ≤ (φ₂ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ)) :
    CoarseEquiv d₁ d₂ := by
  let ψ := HalfLineHomeomorph.addIciZero φ₁ φ₂
  refine ⟨ψ, fun x y ↦ ?_⟩
  constructor
  · refine (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ
      (hx := d₁.cross_mem_ici x y) (hy := d₂.cross_mem_ici x y)).mpr ?_
    change d₁.cross x y ≤ (φ₁ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ) +
      (φ₂ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩ : ℝ)
    linarith [h₂ x y, Set.mem_Ici.mp (φ₁ ⟨d₂.cross x y, d₂.cross_mem_ici x y⟩).2]
  · change d₂.cross x y ≤ (φ₁ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ) +
      (φ₂ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩ : ℝ)
    linarith [h₁ x y, Set.mem_Ici.mp (φ₂ ⟨d₁.cross x y, d₁.cross_mem_ici x y⟩).2]

private lemma comp_le_of_bound {a₁ a₂ b₁ b₂ : DoubleMetric X}
    (φ₁ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    (h₁ : ∀ x y : X, a₁.cross x y ≤ (φ₁ ⟨b₁.cross x y, b₁.cross_mem_ici x y⟩ : ℝ))
    (φ₂ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    (h₂ : ∀ x y : X, a₂.cross x y ≤ (φ₂ ⟨b₂.cross x y, b₂.cross_mem_ici x y⟩ : ℝ))
    (x y : X) :
    (a₁.comp a₂).cross x y ≤
      (HalfLineHomeomorph.addIciZero φ₁ φ₂
        ⟨(b₁.comp b₂).cross x y, (b₁.comp b₂).cross_mem_ici x y⟩ : ℝ) := by
  have : Nonempty X := ⟨x⟩
  let ψ := HalfLineHomeomorph.addIciZero φ₁ φ₂
  set A := (a₁.comp a₂).cross x y
  have hA : A ∈ Set.Ici (0 : ℝ) := (a₁.comp a₂).cross_mem_ici x y
  have hbound : ∀ u : X,
      A ≤ (ψ ⟨b₁.cross x u + b₂.cross u y,
        Set.mem_Ici.mpr (add_nonneg (b₁.cross_nonneg x u) (b₂.cross_nonneg u y))⟩ : ℝ) := by
    intro u
    have h0 : A ≤ a₁.cross x u + a₂.cross u y := by
      dsimp only [A]
      rw [cross_comp]
      exact ciInf_le (comp_bddBelow a₁ a₂ x y) u
    have ha1 : a₁.cross x u ≤ (φ₁ ⟨b₁.cross x u + b₂.cross u y,
        Set.mem_Ici.mpr (add_nonneg (b₁.cross_nonneg x u) (b₂.cross_nonneg u y))⟩ : ℝ) :=
      (h₁ x u).trans
        (HalfLineHomeomorph.monotone_coe_of_iciZero φ₁ _ _ (by linarith [b₂.cross_nonneg u y]))
    have ha2 : a₂.cross u y ≤ (φ₂ ⟨b₁.cross x u + b₂.cross u y,
        Set.mem_Ici.mpr (add_nonneg (b₁.cross_nonneg x u) (b₂.cross_nonneg u y))⟩ : ℝ) :=
      (h₂ u y).trans
        (HalfLineHomeomorph.monotone_coe_of_iciZero φ₂ _ _ (by linarith [b₁.cross_nonneg x u]))
    exact h0.trans (add_le_add ha1 ha2)
  have hle_symm : ∀ u : X,
      (ψ.symm ⟨A, hA⟩ : ℝ) ≤ b₁.cross x u + b₂.cross u y :=
    fun u ↦ (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ (hx := hA)).mpr (hbound u)
  have hinf : (ψ.symm ⟨A, hA⟩ : ℝ) ≤ (b₁.comp b₂).cross x y := by
    rw [cross_comp]
    exact le_ciInf hle_symm
  exact (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ
    (hx := hA) (hy := (b₁.comp b₂).cross_mem_ici x y)).mp hinf

/-- Composition `DoubleMetric.comp` respects `DoubleMetric.CoarseEquiv`. -/
lemma coarseEquiv_comp {a₁ a₂ b₁ b₂ : DoubleMetric X}
    (h₁ : CoarseEquiv a₁ b₁) (h₂ : CoarseEquiv a₂ b₂) :
    CoarseEquiv (a₁.comp a₂) (b₁.comp b₂) := by
  have h₁' := h₁.symm
  have h₂' := h₂.symm
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  obtain ⟨ψ₁, hψ₁⟩ := h₁'
  obtain ⟨ψ₂, hψ₂⟩ := h₂'
  refine coarseEquiv_of_bound (HalfLineHomeomorph.addIciZero φ₁ φ₂)
    (fun x y ↦ comp_le_of_bound φ₁ (fun u v ↦ (hφ₁ u v).2) φ₂ (fun u v ↦ (hφ₂ u v).2) x y)
    (HalfLineHomeomorph.addIciZero ψ₁ ψ₂)
    (fun x y ↦ comp_le_of_bound ψ₁ (fun u v ↦ (hψ₁ u v).2) ψ₂ (fun u v ↦ (hψ₂ u v).2) x y)

/-- Associativity of infimum composition `DoubleMetric.comp`. -/
theorem comp_assoc (d₁ d₂ d₃ : DoubleMetric X) :
    (d₁.comp d₂).comp d₃ = d₁.comp (d₂.comp d₃) := by
  ext x y
  have : Nonempty X := ⟨x⟩
  rw [cross_comp, cross_comp]
  have h1 : ∀ u v : X,
      ⨅ w : X, (d₁.comp d₂).cross x w + d₃.cross w y ≤
        d₁.cross x u + (d₂.cross u v + d₃.cross v y) := fun u v ↦ by
    calc ⨅ w : X, (d₁.comp d₂).cross x w + d₃.cross w y
        ≤ (d₁.comp d₂).cross x v + d₃.cross v y :=
          ciInf_le (comp_bddBelow (d₁.comp d₂) d₃ x y) v
      _ = (⨅ w : X, d₁.cross x w + d₂.cross w v) + d₃.cross v y := by rw [cross_comp]
      _ ≤ (d₁.cross x u + d₂.cross u v) + d₃.cross v y := by
          gcongr; exact ciInf_le (comp_bddBelow d₁ d₂ x v) u
      _ = d₁.cross x u + (d₂.cross u v + d₃.cross v y) := add_assoc _ _ _
  have h2 : ∀ u v : X,
      ⨅ w : X, d₁.cross x w + (d₂.comp d₃).cross w y ≤
        (d₁.cross x u + d₂.cross u v) + d₃.cross v y := fun u v ↦ by
    calc ⨅ w : X, d₁.cross x w + (d₂.comp d₃).cross w y
        ≤ d₁.cross x u + (d₂.comp d₃).cross u y :=
          ciInf_le (comp_bddBelow d₁ (d₂.comp d₃) x y) u
      _ = d₁.cross x u + ⨅ w : X, d₂.cross u w + d₃.cross w y := by rw [cross_comp]
      _ ≤ d₁.cross x u + (d₂.cross u v + d₃.cross v y) := by
          gcongr; exact ciInf_le (comp_bddBelow d₂ d₃ u y) v
      _ = (d₁.cross x u + d₂.cross u v) + d₃.cross v y := (add_assoc _ _ _).symm
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun u ↦ ?_
    rw [cross_comp]
    have hsub : (⨅ w : X, (d₁.comp d₂).cross x w + d₃.cross w y) - d₁.cross x u ≤
        ⨅ v : X, d₂.cross u v + d₃.cross v y :=
      le_ciInf fun v ↦ by linarith [h1 u v]
    linarith
  · refine le_ciInf fun v ↦ ?_
    rw [cross_comp]
    have hsub : (⨅ w : X, d₁.cross x w + (d₂.comp d₃).cross w y) - d₃.cross v y ≤
        ⨅ u : X, d₁.cross x u + d₂.cross u v :=
      le_ciInf fun u ↦ by linarith [h2 u v]
    linarith

@[simp] theorem star_star (d : DoubleMetric X) : d.star.star = d := by
  ext x y; rfl

/-- Anti-multiplicativity of sheet-swap involution `DoubleMetric.star` under `DoubleMetric.comp`. -/
theorem star_comp (d₁ d₂ : DoubleMetric X) : (d₁.comp d₂).star = d₂.star.comp d₁.star := by
  ext x y
  have : Nonempty X := ⟨x⟩
  rw [cross_star, cross_comp, cross_comp]
  refine le_antisymm (le_ciInf fun u ↦ ?_) (le_ciInf fun u ↦ ?_)
  · simpa only [cross_star, add_comm] using ciInf_le (comp_bddBelow d₁ d₂ y x) u
  · simpa only [cross_star, add_comm] using ciInf_le (comp_bddBelow d₂.star d₁.star x y) u

/-- Right-multiplying `d` by `DoubleMetric.one X` is coarsely equivalent to `d`. -/
lemma coarseEquiv_comp_one (d : DoubleMetric X) : CoarseEquiv (d.comp (one X)) d := by
  obtain ⟨c, hc, hgap⟩ := d.pos_gap_cross
  refine coarseEquiv_of_bound (Homeomorph.refl _) (fun x y ↦ ?_)
    (HalfLineHomeomorph.scaleIciZero (by positivity : 0 < 1 + c⁻¹)) (fun x y ↦ ?_)
  · have : Nonempty X := ⟨x⟩
    rw [Homeomorph.refl_apply]
    change d.cross x y ≤ (d.comp (one X)).cross x y
    rw [cross_comp]
    refine le_ciInf fun u ↦ ?_
    rw [cross_one]
    linarith [d.cross_le_cross_add_dist x y u]
  · rw [HalfLineHomeomorph.coe_scaleIciZero]
    change (d.comp (one X)).cross x y ≤ (1 + c⁻¹) * d.cross x y
    rw [cross_comp]
    have hle := ciInf_le (comp_bddBelow d (one X) x y) y
    have hle' : ⨅ u : X, d.cross x u + (one X).cross u y ≤ d.cross x y + 1 := by
      rwa [cross_one, dist_self, zero_add] at hle
    have h1 : 1 ≤ c⁻¹ * d.cross x y := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      linarith [hgap x y]
    linarith

/-- Left-multiplying `d` by `DoubleMetric.one X` is coarsely equivalent to `d`. -/
lemma coarseEquiv_one_comp (d : DoubleMetric X) : CoarseEquiv ((one X).comp d) d := by
  have h1 : ((one X).comp d).star = d.star.comp (one X) := by
    rw [star_comp]
    congr 1
    ext x y
    simp only [cross_star, cross_one, dist_comm]
  have h2 := coarseEquiv_star (coarseEquiv_comp_one d.star)
  have h3 := congrArg DoubleMetric.star h1
  rw [star_star] at h3
  rw [h3]
  simpa only [star_star] using h2

/-- Right-multiplying `d` by `DoubleMetric.zeroAt x₀` is coarsely equivalent to `zeroAt x₀`. -/
lemma coarseEquiv_comp_zeroAt (d : DoubleMetric X) (x₀ : X) :
    CoarseEquiv (d.comp (zeroAt x₀)) (zeroAt x₀) := by
  have hC : 0 < d.cross x₀ x₀ + 1 := by linarith [d.cross_nonneg x₀ x₀]
  refine coarseEquiv_of_bound (HalfLineHomeomorph.scaleIciZero hC) (fun x y ↦ ?_)
    (HalfLineHomeomorph.scaleIciZero hC) (fun x y ↦ ?_)
  · have : Nonempty X := ⟨x⟩
    rw [HalfLineHomeomorph.coe_scaleIciZero]
    change (zeroAt x₀).cross x y ≤ (d.cross x₀ x₀ + 1) * (d.comp (zeroAt x₀)).cross x y
    rw [cross_comp, cross_zeroAt]
    have htri : dist x x₀ + 1 + dist x₀ y ≤
        (⨅ u : X, d.cross x u + (zeroAt x₀).cross u y) + d.cross x₀ x₀ := by
      have hsub : dist x x₀ + 1 + dist x₀ y - d.cross x₀ x₀ ≤
          ⨅ u : X, d.cross x u + (zeroAt x₀).cross u y := by
        refine le_ciInf fun u ↦ ?_
        rw [cross_zeroAt]
        have hd : dist x x₀ ≤ d.cross x u + dist u x₀ + d.cross x₀ x₀ := by
          let _ : MetricSpace (X × Bool) := d.toMetricSpace
          calc dist x x₀ = dist (x, false) (x₀, false) := (d.dist_false_false x x₀).symm
            _ ≤ dist (x, false) (u, true) + dist (u, true) (x₀, true) +
                  dist (x₀, true) (x₀, false) := dist_triangle4 _ _ _ _
            _ = d.cross x u + dist u x₀ + d.cross x₀ x₀ := by
                rw [d.dist_true_true, dist_comm (x₀, true) (x₀, false)]; rfl
        linarith
      linarith
    have hge1 : 1 ≤ ⨅ u : X, d.cross x u + (zeroAt x₀).cross u y :=
      le_ciInf fun u ↦ by
        rw [cross_zeroAt]
        linarith [d.cross_nonneg x u, dist_nonneg (x := u) (y := x₀),
          dist_nonneg (x := x₀) (y := y)]
    nlinarith [d.cross_nonneg x₀ x₀]
  · rw [HalfLineHomeomorph.coe_scaleIciZero]
    change (d.comp (zeroAt x₀)).cross x y ≤ (d.cross x₀ x₀ + 1) * (zeroAt x₀).cross x y
    rw [cross_comp, cross_zeroAt]
    have hle := ciInf_le (comp_bddBelow d (zeroAt x₀) x y) x₀
    rw [cross_zeroAt, dist_self, zero_add] at hle
    have hx : d.cross x x₀ ≤ dist x x₀ + d.cross x₀ x₀ := d.cross_le_dist_add_cross x x₀ x₀
    have h1 : 1 ≤ dist x x₀ + 1 + dist x₀ y := by
      linarith [dist_nonneg (x := x) (y := x₀), dist_nonneg (x := x₀) (y := y)]
    nlinarith [d.cross_nonneg x₀ x₀]

/-- Left-multiplying `d` by `DoubleMetric.zeroAt x₀` is coarsely equivalent to `zeroAt x₀`. -/
lemma coarseEquiv_zeroAt_comp (d : DoubleMetric X) (x₀ : X) :
    CoarseEquiv ((zeroAt x₀).comp d) (zeroAt x₀) := by
  have hstar : (zeroAt x₀).star = zeroAt x₀ := by
    ext x y
    simp only [cross_star, cross_zeroAt, dist_comm]
    ring
  have h1 : ((zeroAt x₀).comp d).star = d.star.comp (zeroAt x₀) := by
    rw [star_comp, hstar]
  have h2 := coarseEquiv_star (coarseEquiv_comp_zeroAt d.star x₀)
  have h3 := congrArg DoubleMetric.star h1
  rw [star_star] at h3
  rw [h3]
  simpa only [hstar] using h2

/-- Any two basepoint zero metrics `zeroAt x₀` and `zeroAt x₁` are coarsely equivalent. -/
lemma coarseEquiv_zeroAt (x₀ x₁ : X) : CoarseEquiv (zeroAt x₀) (zeroAt x₁) :=
  (coarseEquiv_zeroAt_comp (zeroAt x₁) x₀).symm.trans (coarseEquiv_comp_zeroAt (zeroAt x₀) x₁)

/-- Regularity law `(d d^* d) ∼ d` for `DoubleMetric.comp` and `DoubleMetric.star`. -/
lemma coarseEquiv_comp_star_comp_self (d : DoubleMetric X) :
    CoarseEquiv ((d.comp d.star).comp d) d := by
  refine coarseEquiv_of_bound (Homeomorph.refl _) (fun x y ↦ ?_)
    (HalfLineHomeomorph.scaleIciZero (by norm_num : (0 : ℝ) < 3)) (fun x y ↦ ?_)
  · have : Nonempty X := ⟨x⟩
    rw [Homeomorph.refl_apply]
    change d.cross x y ≤ ((d.comp d.star).comp d).cross x y
    rw [cross_comp]
    refine le_ciInf fun v ↦ ?_
    rw [cross_comp]
    have hc : d.cross x y - d.cross v y ≤ ⨅ u : X, d.cross x u + d.star.cross u v := by
      refine le_ciInf fun u ↦ ?_
      rw [cross_star]
      have htri : d.cross x y ≤ d.cross x u + d.cross v u + d.cross v y := by
        let _ : MetricSpace (X × Bool) := d.toMetricSpace
        calc d.cross x y = dist (x, false) (y, true) := rfl
          _ ≤ dist (x, false) (u, true) + dist (u, true) (v, false) +
                dist (v, false) (y, true) := dist_triangle4 _ _ _ _
          _ = d.cross x u + d.cross v u + d.cross v y := by
              rw [dist_comm (u, true) (v, false)]; rfl
      linarith
    linarith
  · rw [HalfLineHomeomorph.coe_scaleIciZero]
    change ((d.comp d.star).comp d).cross x y ≤ 3 * d.cross x y
    rw [cross_comp]
    have hle1 := ciInf_le (comp_bddBelow (d.comp d.star) d x y) x
    rw [cross_comp] at hle1
    have hle2 := ciInf_le (comp_bddBelow d d.star x x) y
    rw [cross_star] at hle2
    linarith

/-- Any coarsely idempotent double metric controls `dist x y` via a self-homeomorphism of
`[0, ∞)` applied to `e.cross x y`. -/
lemma dist_le_of_idempotent {e : DoubleMetric X} (he : CoarseEquiv (e.comp e) e) :
    ∃ ψ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ),
      ∀ x y : X, dist x y ≤ (ψ ⟨e.cross x y, e.cross_mem_ici x y⟩ : ℝ) := by
  obtain ⟨φ, hφ⟩ := he.symm
  obtain ⟨c, hc, hgap⟩ := e.pos_gap_cross
  let ψ := HalfLineHomeomorph.addIciZero
    (HalfLineHomeomorph.scaleIciZero (by norm_num : (0 : ℝ) < 3)) φ
  refine ⟨ψ, fun x y ↦ ?_⟩
  have hcomp_le : (e.comp e).cross x y ≤ (φ ⟨e.cross x y, e.cross_mem_ici x y⟩ : ℝ) :=
    (hφ x y).2
  rw [cross_comp] at hcomp_le
  have hlt : ⨅ u : X, e.cross x u + e.cross u y <
      (φ ⟨e.cross x y, e.cross_mem_ici x y⟩ : ℝ) + e.cross x y :=
    lt_of_le_of_lt hcomp_le (lt_add_of_pos_right _ (hc.trans_le (hgap x y)))
  have : Nonempty X := ⟨x⟩
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt hlt
  have h1 : dist x u ≤ e.cross x y + e.cross u y := e.dist_le_cross_add_cross_right x u y
  have h2 : dist u y ≤ e.cross x y + e.cross x u := by
    rw [dist_comm u y]
    exact e.dist_le_cross_add_cross_left x y u
  have htri : dist x y ≤ dist x u + dist u y := dist_triangle x u y
  change dist x y ≤ 3 * e.cross x y + (φ ⟨e.cross x y, e.cross_mem_ici x y⟩ : ℝ)
  linarith

/-- Any two coarsely idempotent double metrics commute up to coarse equivalence. -/
lemma coarseEquiv_comp_of_idempotent {e f : DoubleMetric X}
    (he : CoarseEquiv (e.comp e) e) (hf : CoarseEquiv (f.comp f) f) :
    CoarseEquiv (e.comp f) (f.comp e) := by
  obtain ⟨ψe, hψe⟩ := dist_le_of_idempotent he
  obtain ⟨ψf, hψf⟩ := dist_le_of_idempotent hf
  have hbound : ∀ (a b : DoubleMetric X)
      (ψa : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
      (_ : ∀ x y : X, dist x y ≤ (ψa ⟨a.cross x y, a.cross_mem_ici x y⟩ : ℝ))
      (ψb : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
      (_ : ∀ x y : X, dist x y ≤ (ψb ⟨b.cross x y, b.cross_mem_ici x y⟩ : ℝ))
      (x y : X),
      (b.comp a).cross x y ≤
        (HalfLineHomeomorph.addIciZero (Homeomorph.refl _)
          (HalfLineHomeomorph.addIciZero
            (HalfLineHomeomorph.addIciZero ψa ψa) (HalfLineHomeomorph.addIciZero ψb ψb))
          ⟨(a.comp b).cross x y, (a.comp b).cross_mem_ici x y⟩ : ℝ) := by
    intro a b ψa ha ψb hb x y
    have : Nonempty X := ⟨x⟩
    let Θ := HalfLineHomeomorph.addIciZero (Homeomorph.refl _)
      (HalfLineHomeomorph.addIciZero
        (HalfLineHomeomorph.addIciZero ψa ψa) (HalfLineHomeomorph.addIciZero ψb ψb))
    set B := (b.comp a).cross x y
    have hB : B ∈ Set.Ici (0 : ℝ) := (b.comp a).cross_mem_ici x y
    have h_u : ∀ u : X, B ≤
        (Θ ⟨a.cross x u + b.cross u y,
          Set.mem_Ici.mpr (add_nonneg (a.cross_nonneg x u) (b.cross_nonneg u y))⟩ : ℝ) := by
      intro u
      have h0 : B ≤ b.cross x u + a.cross u y := by
        dsimp only [B]
        rw [cross_comp]
        exact ciInf_le (comp_bddBelow b a x y) u
      have hb1 : b.cross x u ≤ dist x u + b.cross u y + dist y u := by
        have hbx : b.cross x u ≤ dist x u + b.cross u u := b.cross_le_dist_add_cross x u u
        have hbu : b.cross u u ≤ b.cross u y + dist y u := b.cross_le_cross_add_dist u u y
        linarith
      have ha1 : a.cross u y ≤ dist u x + a.cross x u + dist u y := by
        have hax : a.cross u y ≤ dist u x + a.cross x y := a.cross_le_dist_add_cross u x y
        have hay : a.cross x y ≤ a.cross x u + dist u y := a.cross_le_cross_add_dist x y u
        linarith
      have hM1 : dist x u ≤ (ψa ⟨a.cross x u + b.cross u y,
          Set.mem_Ici.mpr (add_nonneg (a.cross_nonneg x u) (b.cross_nonneg u y))⟩ : ℝ) :=
        (ha x u).trans
          (HalfLineHomeomorph.monotone_coe_of_iciZero ψa _ _ (by linarith [b.cross_nonneg u y]))
      have hM2 : dist u y ≤ (ψb ⟨a.cross x u + b.cross u y,
          Set.mem_Ici.mpr (add_nonneg (a.cross_nonneg x u) (b.cross_nonneg u y))⟩ : ℝ) :=
        (hb u y).trans
          (HalfLineHomeomorph.monotone_coe_of_iciZero ψb _ _ (by linarith [a.cross_nonneg x u]))
      have hd1 : dist u x = dist x u := dist_comm u x
      have hd2 : dist y u = dist u y := dist_comm y u
      change B ≤
        (a.cross x u + b.cross u y) + ((ψa _ : ℝ) + (ψa _ : ℝ) + ((ψb _ : ℝ) + (ψb _ : ℝ)))
      linarith
    have h_symm : ∀ u : X,
        (Θ.symm ⟨B, hB⟩ : ℝ) ≤ a.cross x u + b.cross u y :=
      fun u ↦ (HalfLineHomeomorph.coe_iciZero_symm_le_iff Θ (hx := hB)).mpr (h_u u)
    have hinf : (Θ.symm ⟨B, hB⟩ : ℝ) ≤ (a.comp b).cross x y := by
      rw [cross_comp]
      exact le_ciInf h_symm
    exact (HalfLineHomeomorph.coe_iciZero_symm_le_iff Θ
      (hx := hB) (hy := (a.comp b).cross_mem_ici x y)).mp hinf
  exact coarseEquiv_of_bound _ (hbound e f ψe hψe ψf hψf) _ (hbound f e ψf hψf ψe hψe)

end CoarseEquivalence

end DoubleMetric

end DoubleMetricDefs

/-- The inverse semigroup $M(X) = \mathcal{M}(X) / {\sim}$ of coarse equivalence classes of
metrics on a double of `X`. -/
abbrev DoubleMetricQuotient (X : Type*) [MetricSpace X] : Type _ :=
  Quotient (DoubleMetric.coarseSetoid X)

namespace DoubleMetricQuotient

section SemigroupAndMonoid

variable {X : Type*} [MetricSpace X]

/-- Coarse equivalence class `[d] ∈ M(X)` of a double metric `d ∈ \mathcal{M}(X)`. -/
def mk (d : DoubleMetric X) : DoubleMetricQuotient X :=
  Quotient.mk (DoubleMetric.coarseSetoid X) d

lemma mk_def (d : DoubleMetric X) :
    mk d = Quotient.mk (DoubleMetric.coarseSetoid X) d := rfl

/-- Two coarse equivalence classes coincide iff their representatives are coarsely equivalent. -/
lemma mk_eq_mk_iff {d₁ d₂ : DoubleMetric X} :
    mk d₁ = mk d₂ ↔ DoubleMetric.CoarseEquiv d₁ d₂ :=
  Quotient.eq'

/-- Coarsely equivalent double metrics define the same element of `DoubleMetricQuotient X`. -/
lemma mk_sound {d₁ d₂ : DoubleMetric X} (h : DoubleMetric.CoarseEquiv d₁ d₂) :
    mk d₁ = mk d₂ :=
  Quotient.sound h

/-- Every element of `DoubleMetricQuotient X` has a representative in `DoubleMetric X`. -/
lemma exists_rep (s : DoubleMetricQuotient X) : ∃ d : DoubleMetric X, mk d = s :=
  Quotient.exists_rep s

/-- Multiplication on `DoubleMetricQuotient X` induced by infimum composition
`DoubleMetric.comp`. -/
noncomputable instance instMul : Mul (DoubleMetricQuotient X) where
  mul := Quotient.map₂ DoubleMetric.comp fun _ _ h₁ _ _ h₂ ↦ DoubleMetric.coarseEquiv_comp h₁ h₂

@[simp, grind =] lemma mk_mul (d₁ d₂ : DoubleMetric X) :
    mk d₁ * mk d₂ = mk (d₁.comp d₂) := rfl

/-- Semigroup instance on `DoubleMetricQuotient X`. -/
noncomputable instance instSemigroup : Semigroup (DoubleMetricQuotient X) where
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun d₁ d₂ d₃ ↦ by
    simp only [← mk_def, mk_mul, DoubleMetric.comp_assoc]

/-- Multiplicative identity `1` on `DoubleMetricQuotient X`, represented by `DoubleMetric.one X`. -/
instance instOne : One (DoubleMetricQuotient X) where
  one := Quotient.mk (DoubleMetric.coarseSetoid X) (DoubleMetric.one X)

@[simp] lemma mk_one : mk (DoubleMetric.one X) = 1 := rfl

/-- Monoid instance on `DoubleMetricQuotient X`. -/
noncomputable instance instMonoid : Monoid (DoubleMetricQuotient X) where
  one_mul a := Quotient.inductionOn a fun d ↦
    Quotient.sound (DoubleMetric.coarseEquiv_one_comp d)
  mul_one a := Quotient.inductionOn a fun d ↦
    Quotient.sound (DoubleMetric.coarseEquiv_comp_one d)

/-- Absorbing zero element `0` on `DoubleMetricQuotient X` (basepoint metric when `X` is nonempty,
and the unique metric when `X` is empty). -/
noncomputable instance instZero : Zero (DoubleMetricQuotient X) where
  zero :=
    @dite _ (Nonempty X) (Classical.propDecidable (Nonempty X))
      (fun h ↦ mk (DoubleMetric.zeroAt h.some))
      (fun _ ↦ 1)

/-- Every basepoint metric `DoubleMetric.zeroAt x₀` represents `0` in `DoubleMetricQuotient X`. -/
@[simp] theorem mk_zeroAt (x₀ : X) : mk (DoubleMetric.zeroAt x₀) = 0 := by
  have hX : Nonempty X := ⟨x₀⟩
  have hz : (0 : DoubleMetricQuotient X) = mk (DoubleMetric.zeroAt hX.some) := by
    change @dite _ (Nonempty X) (Classical.propDecidable (Nonempty X))
      (fun h ↦ mk (DoubleMetric.zeroAt h.some)) (fun _ ↦ 1) = _
    split_ifs
    rfl
  rw [hz]
  exact mk_sound (DoubleMetric.coarseEquiv_zeroAt x₀ hX.some)

/-- `MonoidWithZero` instance on `DoubleMetricQuotient X`. -/
noncomputable instance instMonoidWithZero : MonoidWithZero (DoubleMetricQuotient X) where
  toMonoid := instMonoid
  toZero := instZero
  zero_mul s := by
    classical
    by_cases hX : Nonempty X
    · obtain ⟨d, rfl⟩ := exists_rep s
      calc (0 : DoubleMetricQuotient X) * mk d
          = mk (DoubleMetric.zeroAt hX.some) * mk d := by rw [mk_zeroAt hX.some]
        _ = mk ((DoubleMetric.zeroAt hX.some).comp d) := rfl
        _ = mk (DoubleMetric.zeroAt hX.some) :=
            mk_sound (DoubleMetric.coarseEquiv_zeroAt_comp d hX.some)
        _ = 0 := mk_zeroAt hX.some
    · have : Subsingleton (DoubleMetricQuotient X) := ⟨fun a b ↦ by
        obtain ⟨d₁, rfl⟩ := exists_rep a
        obtain ⟨d₂, rfl⟩ := exists_rep b
        exact mk_sound ⟨Homeomorph.refl _, fun x _ ↦ False.elim (hX ⟨x⟩)⟩⟩
      exact Subsingleton.elim _ _
  mul_zero s := by
    classical
    by_cases hX : Nonempty X
    · obtain ⟨d, rfl⟩ := exists_rep s
      calc mk d * (0 : DoubleMetricQuotient X)
          = mk d * mk (DoubleMetric.zeroAt hX.some) := by rw [mk_zeroAt hX.some]
        _ = mk (d.comp (DoubleMetric.zeroAt hX.some)) := rfl
        _ = mk (DoubleMetric.zeroAt hX.some) :=
            mk_sound (DoubleMetric.coarseEquiv_comp_zeroAt d hX.some)
        _ = 0 := mk_zeroAt hX.some
    · have : Subsingleton (DoubleMetricQuotient X) := ⟨fun a b ↦ by
        obtain ⟨d₁, rfl⟩ := exists_rep a
        obtain ⟨d₂, rfl⟩ := exists_rep b
        exact mk_sound ⟨Homeomorph.refl _, fun x _ ↦ False.elim (hX ⟨x⟩)⟩⟩
      exact Subsingleton.elim _ _

/-- Involution `star` on `DoubleMetricQuotient X` induced by sheet-swap `DoubleMetric.star`. -/
noncomputable instance instStar : Star (DoubleMetricQuotient X) where
  star := Quotient.map DoubleMetric.star fun _ _ h ↦ DoubleMetric.coarseEquiv_star h

@[simp, grind =] lemma mk_star (d : DoubleMetric X) :
    star (mk d) = mk d.star := rfl

/-- `InvolutiveStar` instance on `DoubleMetricQuotient X`. -/
noncomputable instance instInvolutiveStar : InvolutiveStar (DoubleMetricQuotient X) where
  star_involutive a := Quotient.inductionOn a fun d ↦ by
    simp only [← mk_def, mk_star, DoubleMetric.star_star]

/-- `StarMul` instance on `DoubleMetricQuotient X`. -/
noncomputable instance instStarMul : StarMul (DoubleMetricQuotient X) where
  star_mul a b := Quotient.inductionOn₂ a b fun d₁ d₂ ↦ by
    simp only [← mk_def, mk_mul, mk_star, DoubleMetric.star_comp]

/-- `InverseSemigroup` structure on `DoubleMetricQuotient X` (`M(X)`). -/
noncomputable instance instInverseSemigroup : InverseSemigroup (DoubleMetricQuotient X) where
  mul_star_mul_self a := Quotient.inductionOn a fun d ↦
    Quotient.sound (DoubleMetric.coarseEquiv_comp_star_comp_self d)
  comm_of_idempotent {e f} he hf := by
    obtain ⟨d₁, rfl⟩ := exists_rep e
    obtain ⟨d₂, rfl⟩ := exists_rep f
    have h₁ : DoubleMetric.CoarseEquiv (d₁.comp d₁) d₁ := mk_eq_mk_iff.mp he
    have h₂ : DoubleMetric.CoarseEquiv (d₂.comp d₂) d₂ := mk_eq_mk_iff.mp hf
    exact mk_sound (DoubleMetric.coarseEquiv_comp_of_idempotent h₁ h₂)

/-- `star 0 = 0` in `DoubleMetricQuotient X`. -/
@[simp] theorem star_zero : star (0 : DoubleMetricQuotient X) = 0 :=
  InverseSemigroup.star_eq_self_of_mem_idempotents
    (InverseSemigroup.mem_idempotents_iff.mpr (zero_mul 0))

end SemigroupAndMonoid

section NaturalOrderCharacterization

variable {X : Type*} [MetricSpace X]

/-- **Geometric characterization of the natural partial order on $M(X)$**:
`[d] ⪯ [b]` holds if and only if there exists a homeomorphism `φ` of `[0, ∞)` such that
`b(x, y') ≤ φ(d(x, y'))` for all `x, y ∈ X`. -/
theorem naturalLE_iff {d b : DoubleMetric X} :
    InverseSemigroup.NaturalLE (mk d) (mk b) ↔
      ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ),
        ∀ x y : X, b.cross x y ≤ (φ ⟨d.cross x y, d.cross_mem_ici x y⟩ : ℝ) := by
  constructor
  · intro hle
    obtain ⟨e, he, hed⟩ := (InverseSemigroup.exists_idempotent_mul_iff (mk d) (mk b)).mpr hle
    obtain ⟨de, rfl⟩ := exists_rep e
    have hde_idem : DoubleMetric.CoarseEquiv (de.comp de) de := mk_eq_mk_iff.mp he
    obtain ⟨ψe, hψe⟩ := DoubleMetric.dist_le_of_idempotent hde_idem
    have hed' : DoubleMetric.CoarseEquiv d (de.comp b) := mk_eq_mk_iff.mp hed
    obtain ⟨φ₁, hφ₁⟩ := hed'
    let χ := HalfLineHomeomorph.addIciZero ψe (Homeomorph.refl _)
    refine ⟨φ₁.trans χ, fun x y ↦ ?_⟩
    have h_u : ∀ u : X, b.cross x y ≤
        (χ ⟨de.cross x u + b.cross u y,
          Set.mem_Ici.mpr (add_nonneg (de.cross_nonneg x u) (b.cross_nonneg u y))⟩ : ℝ) := by
      intro u
      have htri : b.cross x y ≤ dist x u + b.cross u y := b.cross_le_dist_add_cross x u y
      have hdist : dist x u ≤ (ψe ⟨de.cross x u + b.cross u y,
          Set.mem_Ici.mpr (add_nonneg (de.cross_nonneg x u) (b.cross_nonneg u y))⟩ : ℝ) :=
        (hψe x u).trans
          (HalfLineHomeomorph.monotone_coe_of_iciZero ψe _ _ (by linarith [b.cross_nonneg u y]))
      change b.cross x y ≤ (ψe _ : ℝ) + (de.cross x u + b.cross u y)
      linarith [de.cross_nonneg x u]
    have h_symm : ∀ u : X,
        (χ.symm ⟨b.cross x y, b.cross_mem_ici x y⟩ : ℝ) ≤ de.cross x u + b.cross u y :=
      fun u ↦ (HalfLineHomeomorph.coe_iciZero_symm_le_iff χ
        (hx := b.cross_mem_ici x y)).mpr (h_u u)
    have hinf : (χ.symm ⟨b.cross x y, b.cross_mem_ici x y⟩ : ℝ) ≤ (de.comp b).cross x y := by
      have : Nonempty X := ⟨x⟩
      rw [DoubleMetric.cross_comp]
      exact le_ciInf h_symm
    have h1 : b.cross x y ≤ (χ ⟨(de.comp b).cross x y, (de.comp b).cross_mem_ici x y⟩ : ℝ) :=
      (HalfLineHomeomorph.coe_iciZero_symm_le_iff χ
        (hx := b.cross_mem_ici x y) (hy := (de.comp b).cross_mem_ici x y)).mp hinf
    have h2 : (de.comp b).cross x y ≤ (φ₁ ⟨d.cross x y, d.cross_mem_ici x y⟩ : ℝ) := (hφ₁ x y).2
    have h3 : (χ ⟨(de.comp b).cross x y, (de.comp b).cross_mem_ici x y⟩ : ℝ) ≤
        (χ (φ₁ ⟨d.cross x y, d.cross_mem_ici x y⟩) : ℝ) := by
      have hsub : (⟨(de.comp b).cross x y, (de.comp b).cross_mem_ici x y⟩ : Set.Ici (0 : ℝ)) ≤
          φ₁ ⟨d.cross x y, d.cross_mem_ici x y⟩ := Subtype.coe_le_coe.mp h2
      exact Subtype.coe_le_coe.mpr (HalfLineHomeomorph.monotone_of_iciZero χ hsub)
    exact h1.trans h3
  · rintro ⟨φ, hφ⟩
    rw [InverseSemigroup.naturalLE_iff]
    refine mk_sound ?_
    refine DoubleMetric.coarseEquiv_of_bound
      (HalfLineHomeomorph.addIciZero
        (HalfLineHomeomorph.scaleIciZero (by norm_num : (0 : ℝ) < 2)) φ)
      (fun x y ↦ ?_)
      (HalfLineHomeomorph.addIciZero φ
        (HalfLineHomeomorph.scaleIciZero (by norm_num : (0 : ℝ) < 2)))
      (fun x y ↦ ?_)
    · have : Nonempty X := ⟨x⟩
      have hstep : ((b.comp d.star).comp d).cross x y ≤ b.cross x y + 2 * d.cross x y := by
        rw [DoubleMetric.cross_comp]
        have h1 := ciInf_le (DoubleMetric.comp_bddBelow (b.comp d.star) d x y) x
        rw [DoubleMetric.cross_comp] at h1
        have h2 := ciInf_le (DoubleMetric.comp_bddBelow b d.star x x) y
        rw [DoubleMetric.cross_star] at h2
        linarith
      have hphi := hφ x y
      change ((b.comp d.star).comp d).cross x y ≤
        2 * d.cross x y + (φ ⟨d.cross x y, d.cross_mem_ici x y⟩ : ℝ)
      linarith
    · have : Nonempty X := ⟨x⟩
      let ψ := HalfLineHomeomorph.addIciZero
        (HalfLineHomeomorph.scaleIciZero (by norm_num : (0 : ℝ) < 2)) φ
      have h_u : ∀ v : X,
          d.cross x y ≤ (ψ ⟨(b.comp d.star).cross x v + d.cross v y,
            Set.mem_Ici.mpr (add_nonneg ((b.comp d.star).cross_nonneg x v)
              (d.cross_nonneg v y))⟩ : ℝ) := by
        intro v
        have hinf : ∀ u : X, d.cross x y ≤
            (ψ ⟨(b.cross x u + d.cross v u) + d.cross v y,
              Set.mem_Ici.mpr (add_nonneg (add_nonneg (b.cross_nonneg x u) (d.cross_nonneg v u))
                (d.cross_nonneg v y))⟩ : ℝ) := by
          intro u
          set M : ℝ := (b.cross x u + d.cross v u) + d.cross v y
          have hM_mem : M ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr
            (add_nonneg (add_nonneg (b.cross_nonneg x u) (d.cross_nonneg v u))
              (d.cross_nonneg v y))
          have hb_vu : b.cross v u ≤ (φ ⟨M, hM_mem⟩ : ℝ) :=
            (hφ v u).trans (HalfLineHomeomorph.monotone_coe_of_iciZero φ _ _
              (by dsimp only [M]; linarith [b.cross_nonneg x u, d.cross_nonneg v y]))
          have hxv : dist x v ≤ b.cross x u + b.cross v u :=
            b.dist_le_cross_add_cross_right x v u
          have hd : d.cross x y ≤ dist x v + d.cross v y :=
            d.cross_le_dist_add_cross x v y
          change d.cross x y ≤ 2 * M + (φ ⟨M, hM_mem⟩ : ℝ)
          have hbxu : b.cross x u ≤ M := by
            dsimp only [M]; linarith [d.cross_nonneg v u, d.cross_nonneg v y]
          have hdvy : d.cross v y ≤ M := by
            dsimp only [M]; linarith [b.cross_nonneg x u, d.cross_nonneg v u]
          linarith
        have hinf2 : (ψ.symm ⟨d.cross x y, d.cross_mem_ici x y⟩ : ℝ) ≤
            (b.comp d.star).cross x v + d.cross v y := by
          rw [DoubleMetric.cross_comp]
          have hsub : (ψ.symm ⟨d.cross x y, d.cross_mem_ici x y⟩ : ℝ) - d.cross v y ≤
              ⨅ u : X, b.cross x u + d.star.cross u v := by
            refine le_ciInf fun u ↦ ?_
            rw [DoubleMetric.cross_star]
            have hle_u := (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ
              (hx := d.cross_mem_ici x y)).mpr (hinf u)
            linarith
          linarith
        exact (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ (hx := d.cross_mem_ici x y)
          (hy := Set.mem_Ici.mpr (add_nonneg ((b.comp d.star).cross_nonneg x v)
            (d.cross_nonneg v y)))).mp hinf2
      have hsymm : (ψ.symm ⟨d.cross x y, d.cross_mem_ici x y⟩ : ℝ) ≤
          ((b.comp d.star).comp d).cross x y := by
        rw [DoubleMetric.cross_comp]
        exact le_ciInf fun v ↦
          (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ (hx := d.cross_mem_ici x y)).mpr (h_u v)
      have hfinal := (HalfLineHomeomorph.coe_iciZero_symm_le_iff ψ (hx := d.cross_mem_ici x y)
        (hy := ((b.comp d.star).comp d).cross_mem_ici x y)).mp hsymm
      change d.cross x y ≤ (φ ⟨((b.comp d.star).comp d).cross x y, _⟩ : ℝ) +
        2 * ((b.comp d.star).comp d).cross x y
      change d.cross x y ≤ 2 * ((b.comp d.star).comp d).cross x y +
        (φ ⟨((b.comp d.star).comp d).cross x y, _⟩ : ℝ) at hfinal
      linarith

end NaturalOrderCharacterization

section ConcreteWitnesses

/-- The reflection metric `d(x, y') = |x + y| + 1` on the double of `ℝ`. -/
noncomputable def reflectionReal : DoubleMetric ℝ :=
  DoubleMetric.ofCross (fun x y : ℝ ↦ |x + y| + 1) zero_lt_one
    (fun x y ↦ by linarith [abs_nonneg (x + y)])
    (fun x z y ↦ by
      rw [Real.dist_eq]
      have h1 : |x + y| ≤ |x - z| + |z + y| := by
        calc |x + y| = |(x - z) + (z + y)| := by ring_nf
          _ ≤ |x - z| + |z + y| := abs_add_le (x - z) (z + y)
      linarith)
    (fun x y w ↦ by
      rw [Real.dist_eq]
      have h1 : |x + y| ≤ |x + w| + |w - y| := by
        have hxy : x + y = (x + w) - (w - y) := by ring
        calc |x + y| = |(x + w) - (w - y)| := by rw [hxy]
          _ ≤ |x + w| + |w - y| := abs_sub (x + w) (w - y)
      linarith)
    (fun x z y ↦ by
      rw [Real.dist_eq]
      have h1 : |x - z| ≤ |x + y| + |z + y| := by
        have hxz : x - z = (x + y) - (z + y) := by ring
        calc |x - z| = |(x + y) - (z + y)| := by rw [hxz]
          _ ≤ |x + y| + |z + y| := abs_sub (x + y) (z + y)
      linarith)
    (fun x y w ↦ by
      rw [Real.dist_eq]
      have h1 : |y - w| ≤ |x + y| + |x + w| := by
        have hyw : y - w = (x + y) - (x + w) := by ring
        calc |y - w| = |(x + y) - (x + w)| := by rw [hyw]
          _ ≤ |x + y| + |x + w| := abs_sub (x + y) (x + w)
      linarith)

@[simp, grind =] lemma cross_reflectionReal (x y : ℝ) :
    reflectionReal.cross x y = |x + y| + 1 := rfl

/-- In $M(\mathbb{R})$, `0 ≠ 1`. -/
theorem zero_ne_one_real : (0 : DoubleMetricQuotient ℝ) ≠ 1 := by
  intro h
  have heq : mk (DoubleMetric.zeroAt (0 : ℝ)) = mk (DoubleMetric.one ℝ) := by
    rw [mk_zeroAt, mk_one, h]
  obtain ⟨φ, hφ⟩ := mk_eq_mk_iff.mp heq
  obtain ⟨n, hn⟩ := exists_nat_gt ((φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) / 2)
  have h0 : ((DoubleMetric.zeroAt (0 : ℝ)).cross (n : ℝ) (n : ℝ)) ≤
      (φ ⟨(DoubleMetric.one ℝ).cross (n : ℝ) (n : ℝ),
        (DoubleMetric.one ℝ).cross_mem_ici _ _⟩ : ℝ) :=
    (HalfLineHomeomorph.coe_iciZero_symm_le_iff φ).mp (hφ (n : ℝ) (n : ℝ)).1
  have hone : (DoubleMetric.one ℝ).cross (n : ℝ) (n : ℝ) = 1 := by
    rw [DoubleMetric.cross_one, dist_self, zero_add]
  have hzero : (DoubleMetric.zeroAt (0 : ℝ)).cross (n : ℝ) (n : ℝ) = 2 * (n : ℝ) + 1 := by
    rw [DoubleMetric.cross_zeroAt, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  have hphi1 : (φ ⟨(DoubleMetric.one ℝ).cross (n : ℝ) (n : ℝ),
      (DoubleMetric.one ℝ).cross_mem_ici _ _⟩ : ℝ) =
      (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) :=
    congrArg (fun t : Set.Ici (0 : ℝ) ↦ (φ t : ℝ)) (Subtype.ext hone)
  linarith

/-- In $M(\mathbb{R})$, the class of `reflectionReal` (`d(x, y') = |x + y| + 1`) is not
idempotent. -/
theorem not_isIdempotentElem_reflectionReal :
    ¬ IsIdempotentElem (mk reflectionReal) := by
  intro h
  change mk (reflectionReal.comp reflectionReal) = mk reflectionReal at h
  obtain ⟨φ, hφ⟩ := mk_eq_mk_iff.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ)
  have h0 := (hφ (n : ℝ) (-(n : ℝ))).1
  have hcomp : ((reflectionReal.comp reflectionReal).cross (n : ℝ) (-(n : ℝ))) ≥
      2 * (n : ℝ) + 2 := by
    rw [DoubleMetric.cross_comp]
    refine le_ciInf fun u ↦ ?_
    rw [cross_reflectionReal, cross_reflectionReal]
    have habs : 2 * (n : ℝ) ≤ |(n : ℝ) + u| + |u + -(n : ℝ)| := by
      have h2 : 2 * (n : ℝ) = |(n : ℝ) + u - (u + -(n : ℝ))| := by
        rw [show (n : ℝ) + u - (u + -(n : ℝ)) = 2 * (n : ℝ) by ring,
          abs_of_nonneg (by positivity)]
      rw [h2]
      exact abs_sub _ _
    linarith
  have hle : ((reflectionReal.comp reflectionReal).cross (n : ℝ) (-(n : ℝ))) ≤
      (φ ⟨reflectionReal.cross (n : ℝ) (-(n : ℝ)), reflectionReal.cross_mem_ici _ _⟩ : ℝ) :=
    (HalfLineHomeomorph.coe_iciZero_symm_le_iff φ).mp h0
  have href : reflectionReal.cross (n : ℝ) (-(n : ℝ)) = 1 := by
    rw [cross_reflectionReal]
    simp
  have hphi1 : (φ ⟨reflectionReal.cross (n : ℝ) (-(n : ℝ)),
      reflectionReal.cross_mem_ici _ _⟩ : ℝ) =
      (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) :=
    congrArg (fun t : Set.Ici (0 : ℝ) ↦ (φ t : ℝ)) (Subtype.ext href)
  linarith

end ConcreteWitnesses

end DoubleMetricQuotient

end Papers.arxiv_2512_14918
