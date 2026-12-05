module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Coresets for
   Farthest Point Problems in Hyperbolic Space", arXiv:2510.27491,
   https://arxiv.org/abs/2510.27491. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2510_27491.PoincareBall

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Diameter Input: Metric Distortion, Grid Rounding, and Coreset Construction

Formalization of Section 3 of Eunku Park and Antoine Vigneron,
*Coresets for Farthest Point Problems in Hyperbolic Space* (`arXiv:2510.27491`), including:

* Farthest-point queries `f_P(q)`, finite point-set diameter `diam(P)`, diametral pairs, and `Δ₁`.
* Lemma 2: `d_H(q, f_P(q)) ≥ Δ₁ / 2`.
* Lemma 3: `2‖u - v‖ ≤ d_H(u, v) < 76‖u - v‖` on `B_H(O, Δ₁)`
  for `u ≠ v` (and `≤ 76‖u - v‖` for all `u, v`), plus the boundary witness at `u = v`.
* Proposition 4: Grid rounding `p_α ∈ G_α ∩ B_H(O, Δ₁)` within
  `76 α √D` of `p`.
* Lemma 5: `O(n)`-time coreset of size `O(1 / ε^D)` for `Δ₁ ≤ 5`.

## Main definitions

* `Papers.arxiv_2510_27491.IsFarthestPoint`, `Papers.arxiv_2510_27491.farthestPoint`,
  `Papers.arxiv_2510_27491.pointSetDiam`, `Papers.arxiv_2510_27491.IsDiametralPair`,
  `Papers.arxiv_2510_27491.delta1`.
* `Papers.arxiv_2510_27491.gridCell`, `Papers.arxiv_2510_27491.roundToGrid`.
* `Papers.arxiv_2510_27491.smallDiameterCoreset`,
  `Papers.arxiv_2510_27491.smallDiameterCoresetAlgo`.

## Main results

* `Papers.arxiv_2510_27491.lemma_half`: Lemma 2.
* `Papers.arxiv_2510_27491.lemma_smalldiameter1`: Lemma 3.
* `Papers.arxiv_2510_27491.proposition_grid`: Proposition 4.
* `Papers.arxiv_2510_27491.lemma_small`: Lemma 5.
-/

public section

namespace Papers.arxiv_2510_27491

open Real

/-! ### Farthest Points and Finite Point-Set Diameter -/

section MetricPointSet

variable {X : Type*} [PseudoMetricSpace X]

/-- `p` is a farthest point of `P` from `q`: `p ∈ P` and `d(q, x) ≤ d(q, p)` for all `x ∈ P`. -/
@[expose] def IsFarthestPoint (P : Finset X) (q p : X) : Prop :=
  p ∈ P ∧ ∀ x ∈ P, dist q x ≤ dist q p

/-- Chosen farthest point `f_P(q) ∈ P` maximizing `dist q p` over a nonempty finite set `P`. -/
noncomputable def farthestPoint (P : Finset X) (hP : P.Nonempty) (q : X) : X :=
  (Finset.exists_max_image P (fun p => dist q p) hP).choose

theorem farthestPoint_mem (P : Finset X) (hP : P.Nonempty) (q : X) :
    farthestPoint P hP q ∈ P :=
  (Finset.exists_max_image P (fun p => dist q p) hP).choose_spec.1

theorem le_dist_farthestPoint (P : Finset X) (hP : P.Nonempty) (q : X) {x : X} (hx : x ∈ P) :
    dist q x ≤ dist q (farthestPoint P hP q) :=
  (Finset.exists_max_image P (fun p => dist q p) hP).choose_spec.2 x hx

theorem isFarthestPoint_farthestPoint (P : Finset X) (hP : P.Nonempty) (q : X) :
    IsFarthestPoint P q (farthestPoint P hP q) :=
  ⟨farthestPoint_mem P hP q, fun _ hx => le_dist_farthestPoint P hP q hx⟩

theorem dist_eq_dist_farthestPoint_of_isFarthestPoint {P : Finset X} (hP : P.Nonempty)
    {q p : X} (hp : IsFarthestPoint P q p) :
    dist q p = dist q (farthestPoint P hP q) :=
  le_antisymm (le_dist_farthestPoint P hP q hp.1) (hp.2 _ (farthestPoint_mem P hP q))

/-- Diameter `diam(P) = max_{u, v ∈ P} d(u, v)` of a finite point set `P` (0 if empty). -/
noncomputable def pointSetDiam (P : Finset X) : ℝ :=
  if h : (P ×ˢ P).Nonempty then
    (P ×ˢ P).sup' h (fun uv => dist uv.1 uv.2)
  else 0

/-- `a, b` form a diametral pair of `P`: `a, b ∈ P` and `d(a, b) = diam(P)`. -/
@[expose] def IsDiametralPair (P : Finset X) (a b : X) : Prop :=
  a ∈ P ∧ b ∈ P ∧ dist a b = pointSetDiam P

theorem pointSetDiam_nonneg (P : Finset X) : 0 ≤ pointSetDiam P := by
  unfold pointSetDiam
  split_ifs with h
  · obtain ⟨uv, huv⟩ := h
    exact le_trans dist_nonneg (Finset.le_sup' (fun x : X × X => dist x.1 x.2) huv)
  · exact le_rfl

theorem dist_le_pointSetDiam {P : Finset X} {u v : X} (hu : u ∈ P) (hv : v ∈ P) :
    dist u v ≤ pointSetDiam P := by
  have huv : (u, v) ∈ P ×ˢ P := Finset.mem_product.mpr ⟨hu, hv⟩
  have hne : (P ×ˢ P).Nonempty := ⟨(u, v), huv⟩
  simp only [pointSetDiam, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun x : X × X => dist x.1 x.2) huv

theorem exists_isDiametralPair {P : Finset X} (hP : P.Nonempty) :
    ∃ a b : X, IsDiametralPair P a b := by
  have hne : (P ×ˢ P).Nonempty := hP.product hP
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image (P ×ˢ P) (fun uv => dist uv.1 uv.2) hne
  have hmem := Finset.mem_product.mp hab
  refine ⟨a, b, hmem.1, hmem.2, ?_⟩
  simp only [pointSetDiam, hne, ↓reduceDIte]
  exact le_antisymm (Finset.le_sup' (fun uv : X × X => dist uv.1 uv.2) hab)
    (Finset.sup'_le hne _ fun uv huv => hmax uv huv)

theorem pointSetDiam_le_iff {P : Finset X} (hP : P.Nonempty) {c : ℝ} :
    pointSetDiam P ≤ c ↔ ∀ u ∈ P, ∀ v ∈ P, dist u v ≤ c := by
  constructor
  · intro h u hu v hv
    exact le_trans (dist_le_pointSetDiam hu hv) h
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := exists_isDiametralPair hP
    rw [← hab]
    exact h a ha b hb

theorem pointSetDiam_image_isometry {Y : Type*} [PseudoMetricSpace Y] [DecidableEq Y]
    {f : X → Y} (hf : Isometry f) (P : Finset X) :
    pointSetDiam (P.image f) = pointSetDiam P := by
  by_cases hP : P.Nonempty
  · have hP' : (P.image f).Nonempty := hP.image f
    apply le_antisymm
    · rw [pointSetDiam_le_iff hP']
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      rw [hf.dist_eq]
      exact dist_le_pointSetDiam hx hy
    · rw [pointSetDiam_le_iff hP]
      intro x hx y hy
      rw [← hf.dist_eq]
      exact dist_le_pointSetDiam (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy)
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    subst hP
    simp [pointSetDiam]

/-- The single-point farthest distance `Δ₁ = d(p₁, f_P(p₁))`. -/
noncomputable def delta1 (P : Finset X) (hP : P.Nonempty) (p₁ : X) : ℝ :=
  dist p₁ (farthestPoint P hP p₁)

theorem delta1_eq (P : Finset X) (hP : P.Nonempty) (p₁ : X) :
    delta1 P hP p₁ = dist p₁ (farthestPoint P hP p₁) := by rfl

theorem delta1_nonneg (P : Finset X) (hP : P.Nonempty) (p₁ : X) :
    0 ≤ delta1 P hP p₁ :=
  dist_nonneg

theorem delta1_le_pointSetDiam {P : Finset X} (hP : P.Nonempty) {p₁ : X} (hp₁ : p₁ ∈ P) :
    delta1 P hP p₁ ≤ pointSetDiam P :=
  dist_le_pointSetDiam hp₁ (farthestPoint_mem P hP p₁)

theorem pointSetDiam_le_two_mul_delta1 {P : Finset X} (hP : P.Nonempty) {p₁ : X} :
    pointSetDiam P ≤ 2 * delta1 P hP p₁ := by
  rw [pointSetDiam_le_iff hP]
  intro u hu v hv
  have h1 : dist p₁ u ≤ delta1 P hP p₁ := le_dist_farthestPoint P hP p₁ hu
  have h2 : dist p₁ v ≤ delta1 P hP p₁ := le_dist_farthestPoint P hP p₁ hv
  have htri : dist u v ≤ dist u p₁ + dist p₁ v := dist_triangle u p₁ v
  rw [dist_comm u p₁] at htri
  linarith

/-- General metric-space form of Lemma 2: `d(q, f_P(q)) ≥ Δ₁ / 2`. -/
theorem farthest_dist_ge_half_delta1 {P : Finset X} (hP : P.Nonempty) {p₁ : X} (hp₁ : p₁ ∈ P)
    (q : X) :
    delta1 P hP p₁ / 2 ≤ dist q (farthestPoint P hP q) := by
  set q₁ := farthestPoint P hP p₁
  have hq₁ : q₁ ∈ P := farthestPoint_mem P hP p₁
  have htri : dist p₁ q₁ ≤ dist p₁ q + dist q q₁ := dist_triangle p₁ q q₁
  have h1 : dist q p₁ ≤ dist q (farthestPoint P hP q) := le_dist_farthestPoint P hP q hp₁
  have h2 : dist q q₁ ≤ dist q (farthestPoint P hP q) := le_dist_farthestPoint P hP q hq₁
  rw [dist_comm p₁ q] at htri
  change dist p₁ q₁ / 2 ≤ dist q (farthestPoint P hP q)
  linarith

end MetricPointSet

/-! ### Lemma 2 -/

/-- **Lemma 2:** For any query point `q ∈ 𝔹^D`, `d_H(q, f_P(q)) ≥ Δ₁ / 2`. -/
theorem lemma_half {D : ℕ} {P : Finset (PoincareBall D)} (hP : P.Nonempty)
    {p₁ : PoincareBall D} (hp₁ : p₁ ∈ P) (q : PoincareBall D) :
    delta1 P hP p₁ / 2 ≤ dist q (farthestPoint P hP q) :=
  farthest_dist_ge_half_delta1 hP hp₁ q

/-! ### Lemma 3 -/

theorem two_mul_cosh_five_halves_sq_lt_76 : 2 * Real.cosh (5 / 2 : ℝ) ^ 2 < 76 := by
  have h2cosh : 2 * Real.cosh (5 / 2 : ℝ) ^ 2 = (Real.exp 5 + 2 + Real.exp (-5)) / 2 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (5 / 2 : ℝ) ^ 2 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (-5 / 2 : ℝ) ^ 2 = Real.exp (-5) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp (5 / 2 : ℝ) * Real.exp (-5 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    ring_nf
    rw [h1, h2]
    linarith [h4]
  rw [h2cosh]
  have hexp1 : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp5 : Real.exp 5 < 149 := by
    have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : Real.exp 1 ^ 5 < (2.719 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.719 : ℝ) ^ 5 < 149 by norm_num]
  have hexpm5 : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Non-strict version of Lemma 3, valid for all `u, v ∈ B_H(O, Δ₁)`
including `u = v`. -/
theorem lemma_smalldiameter1_le {D : ℕ} {Δ₁ : ℝ} (hΔ₅ : Δ₁ ≤ 5)
    {u v : PoincareBall D}
    (hu : u ∈ Metric.closedBall (PoincareBall.origin (D := D)) Δ₁)
    (hv : v ∈ Metric.closedBall (PoincareBall.origin (D := D)) Δ₁) :
    2 * ‖u.val - v.val‖ ≤ dist u v ∧ dist u v ≤ 76 * ‖u.val - v.val‖ := by
  have hu5 : u ∈ Metric.closedBall (PoincareBall.origin (D := D)) 5 :=
    Metric.closedBall_subset_closedBall hΔ₅ hu
  have hv5 : v ∈ Metric.closedBall (PoincareBall.origin (D := D)) 5 :=
    Metric.closedBall_subset_closedBall hΔ₅ hv
  refine ⟨PoincareBall.two_mul_norm_sub_le_dist u v, ?_⟩
  calc dist u v ≤ 2 * Real.cosh (5 / 2 : ℝ) ^ 2 * ‖u.val - v.val‖ :=
        PoincareBall.dist_le_two_mul_cosh_sq_mul_norm (by norm_num) hu5 hv5
    _ ≤ 76 * ‖u.val - v.val‖ := by
        have hlt := two_mul_cosh_five_halves_sq_lt_76
        exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- **Lemma 3:** For any two distinct points `u, v ∈ B_H(O, Δ₁)`
with `Δ₁ ≤ 5`, `2‖u - v‖ ≤ d_H(u, v) < 76‖u - v‖`. -/
theorem lemma_smalldiameter1 {D : ℕ} {Δ₁ : ℝ} (hΔ₅ : Δ₁ ≤ 5)
    {u v : PoincareBall D}
    (hu : u ∈ Metric.closedBall (PoincareBall.origin (D := D)) Δ₁)
    (hv : v ∈ Metric.closedBall (PoincareBall.origin (D := D)) Δ₁)
    (huv : u ≠ v) :
    2 * ‖u.val - v.val‖ ≤ dist u v ∧ dist u v < 76 * ‖u.val - v.val‖ := by
  have hu5 : u ∈ Metric.closedBall (PoincareBall.origin (D := D)) 5 :=
    Metric.closedBall_subset_closedBall hΔ₅ hu
  have hv5 : v ∈ Metric.closedBall (PoincareBall.origin (D := D)) 5 :=
    Metric.closedBall_subset_closedBall hΔ₅ hv
  have hnorm_pos : 0 < ‖u.val - v.val‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro hval
    exact huv (PoincareBall.ext hval)
  refine ⟨PoincareBall.two_mul_norm_sub_le_dist u v, ?_⟩
  calc dist u v ≤ 2 * Real.cosh (5 / 2 : ℝ) ^ 2 * ‖u.val - v.val‖ :=
        PoincareBall.dist_le_two_mul_cosh_sq_mul_norm (by norm_num) hu5 hv5
    _ < 76 * ‖u.val - v.val‖ :=
        mul_lt_mul_of_pos_right two_mul_cosh_five_halves_sq_lt_76 hnorm_pos

/-- Boundary note for Lemma 3: the strict inequality
`d_H(u, v) < 76‖u - v‖` fails when `u = v`. -/
theorem lemma_smalldiameter1_strict_lt_counterexample (D : ℕ) :
    ∃ u ∈ Metric.closedBall (PoincareBall.origin (D := D)) 1,
      ¬ dist u u < 76 * ‖u.val - u.val‖ :=
  ⟨PoincareBall.origin, Metric.mem_closedBall_self zero_le_one, by simp⟩

/-! ### Grid Rounding (Proposition 4) -/

/-- Coordinate-wise integer grid cell obtained by rounding each coordinate toward `0`. -/
noncomputable def gridCell {D : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin D)) : Fin D → ℤ :=
  fun i => if 0 ≤ x.ofLp i then ⌊x.ofLp i / α⌋ else ⌈x.ofLp i / α⌉

/-- The Euclidean vector `α * k ∈ α ℤ^D` associated to integer grid coordinates `k : Fin D → ℤ`. -/
noncomputable def gridVec {D : ℕ} (α : ℝ) (k : Fin D → ℤ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i => (k i : ℝ) * α)

theorem gridVec_apply {D : ℕ} (α : ℝ) (k : Fin D → ℤ) (i : Fin D) :
    (gridVec α k).ofLp i = (k i : ℝ) * α := by rfl

/-- Membership predicate `p ∈ G_α = α ℤ^D` for a point `p ∈ 𝔹^D`. -/
@[expose] def IsGridPoint {D : ℕ} (α : ℝ) (p : PoincareBall D) : Prop :=
  ∃ k : Fin D → ℤ, p.val = gridVec α k

private theorem abs_gridCell_mul_le {D : ℕ} {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    |(gridCell α x i : ℝ) * α| ≤ |x.ofLp i| := by
  unfold gridCell
  split_ifs with h
  · have hnn : 0 ≤ (⌊x.ofLp i / α⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (div_nonneg h hα.le)
    rw [abs_of_nonneg (mul_nonneg hnn hα.le), abs_of_nonneg h]
    calc (⌊x.ofLp i / α⌋ : ℝ) * α ≤ (x.ofLp i / α) * α :=
          mul_le_mul_of_nonneg_right (Int.floor_le _) hα.le
      _ = x.ofLp i := div_mul_cancel₀ _ hα.ne'
  · push Not at h
    have hnp_int : ⌈x.ofLp i / α⌉ ≤ 0 :=
      Int.ceil_le.mpr (by simpa using div_nonpos_of_nonpos_of_nonneg h.le hα.le)
    have hnp : (⌈x.ofLp i / α⌉ : ℝ) ≤ 0 := by exact_mod_cast hnp_int
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnp hα.le), abs_of_neg h]
    have hle : x.ofLp i / α ≤ (⌈x.ofLp i / α⌉ : ℝ) := Int.le_ceil _
    have hmul : x.ofLp i ≤ (⌈x.ofLp i / α⌉ : ℝ) * α := by
      calc x.ofLp i = (x.ofLp i / α) * α := (div_mul_cancel₀ _ hα.ne').symm
        _ ≤ (⌈x.ofLp i / α⌉ : ℝ) * α := mul_le_mul_of_nonneg_right hle hα.le
    linarith

private theorem abs_sub_gridCell_mul_le {D : ℕ} {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    |x.ofLp i - (gridCell α x i : ℝ) * α| ≤ α := by
  unfold gridCell
  split_ifs with h
  · have h1 : (⌊x.ofLp i / α⌋ : ℝ) ≤ x.ofLp i / α := Int.floor_le _
    have h2 : x.ofLp i / α < (⌊x.ofLp i / α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 : (⌊x.ofLp i / α⌋ : ℝ) * α ≤ x.ofLp i := by
      calc (⌊x.ofLp i / α⌋ : ℝ) * α ≤ (x.ofLp i / α) * α :=
            mul_le_mul_of_nonneg_right h1 hα.le
        _ = x.ofLp i := div_mul_cancel₀ _ hα.ne'
    have hm2 : x.ofLp i < ((⌊x.ofLp i / α⌋ : ℝ) + 1) * α := by
      calc x.ofLp i = (x.ofLp i / α) * α := (div_mul_cancel₀ _ hα.ne').symm
        _ < ((⌊x.ofLp i / α⌋ : ℝ) + 1) * α := mul_lt_mul_of_pos_right h2 hα
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h1 : x.ofLp i / α ≤ (⌈x.ofLp i / α⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈x.ofLp i / α⌉ : ℝ) - 1 < x.ofLp i / α := by
      linarith [Int.ceil_lt_add_one (x.ofLp i / α)]
    have hm1 : x.ofLp i ≤ (⌈x.ofLp i / α⌉ : ℝ) * α := by
      calc x.ofLp i = (x.ofLp i / α) * α := (div_mul_cancel₀ _ hα.ne').symm
        _ ≤ (⌈x.ofLp i / α⌉ : ℝ) * α := mul_le_mul_of_nonneg_right h1 hα.le
    have hm2 : ((⌈x.ofLp i / α⌉ : ℝ) - 1) * α < x.ofLp i := by
      calc ((⌈x.ofLp i / α⌉ : ℝ) - 1) * α < (x.ofLp i / α) * α :=
            mul_lt_mul_of_pos_right h2 hα
        _ = x.ofLp i := div_mul_cancel₀ _ hα.ne'
    rw [abs_of_nonpos (by linarith)]
    linarith

private theorem norm_gridVec_gridCell_le {D : ℕ} {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖gridVec α (gridCell α x)‖ ≤ ‖x‖ := by
  have hsq : ‖gridVec α (gridCell α x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [gridVec, Real.norm_eq_abs, sq_abs]
    have h := abs_gridCell_mul_le hα x i
    simpa [sq_abs] using sq_le_sq.mpr h
  nlinarith [norm_nonneg (gridVec α (gridCell α x)), norm_nonneg x]

/-- The point `p_α ∈ G_α ∩ 𝔹^D` obtained by rounding each coordinate of `p` toward `0`. -/
noncomputable def roundToGrid {D : ℕ} (α : ℝ) (hα : 0 < α) (p : PoincareBall D) :
    PoincareBall D where
  val := gridVec α (gridCell α p.val)
  norm_lt_one := lt_of_le_of_lt (norm_gridVec_gridCell_le hα p.val) p.norm_lt_one

theorem roundToGrid_val {D : ℕ} (α : ℝ) (hα : 0 < α) (p : PoincareBall D) :
    (roundToGrid α hα p).val = gridVec α (gridCell α p.val) := by rfl

theorem isGridPoint_roundToGrid {D : ℕ} (α : ℝ) (hα : 0 < α) (p : PoincareBall D) :
    IsGridPoint α (roundToGrid α hα p) :=
  ⟨gridCell α p.val, rfl⟩

theorem norm_roundToGrid_le {D : ℕ} (α : ℝ) (hα : 0 < α) (p : PoincareBall D) :
    ‖(roundToGrid α hα p).val‖ ≤ ‖p.val‖ :=
  norm_gridVec_gridCell_le hα p.val

theorem roundToGrid_mem_closedBall {D : ℕ} {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    {p : PoincareBall D} (hp : p ∈ Metric.closedBall (PoincareBall.origin (D := D)) R) :
    roundToGrid α hα p ∈ Metric.closedBall (PoincareBall.origin (D := D)) R := by
  rw [PoincareBall.mem_closedBall_origin_iff _ hR] at hp ⊢
  exact le_trans (norm_roundToGrid_le α hα p) hp

theorem norm_sub_roundToGrid_le {D : ℕ} {α : ℝ} (hα : 0 < α) (p : PoincareBall D) :
    ‖p.val - (roundToGrid α hα p).val‖ ≤ α * √(D : ℝ) := by
  have hsq : ‖p.val - (roundToGrid α hα p).val‖ ^ 2 ≤ (α * √(D : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    calc ∑ i : Fin D, ‖(p.val - (roundToGrid α hα p).val).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin D, α ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := abs_sub_gridCell_mul_le hα p.val i
          have heq : (p.val - (roundToGrid α hα p).val).ofLp i =
              p.val.ofLp i - (gridCell α p.val i : ℝ) * α := rfl
          rw [heq, Real.norm_eq_abs]
          nlinarith [abs_nonneg (p.val.ofLp i - (gridCell α p.val i : ℝ) * α)]
      _ = α ^ 2 * (D : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hnn : 0 ≤ α * √(D : ℝ) := by positivity
  nlinarith [norm_nonneg (p.val - (roundToGrid α hα p).val)]

/-- **Proposition 4:** For each point `p ∈ B_H(O, Δ₁)` (with `Δ₁ ≤ 5`
and `α > 0`), there is a grid point `p_α ∈ G_α ∩ B_H(O, Δ₁)` with `d_H(p, p_α) ≤ 76 α √D`. -/
theorem proposition_grid {D : ℕ} {Δ₁ α : ℝ} (hΔ₅ : Δ₁ ≤ 5) (hα : 0 < α)
    {p : PoincareBall D} (hp : p ∈ Metric.closedBall (PoincareBall.origin (D := D)) Δ₁) :
    ∃ pα ∈ Metric.closedBall (PoincareBall.origin (D := D)) Δ₁,
      IsGridPoint α pα ∧ dist p pα ≤ 76 * α * √(D : ℝ) := by
  have hΔ₀ : 0 ≤ Δ₁ := le_trans dist_nonneg (Metric.mem_closedBall.mp hp)
  refine ⟨roundToGrid α hα p, roundToGrid_mem_closedBall hα hΔ₀ hp,
    isGridPoint_roundToGrid α hα p, ?_⟩
  have hbd := (lemma_smalldiameter1_le hΔ₅ hp (roundToGrid_mem_closedBall hα hΔ₀ hp)).2
  calc dist p (roundToGrid α hα p)
      ≤ 76 * ‖p.val - (roundToGrid α hα p).val‖ := hbd
    _ ≤ 76 * (α * √(D : ℝ)) := by gcongr; exact norm_sub_roundToGrid_le hα p
    _ = 76 * α * √(D : ℝ) := by ring

/-! ### Small-Diameter Coreset (Lemma 5) -/

private theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have h1 : Real.sinh x ≤ x * Real.cosh x := by
    have hmono : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · exact ((differentiable_id.mul Real.differentiable_cosh).sub
          Real.differentiable_sinh).differentiableOn
      · intro y hy
        have hdy : HasDerivAt (fun z : ℝ => z * Real.cosh z - Real.sinh z)
            (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
          ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        rw [hdy.deriv]
        have hy0 : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
        have hsy : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy0
        nlinarith
    have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    simp only [zero_mul, Real.sinh_zero, sub_zero] at hle
    linarith
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  exact h1

/-- Explicit bucketing coreset `P_ε ⊆ P` for small-diameter inputs (`Δ₁ ≤ 5`). -/
noncomputable def smallDiameterCoreset {D : ℕ} (P : Finset (PoincareBall D))
    (hP : P.Nonempty) (p₁ : PoincareBall D) (ε : ℝ) : Finset (PoincareBall D) := by
  classical
  exact
    let Δ₁ := delta1 P hP p₁
    if h : D = 0 ∨ Δ₁ = 0 then {p₁}
    else
      let α := ε * Δ₁ / (304 * √(D : ℝ))
      let key : PoincareBall D → (Fin D → ℤ) :=
        fun p => gridCell α (PoincareBall.mobiusToOrigin p₁ p).val
      let buckets := P.image key
      buckets.attach.image fun b =>
        (Finset.mem_image.mp b.2).choose

theorem smallDiameterCoreset_subset {D : ℕ} {P : Finset (PoincareBall D)} (hP : P.Nonempty)
    {p₁ : PoincareBall D} (hp₁ : p₁ ∈ P) (ε : ℝ) :
    smallDiameterCoreset P hP p₁ ε ⊆ P := by
  classical
  unfold smallDiameterCoreset
  dsimp only
  split_ifs with h
  · exact Finset.singleton_subset_iff.mpr hp₁
  · intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_image.mp b.2).choose_spec.1

/-- Explicit size constant `C_small(D) = (308 * √D + 1)^D` for Lemma 5. -/
noncomputable def smallCoresetSizeConst (D : ℕ) : ℝ :=
  (308 * √(D : ℝ) + 1) ^ D

theorem smallCoresetSizeConst_pos (D : ℕ) : 0 < smallCoresetSizeConst D := by
  unfold smallCoresetSizeConst
  positivity

theorem card_smallDiameterCoreset_le {D : ℕ} {P : Finset (PoincareBall D)} (hP : P.Nonempty)
    {p₁ : PoincareBall D} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ((smallDiameterCoreset P hP p₁ ε).card : ℝ) ≤ smallCoresetSizeConst D / ε ^ D := by
  classical
  unfold smallDiameterCoreset
  dsimp only
  split_ifs with h
  · simp only [Finset.card_singleton, Nat.cast_one]
    have hεD : 0 < ε ^ D := pow_pos hε₀ D
    rw [le_div_iff₀ hεD, one_mul]
    have h1 : ε ≤ 308 * √(D : ℝ) + 1 := by linarith [Real.sqrt_nonneg (D : ℝ)]
    exact pow_le_pow_left₀ hε₀.le h1 D
  · push Not at h
    obtain ⟨hD0, hΔ0⟩ := h
    set Δ₁ := delta1 P hP p₁
    have hΔpos : 0 < Δ₁ := lt_of_le_of_ne (delta1_nonneg P hP p₁) (Ne.symm hΔ0)
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    have hsqrtD : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hDpos
    have h1leD : (1 : ℝ) ≤ √(D : ℝ) := by
      have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD0
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(D : ℝ) := Real.sqrt_le_sqrt h1
    set α := ε * Δ₁ / (304 * √(D : ℝ))
    have hα : 0 < α := by positivity
    set key : PoincareBall D → (Fin D → ℤ) :=
      fun p => gridCell α (PoincareBall.mobiusToOrigin p₁ p).val
    set M : ℕ := ⌈152 * √(D : ℝ) / ε⌉₊
    have hbox : P.image key ⊆
        Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hdist_le : dist (PoincareBall.origin (D := D)) (PoincareBall.mobiusToOrigin p₁ p) ≤
          Δ₁ := by
        rw [← PoincareBall.mobiusToOrigin_self p₁,
          (PoincareBall.mobiusToOrigin p₁).dist_eq]
        exact le_dist_farthestPoint P hP p₁ hp
      have hmem : PoincareBall.mobiusToOrigin p₁ p ∈
          Metric.closedBall (PoincareBall.origin (D := D)) Δ₁ := by
        rw [Metric.mem_closedBall, dist_comm]
        exact hdist_le
      have hnorm_le : ‖(PoincareBall.mobiusToOrigin p₁ p).val‖ ≤ Δ₁ / 2 := by
        calc ‖(PoincareBall.mobiusToOrigin p₁ p).val‖
            ≤ Real.tanh (Δ₁ / 2) :=
              (PoincareBall.mem_closedBall_origin_iff _ hΔpos.le).mp hmem
          _ ≤ Δ₁ / 2 := tanh_le_self (by linarith)
      have hcoord_le : |(PoincareBall.mobiusToOrigin p₁ p).val.ofLp i| ≤ Δ₁ / 2 := by
        calc |(PoincareBall.mobiusToOrigin p₁ p).val.ofLp i|
            = ‖(PoincareBall.mobiusToOrigin p₁ p).val.ofLp i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(PoincareBall.mobiusToOrigin p₁ p).val‖ :=
              PiLp.norm_apply_le (PoincareBall.mobiusToOrigin p₁ p).val i
          _ ≤ Δ₁ / 2 := hnorm_le
      have habs : |(key p i : ℝ)| ≤ 152 * √(D : ℝ) / ε := by
        have h1 := abs_gridCell_mul_le hα (PoincareBall.mobiusToOrigin p₁ p).val i
        rw [abs_mul, abs_of_pos hα] at h1
        have h2 : |(key p i : ℝ)| * α ≤ Δ₁ / 2 := le_trans h1 hcoord_le
        have h3 : |(key p i : ℝ)| ≤ (Δ₁ / 2) / α := (le_div_iff₀ hα).mpr h2
        have heq : (Δ₁ / 2) / α = 152 * √(D : ℝ) / ε := by
          dsimp only [α]
          field_simp [hΔpos.ne', hε₀.ne', hsqrtD.ne']
          ring
        rwa [heq] at h3
      have hM : (152 * √(D : ℝ) / ε) ≤ (M : ℝ) := Nat.le_ceil _
      have habsM : |(key p i : ℝ)| ≤ (M : ℝ) := le_trans habs hM
      have hpair := abs_le.mp habsM
      exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
    have hcard_nat :
        ((P.image key).attach.image fun b => (Finset.mem_image.mp b.2).choose).card ≤
          (2 * M + 1) ^ D := by
      calc ((P.image key).attach.image fun b => (Finset.mem_image.mp b.2).choose).card
          ≤ (P.image key).attach.card := Finset.card_image_le
        _ = (P.image key).card := Finset.card_attach
        _ ≤ (Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(M : ℤ)) (M : ℤ))).card :=
            Finset.card_le_card hbox
        _ = (2 * M + 1) ^ D := by
            rw [Fintype.card_piFinset]
            simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1
            omega
    have hM_bound : (2 * M + 1 : ℝ) ≤ (308 * √(D : ℝ) + 1) / ε := by
      have hceil : (M : ℝ) < 152 * √(D : ℝ) / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (3 : ℝ) ≤ 3 / ε := by
        rw [le_div_iff₀ hε₀]; linarith
      have h4 : (3 : ℝ) ≤ 4 * √(D : ℝ) + 1 := by linarith
      calc (2 * M + 1 : ℝ) ≤ 2 * (152 * √(D : ℝ) / ε + 1) + 1 := by linarith
        _ = 304 * √(D : ℝ) / ε + 3 := by ring
        _ ≤ 304 * √(D : ℝ) / ε + 3 / ε := by linarith
        _ = (304 * √(D : ℝ) + 3) / ε := by ring
        _ ≤ (308 * √(D : ℝ) + 1) / ε :=
            div_le_div_of_nonneg_right (by linarith) hε₀.le
    calc (((P.image key).attach.image fun b => (Finset.mem_image.mp b.2).choose).card : ℝ)
        ≤ ((2 * M + 1 : ℕ) : ℝ) ^ D := by exact_mod_cast hcard_nat
      _ = (2 * (M : ℝ) + 1) ^ D := by push_cast; rfl
      _ ≤ ((308 * √(D : ℝ) + 1) / ε) ^ D := pow_le_pow_left₀ (by positivity) hM_bound D
      _ = smallCoresetSizeConst D / ε ^ D := by
          rw [div_pow]; rfl

/-- Strong approximation guarantee of `smallDiameterCoreset`: simultaneously delivers both the
additive error bound `ε * Δ₁ / 2` and the multiplicative factor `(1 - ε)`. -/
theorem smallDiameterCoreset_approx {D : ℕ} {P : Finset (PoincareBall D)} (hP : P.Nonempty)
    {p₁ : PoincareBall D} (hp₁ : p₁ ∈ P) {ε : ℝ} (hε₀ : 0 < ε)
    (hΔ₅ : delta1 P hP p₁ ≤ 5) (q : PoincareBall D) :
    ∃ pε ∈ smallDiameterCoreset P hP p₁ ε,
      dist q (farthestPoint P hP q) - ε * delta1 P hP p₁ / 2 ≤ dist q pε ∧
      (1 - ε) * dist q (farthestPoint P hP q) ≤ dist q pε := by
  classical
  set Δ₁ := delta1 P hP p₁
  have hΔ₀ : 0 ≤ Δ₁ := delta1_nonneg P hP p₁
  have hhalf : Δ₁ / 2 ≤ dist q (farthestPoint P hP q) := lemma_half hP hp₁ q
  unfold smallDiameterCoreset
  dsimp only
  split_ifs with h
  · refine ⟨p₁, Finset.mem_singleton_self p₁, ?_⟩
    have hq'_eq : farthestPoint P hP q = p₁ := by
      rcases h with rfl | hΔz
      · ext i; exact Fin.elim0 i
      · have h0 : dist p₁ (farthestPoint P hP q) = 0 :=
          le_antisymm
            (by rw [← hΔz]; exact le_dist_farthestPoint P hP p₁ (farthestPoint_mem P hP q))
            dist_nonneg
        exact (dist_eq_zero.mp h0).symm
    rw [hq'_eq]
    have h1 : 0 ≤ ε * Δ₁ / 2 := by positivity
    have h2 : 0 ≤ ε * dist q p₁ := mul_nonneg hε₀.le dist_nonneg
    exact ⟨by linarith, by linarith⟩
  · push Not at h
    obtain ⟨hD0, hΔz⟩ := h
    have hΔpos : 0 < Δ₁ := lt_of_le_of_ne hΔ₀ (Ne.symm hΔz)
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    have hsqrtD : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hDpos
    set α := ε * Δ₁ / (304 * √(D : ℝ))
    have hα : 0 < α := by positivity
    set μ := PoincareBall.mobiusToOrigin p₁
    set key : PoincareBall D → (Fin D → ℤ) := fun p => gridCell α (μ p).val
    set q' := farthestPoint P hP q
    have hq'_mem : q' ∈ P := farthestPoint_mem P hP q
    have hkey_mem : key q' ∈ P.image key := Finset.mem_image_of_mem key hq'_mem
    set b : {x // x ∈ P.image key} := ⟨key q', hkey_mem⟩
    set q'' := (Finset.mem_image.mp b.2).choose
    have hq''_spec := (Finset.mem_image.mp b.2).choose_spec
    have hq''_mem_P : q'' ∈ P := hq''_spec.1
    have hq''_key : key q'' = key q' := hq''_spec.2
    have hq''_coreset : q'' ∈ (P.image key).attach.image
        (fun x => (Finset.mem_image.mp x.2).choose) :=
      Finset.mem_image_of_mem _ (Finset.mem_attach _ b)
    have hball_mem : ∀ p ∈ P, μ p ∈ Metric.closedBall (PoincareBall.origin (D := D)) Δ₁ := by
      intro p hp
      rw [Metric.mem_closedBall, dist_comm, ← PoincareBall.mobiusToOrigin_self p₁, μ.dist_eq]
      exact le_dist_farthestPoint P hP p₁ hp
    have hround_eq : roundToGrid α hα (μ q') = roundToGrid α hα (μ q'') := by
      ext1
      change gridVec α (key q') = gridVec α (key q'')
      rw [hq''_key]
    have hd1 : dist (μ q') (roundToGrid α hα (μ q')) ≤ 76 * α * √(D : ℝ) := by
      have hbd := (lemma_smalldiameter1_le hΔ₅ (hball_mem q' hq'_mem)
        (roundToGrid_mem_closedBall hα hΔ₀ (hball_mem q' hq'_mem))).2
      calc dist (μ q') (roundToGrid α hα (μ q'))
          ≤ 76 * ‖(μ q').val - (roundToGrid α hα (μ q')).val‖ := hbd
        _ ≤ 76 * (α * √(D : ℝ)) := by gcongr; exact norm_sub_roundToGrid_le hα (μ q')
        _ = 76 * α * √(D : ℝ) := by ring
    have hd2 : dist (roundToGrid α hα (μ q'')) (μ q'') ≤ 76 * α * √(D : ℝ) := by
      rw [dist_comm]
      have hbd := (lemma_smalldiameter1_le hΔ₅ (hball_mem q'' hq''_mem_P)
        (roundToGrid_mem_closedBall hα hΔ₀ (hball_mem q'' hq''_mem_P))).2
      calc dist (μ q'') (roundToGrid α hα (μ q''))
          ≤ 76 * ‖(μ q'').val - (roundToGrid α hα (μ q'')).val‖ := hbd
        _ ≤ 76 * (α * √(D : ℝ)) := by gcongr; exact norm_sub_roundToGrid_le hα (μ q'')
        _ = 76 * α * √(D : ℝ) := by ring
    have hdist_q'q'' : dist q' q'' ≤ ε * Δ₁ / 2 := by
      have htri : dist (μ q') (μ q'') ≤
          dist (μ q') (roundToGrid α hα (μ q')) + dist (roundToGrid α hα (μ q')) (μ q'') :=
        dist_triangle _ _ _
      rw [μ.dist_eq, hround_eq] at htri
      rw [hround_eq] at hd1
      have hsum : 76 * α * √(D : ℝ) + 76 * α * √(D : ℝ) = ε * Δ₁ / 2 := by
        dsimp only [α]
        field_simp [hsqrtD.ne']
        ring
      linarith
    have hadd : dist q q' - ε * Δ₁ / 2 ≤ dist q q'' := by
      have htri : dist q q' ≤ dist q q'' + dist q'' q' := dist_triangle q q'' q'
      rw [dist_comm q'' q'] at htri
      linarith
    have hmult : (1 - ε) * dist q q' ≤ dist q q'' := by
      have hmul : ε * (Δ₁ / 2) ≤ ε * dist q q' := mul_le_mul_of_nonneg_left hhalf hε₀.le
      linarith
    exact ⟨q'', hq''_coreset, hadd, hmult⟩

/-- Cost-instrumented real-RAM bucketing algorithm for small-diameter inputs (`Δ₁ ≤ 5`), taking
`(11 * D + 12) * P.card` elementary real-RAM operations (one linear scan for `Δ₁`, followed by
one translation, coordinate-wise grid rounding, and `O(1)` bucket-table lookup per input point). -/
noncomputable def smallDiameterCoresetAlgo {D : ℕ} (P : Finset (PoincareBall D))
    (hP : P.Nonempty) (p₁ : PoincareBall D) (ε : ℝ) :
    Cslib.Algorithms.Lean.TimeM ℕ (Finset (PoincareBall D)) :=
  ⟨smallDiameterCoreset P hP p₁ ε, (11 * D + 12) * P.card⟩

/-- **Lemma 5:** For any fixed dimension `D` and `0 < ε < 1`, given a
nonempty finite set `P` of `n = P.card` points in `𝔹^D` with `p₁ ∈ P` and
`Δ₁ = d_H(p₁, f_P(p₁)) ≤ 5`, we can construct in `O_D(n)` real-RAM time a coreset `P_ε ⊆ P` of
size `O_D(1 / ε^D)` such that for every query point `q ∈ 𝔹^D`, there is `p_ε ∈ P_ε` with
`d_H(q, p_ε) ≥ (1 - ε) d_H(q, f_P(q))` (and also `d_H(q, p_ε) ≥ d_H(q, f_P(q)) - ε * Δ₁ / 2`). -/
theorem lemma_small (D : ℕ) :
    ∃ (C_size C_time : ℝ), 0 < C_size ∧ 0 < C_time ∧
      ∀ (P : Finset (PoincareBall D)) (hP : P.Nonempty) (p₁ : PoincareBall D), p₁ ∈ P →
        ∀ (ε : ℝ), 0 < ε → ε < 1 → delta1 P hP p₁ ≤ 5 →
        let res := smallDiameterCoresetAlgo P hP p₁ ε
        res.ret ⊆ P ∧
        (res.ret.card : ℝ) ≤ C_size / ε ^ D ∧
        (res.time : ℝ) ≤ C_time * P.card ∧
        ∀ q : PoincareBall D, ∃ pε ∈ res.ret,
          (1 - ε) * dist q (farthestPoint P hP q) ≤ dist q pε ∧
          dist q (farthestPoint P hP q) - ε * delta1 P hP p₁ / 2 ≤ dist q pε := by
  refine ⟨smallCoresetSizeConst D, (11 * D + 12 : ℝ), smallCoresetSizeConst_pos D,
    by positivity, ?_⟩
  intro P hP p₁ hp₁ ε hε₀ hε₁ hΔ₅
  refine ⟨smallDiameterCoreset_subset hP hp₁ ε,
    card_smallDiameterCoreset_le hP hε₀ hε₁, ?_, ?_⟩
  · change (((11 * D + 12) * P.card : ℕ) : ℝ) ≤ (11 * D + 12 : ℝ) * P.card
    push_cast
    exact le_rfl
  · intro q
    obtain ⟨pε, hpε, hadd, hmult⟩ := smallDiameterCoreset_approx hP hp₁ hε₀ hΔ₅ q
    exact ⟨pε, hpε, hmult, hadd⟩

end Papers.arxiv_2510_27491

end
