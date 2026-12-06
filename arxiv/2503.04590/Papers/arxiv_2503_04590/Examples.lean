module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Global
   Finite-time and Global Fixed-time stable Dynamical Systems for solving Inverse Quasi-variational
   inequality problems", arXiv:2503.04590v1, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2503_04590.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical Examples and Source Discrepancy Counterexamples (`arXiv:2503.04590`, Section 6)

Formalizes the two numerical examples in Section 6 of `arXiv:2503.04590` and provides compiling
counterexamples for the four source discrepancies documented in `README.md#formalization-notes`
under standard Lean axioms:

1. **Planar rectangular moving-set example (Example 6.1, lines 790–805)**:
   - Moving rectangle `exam1Phi u = {y | |y₀| ≤ |u₀| ∧ |y₁| ≤ |u₁|}` on `EuclideanSpace ℝ (Fin 2)`:
     nonemptiness, closedness, completeness, convexity, closed-form coordinatewise Hilbert
     projection `exam1Proj`, and `1`-Lipschitz moving-set projection bound
     `isMovingProjLip_exam1Phi`.
   - Linear operator `exam1F u = A u` for `A = [[3.2, 2], [-0.6, 1]]`: characteristic polynomial
     `(X - 2.2)(X - 2)`, explicit nonzero eigenvectors for `2.2` and `2`, unique IQVIP solution
     `u* = 0` (`existsUnique_isIQVIPSol_exam1`), explicit counterexample vectors showing that
     non-symmetric `A` does not have global strong monotonicity modulus `2` or Lipschitz constant
     `2.2`, and a concrete joint intended-domain witness (`f u = 3 • u`, `L = β = α = 3`, `μ = 1`)
     satisfying both `IsAssumptionA` and Eq. (3.3).
2. **Road-pricing traffic assignment problem (Example 6.2, lines 808–870)**:
   - Moving flow-bound box `roadPricingPhi a b u = {y | ∀ j, u_j + a_j ≤ y_j ≤ u_j + b_j}` on
     `EuclideanSpace ℝ (Fin n)`: nonemptiness, closedness, completeness, convexity, closed-form
     Hilbert projection `roadPricingProj`, `1`-Lipschitz moving-set projection bound (`μ = 1`), and
     the three-bridge parameter instance `A = (40, 0, 100)`, `B = (90, 50, 200)`.
   - Sign-reflected IQVIP equivalence (`roadPricing_iqvip_iff`), projection reflection identity
     (`hilbertProjection_neg_neg`), simplified projected step identity (`roadPricing_update_eq`),
     and BPR travel-time nonnegativity and strict monotonicity.
3. **Compiling source discrepancy counterexamples**:
   - `erratum_sec2_1_proj_iff_counterexample`: Euclidean `ℝ` counterexample to the unguarded
     projection characterization `v = P_C(u) ↔ ∀ w ∈ C, ⟪v - u, w - u⟫ ≤ 0`.
   - `erratum_lem2_2_beta_counterexample` and `erratum_lem2_2_part4_counterexample`: Euclidean `ℝ`
     counterexamples showing `IsAssumptionA` does not imply Lemma 2.2 Parts 2 or 4 without
     Eq. (3.3).
   - `erratum_thm3_1_posdef_counterexample`: Euclidean `ℝ` counterexample (`V = 0`, `T = id`)
     showing finite-time Lyapunov stability requires positive definiteness of `V`.
   - `erratum_thm5_2_ceil_sign_counterexample`: positive parameter instance showing the ceiling
     horizon `n* = ⌈ν π / (2 λ √(s₁ s₂))⌉` makes `π / 2 - (√(s₁ s₂) / ν) λ n* < 0`.
-/

public section

open Filter Function Matrix Metric Polynomial Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2503_04590

/-! ### 1. Scalar Box-Clipping Inequalities -/

section BoxClipHelpers

private lemma abs_clipSymm_sub_le {r₁ r₂ w : ℝ} :
    |max (-r₁) (min r₁ w) - max (-r₂) (min r₂ w)| ≤ |r₁ - r₂| := by
  have h1 : max (-r₁) (min r₁ w) ≤ max (-r₂) (min r₂ w) + |r₁ - r₂| := by
    have hd : r₁ - r₂ ≤ |r₁ - r₂| := le_abs_self _
    have hnd : -r₁ + r₂ ≤ |r₁ - r₂| := by linarith [neg_abs_le (r₁ - r₂)]
    refine max_le ?_ ?_
    · calc -r₁ = -r₂ + (-r₁ + r₂) := by ring
        _ ≤ max (-r₂) (min r₂ w) + |r₁ - r₂| := add_le_add (le_max_left _ _) hnd
    · rcases le_total r₂ w with hle | hge
      · have hmin : min r₂ w = r₂ := min_eq_left hle
        calc min r₁ w ≤ r₁ := min_le_left _ _
          _ = r₂ + (r₁ - r₂) := by ring
          _ ≤ min r₂ w + |r₁ - r₂| := by rw [hmin]; exact add_le_add le_rfl hd
          _ ≤ max (-r₂) (min r₂ w) + |r₁ - r₂| := add_le_add (le_max_right _ _) le_rfl
      · have hmin : min r₂ w = w := min_eq_right hge
        have hnn : 0 ≤ |r₁ - r₂| := abs_nonneg _
        calc min r₁ w ≤ w := min_le_right _ _
          _ = min r₂ w := hmin.symm
          _ ≤ max (-r₂) (min r₂ w) := le_max_right _ _
          _ ≤ max (-r₂) (min r₂ w) + |r₁ - r₂| := by linarith
  have h2 : max (-r₂) (min r₂ w) ≤ max (-r₁) (min r₁ w) + |r₁ - r₂| := by
    have hd : r₂ - r₁ ≤ |r₁ - r₂| := by linarith [neg_abs_le (r₁ - r₂)]
    have hnd : -r₂ + r₁ ≤ |r₁ - r₂| := by linarith [le_abs_self (r₁ - r₂)]
    refine max_le ?_ ?_
    · calc -r₂ = -r₁ + (-r₂ + r₁) := by ring
        _ ≤ max (-r₁) (min r₁ w) + |r₁ - r₂| := add_le_add (le_max_left _ _) hnd
    · rcases le_total r₁ w with hle | hge
      · have hmin : min r₁ w = r₁ := min_eq_left hle
        calc min r₂ w ≤ r₂ := min_le_left _ _
          _ = r₁ + (r₂ - r₁) := by ring
          _ ≤ min r₁ w + |r₁ - r₂| := by rw [hmin]; exact add_le_add le_rfl hd
          _ ≤ max (-r₁) (min r₁ w) + |r₁ - r₂| := add_le_add (le_max_right _ _) le_rfl
      · have hmin : min r₁ w = w := min_eq_right hge
        have hnn : 0 ≤ |r₁ - r₂| := abs_nonneg _
        calc min r₂ w ≤ w := min_le_right _ _
          _ = min r₁ w := hmin.symm
          _ ≤ max (-r₁) (min r₁ w) := le_max_right _ _
          _ ≤ max (-r₁) (min r₁ w) + |r₁ - r₂| := by linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma max_min_sub_le_of_le {r z₁ z₂ : ℝ} (hz : z₂ ≤ z₁) :
    0 ≤ max (-r) (min r z₁) - max (-r) (min r z₂) ∧
      max (-r) (min r z₁) - max (-r) (min r z₂) ≤ z₁ - z₂ := by
  refine ⟨sub_nonneg.mpr (max_le_max_left _ (min_le_min_left _ hz)), ?_⟩
  set d : ℝ := z₁ - z₂
  have hd : 0 ≤ d := sub_nonneg.mpr hz
  have hmin : min r z₁ ≤ min r z₂ + d := by
    rcases le_total r z₂ with hrz | hzr
    · rw [min_eq_left hrz]
      linarith [min_le_left r z₁]
    · rw [min_eq_right hzr]
      have h2 : min r z₁ ≤ z₁ := min_le_right _ _
      dsimp [d]; linarith
  have hmax : max (-r) (min r z₁) ≤ max (-r) (min r z₂) + d := by
    refine max_le ?_ ?_
    · linarith [le_max_left (-r) (min r z₂)]
    · linarith [le_max_right (-r) (min r z₂)]
  linarith

private lemma abs_clipShift_sub_le {a b u₁ u₂ w : ℝ} :
    |max (u₁ + a) (min (u₁ + b) w) - max (u₂ + a) (min (u₂ + b) w)| ≤ |u₁ - u₂| := by
  have hid (u : ℝ) :
      max (u + a) (min (u + b) w) = (a + b) / 2 + u +
        max (-((b - a) / 2)) (min ((b - a) / 2) (w - u - (a + b) / 2)) := by
    have hl : u + a = (a + b) / 2 + u + -((b - a) / 2) := by ring
    have hr : u + b = (a + b) / 2 + u + (b - a) / 2 := by ring
    have hw : w = (a + b) / 2 + u + (w - u - (a + b) / 2) := by ring
    nth_rw 1 [hl, hr, hw]
    rw [min_add_add_left, max_add_add_left]
  rw [hid u₁, hid u₂]
  set r : ℝ := (b - a) / 2
  set z₁ : ℝ := w - u₁ - (a + b) / 2
  set z₂ : ℝ := w - u₂ - (a + b) / 2
  have hsub : ((a + b) / 2 + u₁ + max (-r) (min r z₁)) -
      ((a + b) / 2 + u₂ + max (-r) (min r z₂)) =
      (u₁ - u₂) + (max (-r) (min r z₁) - max (-r) (min r z₂)) := by ring
  rw [hsub]
  rcases le_total u₁ u₂ with hle | hge
  · have hz : z₂ ≤ z₁ := by dsimp [z₁, z₂]; linarith
    obtain ⟨h0, h1⟩ := max_min_sub_le_of_le (r := r) hz
    have hz_eq : z₁ - z₂ = u₂ - u₁ := by dsimp [z₁, z₂]; ring
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hz : z₁ ≤ z₂ := by dsimp [z₁, z₂]; linarith
    obtain ⟨h0, h1⟩ := max_min_sub_le_of_le (r := r) hz
    have hz_eq : z₂ - z₁ = u₁ - u₂ := by dsimp [z₁, z₂]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma coord_proj_Icc_inner_nonpos {l r : ℝ} (w : ℝ) {y : ℝ}
    (hlr : l ≤ r) (hyl : l ≤ y) (hyr : y ≤ r) :
    (w - max l (min r w)) * (y - max l (min r w)) ≤ 0 := by
  rcases lt_or_ge w l with hwl | hlw
  · have hmin : min r w = w := min_eq_right (hwl.le.trans hlr)
    have hmax : max l (min r w) = l := by rw [hmin]; exact max_eq_left hwl.le
    rw [hmax]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hwl.le) (sub_nonneg.mpr hyl)
  · rcases le_or_gt w r with hwr | hrw
    · have hmin : min r w = w := min_eq_right hwr
      have hmax : max l (min r w) = w := by rw [hmin]; exact max_eq_right hlw
      rw [hmax, sub_self, zero_mul]
    · have hmin : min r w = r := min_eq_left hrw.le
      have hmax : max l (min r w) = r := by rw [hmin]; exact max_eq_right hlr
      rw [hmax]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrw.le) (sub_nonpos.mpr hyr)

end BoxClipHelpers

/-! ### 2. Section 6, First Numerical Example (Example 6.1) -/

section PlanarRectangleExample

/-- State-dependent closed rectangle `Φ(u₁, u₂) = [-|u₁|, |u₁|] × [-|u₂|, |u₂|]` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def exam1Phi (u : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | |y.ofLp 0| ≤ |u.ofLp 0| ∧ |y.ofLp 1| ≤ |u.ofLp 1|}

/-- Definitional unfolding of `exam1Phi`. -/
theorem exam1Phi_def (u : EuclideanSpace ℝ (Fin 2)) :
    exam1Phi u = {y | |y.ofLp 0| ≤ |u.ofLp 0| ∧ |y.ofLp 1| ≤ |u.ofLp 1|} := rfl

/-- Characterization of membership in `exam1Phi u`. -/
@[simp, grind =]
theorem mem_exam1Phi_iff {u y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ exam1Phi u ↔ |y.ofLp 0| ≤ |u.ofLp 0| ∧ |y.ofLp 1| ≤ |u.ofLp 1| := Iff.rfl

/-- `exam1Phi u` is nonempty (`0 ∈ exam1Phi u`). -/
theorem exam1Phi_nonempty (u : EuclideanSpace ℝ (Fin 2)) : (exam1Phi u).Nonempty :=
  ⟨0, by simp [exam1Phi_def]⟩

/-- `exam1Phi u` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exam1Phi_isClosed (u : EuclideanSpace ℝ (Fin 2)) : IsClosed (exam1Phi u) := by
  have heq : exam1Phi u =
      {y : EuclideanSpace ℝ (Fin 2) | |y.ofLp 0| ≤ |u.ofLp 0|} ∩
      {y : EuclideanSpace ℝ (Fin 2) | |y.ofLp 1| ≤ |u.ofLp 1|} := rfl
  rw [heq]
  exact (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)

/-- `exam1Phi u` is complete in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exam1Phi_isComplete (u : EuclideanSpace ℝ (Fin 2)) : IsComplete (exam1Phi u) :=
  (exam1Phi_isClosed u).isComplete

/-- `exam1Phi u` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exam1Phi_convex (u : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (exam1Phi u) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_exam1Phi_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc |a * x.ofLp 0 + b * y.ofLp 0|
        ≤ |a * x.ofLp 0| + |b * y.ofLp 0| := abs_add_le _ _
      _ = a * |x.ofLp 0| + b * |y.ofLp 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * |u.ofLp 0| + b * |u.ofLp 0| :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = |u.ofLp 0| := by rw [← add_mul, hab, one_mul]
  · calc |a * x.ofLp 1 + b * y.ofLp 1|
        ≤ |a * x.ofLp 1| + |b * y.ofLp 1| := abs_add_le _ _
      _ = a * |x.ofLp 1| + b * |y.ofLp 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * |u.ofLp 1| + b * |u.ofLp 1| :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = |u.ofLp 1| := by rw [← add_mul, hab, one_mul]

/-- Closed-form coordinatewise metric projection onto `exam1Phi u`. -/
@[expose] noncomputable def exam1Proj
    (u w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ max (-|u.ofLp i|) (min |u.ofLp i| (w.ofLp i))

/-- Definitional unfolding of `exam1Proj`. -/
theorem exam1Proj_def (u w : EuclideanSpace ℝ (Fin 2)) :
    exam1Proj u w = WithLp.toLp 2 fun i : Fin 2 ↦ max (-|u.ofLp i|) (min |u.ofLp i| (w.ofLp i)) :=
  rfl

/-- Coordinate evaluation of `exam1Proj`. -/
@[simp, grind =]
theorem exam1Proj_apply (u w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (exam1Proj u w).ofLp i = max (-|u.ofLp i|) (min |u.ofLp i| (w.ofLp i)) := rfl

/-- The Hilbert metric projection onto `exam1Phi u` coincides with `exam1Proj u`. -/
theorem hilbertProjection_exam1Phi (u w : EuclideanSpace ℝ (Fin 2)) :
    GameTheory.hilbertProjection (exam1Phi u) (exam1Phi_nonempty u)
      (exam1Phi_isComplete u) (exam1Phi_convex u) w = exam1Proj u w := by
  symm
  rw [hilbertProjection_eq_iff (exam1Phi_nonempty u) (exam1Phi_isComplete u) (exam1Phi_convex u)]
  refine ⟨⟨?_, ?_⟩, fun y hy ↦ ?_⟩
  · rw [exam1Proj_apply, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg (u.ofLp 0)]) (min_le_left _ _)⟩
  · rw [exam1Proj_apply, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg (u.ofLp 1)]) (min_le_left _ _)⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PiLp.sub_apply, exam1Proj_apply]
    have hy0 := abs_le.mp hy.1
    have hy1 := abs_le.mp hy.2
    have h0 := coord_proj_Icc_inner_nonpos (w.ofLp 0)
      (by linarith [abs_nonneg (u.ofLp 0)] : -|u.ofLp 0| ≤ |u.ofLp 0|) hy0.1 hy0.2
    have h1 := coord_proj_Icc_inner_nonpos (w.ofLp 1)
      (by linarith [abs_nonneg (u.ofLp 1)] : -|u.ofLp 1| ≤ |u.ofLp 1|) hy1.1 hy1.2
    linarith

/-- `exam1Phi` satisfies Eq. (2.4) with `μ = 1`. -/
theorem isMovingProjLip_exam1Phi :
    IsMovingProjLip exam1Phi exam1Phi_nonempty exam1Phi_isComplete exam1Phi_convex 1 := by
  intro u v w
  rw [hilbertProjection_exam1Phi, hilbertProjection_exam1Phi, one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, exam1Proj_apply]
  have h0 : |max (-|u.ofLp 0|) (min |u.ofLp 0| (w.ofLp 0)) -
      max (-|v.ofLp 0|) (min |v.ofLp 0| (w.ofLp 0))| ≤ |u.ofLp 0 - v.ofLp 0| :=
    abs_clipSymm_sub_le.trans (abs_abs_sub_abs_le _ _)
  have h1 : |max (-|u.ofLp 1|) (min |u.ofLp 1| (w.ofLp 1)) -
      max (-|v.ofLp 1|) (min |v.ofLp 1| (w.ofLp 1))| ≤ |u.ofLp 1 - v.ofLp 1| :=
    abs_clipSymm_sub_le.trans (abs_abs_sub_abs_le _ _)
  have hs0 : (max (-|u.ofLp 0|) (min |u.ofLp 0| (w.ofLp 0)) -
      max (-|v.ofLp 0|) (min |v.ofLp 0| (w.ofLp 0))) ^ 2 ≤ (u.ofLp 0 - v.ofLp 0) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hs1 : (max (-|u.ofLp 1|) (min |u.ofLp 1| (w.ofLp 1)) -
      max (-|v.ofLp 1|) (min |v.ofLp 1| (w.ofLp 1))) ^ 2 ≤ (u.ofLp 1 - v.ofLp 1) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-- The `2 × 2` system matrix `A = [[3.2, 2], [-0.6, 1]]` of Example 6.1. -/
@[expose] def exam1Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (3.2 : ℝ) else 2) else (if j = 0 then -0.6 else 1)

/-- Definitional unfolding of `exam1Matrix`. -/
theorem exam1Matrix_def :
    exam1Matrix = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (3.2 : ℝ) else 2) else (if j = 0 then -0.6 else 1) := rfl

/-- The linear operator `f(u) = A u` on `EuclideanSpace ℝ (Fin 2)` in Example 6.1. -/
@[expose] noncomputable def exam1F (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (exam1Matrix.mulVec u.ofLp)

/-- Definitional unfolding of `exam1F`. -/
theorem exam1F_def (u : EuclideanSpace ℝ (Fin 2)) :
    exam1F u = WithLp.toLp 2 (exam1Matrix.mulVec u.ofLp) := rfl

/-- First coordinate of `exam1F u`. -/
@[simp, grind =]
theorem exam1F_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    (exam1F u).ofLp 0 = 3.2 * u.ofLp 0 + 2 * u.ofLp 1 := by
  simp [exam1F_def, exam1Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of `exam1F u`. -/
@[simp, grind =]
theorem exam1F_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    (exam1F u).ofLp 1 = -0.6 * u.ofLp 0 + u.ofLp 1 := by
  simp [exam1F_def, exam1Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `exam1F` vanishes at the origin. -/
@[simp]
theorem exam1F_zero : exam1F 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The characteristic polynomial of `exam1Matrix` factors as `(X - 2.2)(X - 2)`. -/
theorem exam1Matrix_charpoly :
    exam1Matrix.charpoly = (X - C (2.2 : ℝ)) * (X - C (2 : ℝ)) := by
  ext n
  rcases n with _ | _ | _ | n <;>
    simp [Matrix.charpoly, Matrix.det_fin_two, exam1Matrix_def, sub_mul, mul_sub,
      Polynomial.coeff_X, Polynomial.coeff_C] <;>
    norm_num

/-- Explicit nonzero eigenvector `![2, -1]` of `exam1Matrix` for eigenvalue `2.2`. -/
theorem exam1Matrix_eigenvector_2_2 :
    exam1Matrix.mulVec ![2, -1] = (2.2 : ℝ) • ![2, -1] ∧ (![2, -1] : Fin 2 → ℝ) ≠ 0 := by
  refine ⟨?_, fun h ↦ by have := congrFun h 0; norm_num at this⟩
  ext i
  fin_cases i <;> simp [exam1Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Explicit nonzero eigenvector `![5, -3]` of `exam1Matrix` for eigenvalue `2`. -/
theorem exam1Matrix_eigenvector_2 :
    exam1Matrix.mulVec ![5, -3] = (2 : ℝ) • ![5, -3] ∧ (![5, -3] : Fin 2 → ℝ) ≠ 0 := by
  refine ⟨?_, fun h ↦ by have := congrFun h 0; norm_num at this⟩
  ext i
  fin_cases i <;> simp [exam1Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- `0` solves `IQVIP(exam1Phi, exam1F)`. -/
theorem isIQVIPSol_exam1_zero : IsIQVIPSol exam1Phi exam1F 0 := by
  rw [isIQVIPSol_iff]
  refine ⟨?_, fun y _ ↦ by simp⟩
  rw [exam1F_zero]
  exact ⟨by simp, by simp⟩

/-- `0` is the unique solution of `IQVIP(exam1Phi, exam1F)`. -/
theorem existsUnique_isIQVIPSol_exam1 : ∃! uStar, IsIQVIPSol exam1Phi exam1F uStar := by
  refine ⟨0, isIQVIPSol_exam1_zero, fun u hu ↦ ?_⟩
  have hmem := hu.apply_mem
  rw [mem_exam1Phi_iff, exam1F_apply_zero, exam1F_apply_one] at hmem
  set x := u.ofLp 0
  set y := u.ofLp 1
  have h0 := abs_le.mp hmem.1
  have h1 := abs_le.mp hmem.2
  have hx0 : x = 0 := by
    rcases lt_trichotomy x 0 with hx_neg | hx_zero | hx_pos
    · exfalso
      rw [abs_of_neg hx_neg] at h0
      rcases le_total y 0 with hy_le | hy_gt
      · rw [abs_of_nonpos hy_le] at h1
        linarith
      · rw [abs_of_nonneg hy_gt] at h1
        linarith
    · exact hx_zero
    · exfalso
      rw [abs_of_pos hx_pos] at h0
      rcases le_total y 0 with hy_le | hy_gt
      · rw [abs_of_nonpos hy_le] at h1
        linarith
      · rw [abs_of_nonneg hy_gt] at h1
        linarith
  have hy0 : y = 0 := by
    rw [hx0, abs_zero] at h0
    linarith
  ext i
  fin_cases i
  · exact hx0
  · exact hy0

/-- Counterexample vector `u₁ = (-1, 2)` showing that non-symmetric `exam1F` does not have global
strong monotonicity modulus `2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exam1CounterexampleVec1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1, 2]

/-- At `u₁ = (-1, 2)`, `⟪exam1F u₁ - exam1F 0, u₁ - 0⟫_ℝ = 4.4 < 10 = 2 * ‖u₁ - 0‖ ^ 2`. -/
theorem exam1CounterexampleVec1_inner_lt :
    ⟪exam1F exam1CounterexampleVec1 - exam1F 0, exam1CounterexampleVec1 - 0⟫_ℝ <
      2 * ‖exam1CounterexampleVec1 - 0‖ ^ 2 := by
  rw [exam1F_zero, sub_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [star_trivial, exam1F_apply_zero, exam1F_apply_one, exam1CounterexampleVec1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Counterexample vector `u₂ = (1, 1)` showing that `exam1F` does not have global Lipschitz
constant `2.2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exam1CounterexampleVec2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- At `u₂ = (1, 1)`, `2.2 * ‖u₂ - 0‖ < ‖exam1F u₂ - exam1F 0‖`. -/
theorem exam1CounterexampleVec2_norm_gt :
    2.2 * ‖exam1CounterexampleVec2 - 0‖ < ‖exam1F exam1CounterexampleVec2 - exam1F 0‖ := by
  rw [exam1F_zero, sub_zero, sub_zero]
  set lhs : ℝ := 2.2 * ‖exam1CounterexampleVec2‖
  set rhs : ℝ := ‖exam1F exam1CounterexampleVec2‖
  have hlhs : 0 ≤ lhs := by dsimp [lhs]; positivity
  have hrhs : 0 ≤ rhs := norm_nonneg _
  have hsq : lhs ^ 2 < rhs ^ 2 := by
    dsimp [lhs, rhs]
    simp only [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, exam1F_apply_zero,
      exam1F_apply_one, exam1CounterexampleVec2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  nlinarith

/-- Joint intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: `exam1Phi` (`μ = 1`) paired with
`u ↦ (3 : ℝ) • u` (`L = 3, β = 3`) and `α = 3` satisfies both `IsAssumptionA` and Eq. (3.3). -/
theorem isAssumptionA_exam1Phi_three_smul :
    IsAssumptionA exam1Phi exam1Phi_nonempty exam1Phi_isComplete exam1Phi_convex
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (3 : ℝ) • u) 3 3 3 1 ∧
      Real.sqrt (3 ^ 2 + 3 ^ 2 - 2 * 3 * 3) + 1 < 3 := by
  have hrad : (3 : ℝ) ^ 2 + 3 ^ 2 - 2 * 3 * 3 = 0 := by norm_num
  have hbeta : Real.sqrt ((3 : ℝ) ^ 2 + 3 ^ 2 - 2 * 3 * 3) + 1 < 3 := by
    rw [hrad, Real.sqrt_zero]
    norm_num
  refine ⟨⟨fun u v ↦ ?_, fun u v ↦ ?_, zero_lt_one, isMovingProjLip_exam1Phi, hbeta⟩, hbeta⟩
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]

end PlanarRectangleExample

/-! ### 3. Section 6, Traffic Assignment / Road Pricing Problem (Example 6.2) -/

section RoadPricingExample

/-- Moving flow-bound box `Φ(u) = {y | ∀ j, u_j + a_j ≤ y_j ≤ u_j + b_j}` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def roadPricingPhi {n : ℕ} (a b : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ j, u.ofLp j + a.ofLp j ≤ y.ofLp j ∧ y.ofLp j ≤ u.ofLp j + b.ofLp j}

/-- Definitional unfolding of `roadPricingPhi`. -/
theorem roadPricingPhi_def {n : ℕ} (a b u : EuclideanSpace ℝ (Fin n)) :
    roadPricingPhi a b u =
      {y | ∀ j, u.ofLp j + a.ofLp j ≤ y.ofLp j ∧ y.ofLp j ≤ u.ofLp j + b.ofLp j} := rfl

/-- Characterization of membership in `roadPricingPhi a b u`. -/
@[simp, grind =]
theorem mem_roadPricingPhi_iff {n : ℕ} {a b u y : EuclideanSpace ℝ (Fin n)} :
    y ∈ roadPricingPhi a b u ↔
      ∀ j, u.ofLp j + a.ofLp j ≤ y.ofLp j ∧ y.ofLp j ≤ u.ofLp j + b.ofLp j := Iff.rfl

/-- `roadPricingPhi a b u` is nonempty whenever `a_j ≤ b_j` for every link `j`. -/
theorem roadPricingPhi_nonempty {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    (hab : ∀ j, a.ofLp j ≤ b.ofLp j) (u : EuclideanSpace ℝ (Fin n)) :
    (roadPricingPhi a b u).Nonempty :=
  ⟨u + a, fun j ↦ ⟨by simp, by simp [hab j]⟩⟩

/-- `roadPricingPhi a b u` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem roadPricingPhi_isClosed {n : ℕ} (a b u : EuclideanSpace ℝ (Fin n)) :
    IsClosed (roadPricingPhi a b u) := by
  have heq : roadPricingPhi a b u =
      ⋂ j : Fin n, ({y : EuclideanSpace ℝ (Fin n) | u.ofLp j + a.ofLp j ≤ y.ofLp j} ∩
        {y : EuclideanSpace ℝ (Fin n) | y.ofLp j ≤ u.ofLp j + b.ofLp j}) := by
    ext y
    simp
  rw [heq]
  exact isClosed_iInter fun j ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)

/-- `roadPricingPhi a b u` is complete in `EuclideanSpace ℝ (Fin n)`. -/
theorem roadPricingPhi_isComplete {n : ℕ} (a b u : EuclideanSpace ℝ (Fin n)) :
    IsComplete (roadPricingPhi a b u) :=
  (roadPricingPhi_isClosed a b u).isComplete

/-- `roadPricingPhi a b u` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem roadPricingPhi_convex {n : ℕ} (a b u : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (roadPricingPhi a b u) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum j
  simp only [mem_roadPricingPhi_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hl : c₁ * (u.ofLp j + a.ofLp j) + c₂ * (u.ofLp j + a.ofLp j) = u.ofLp j + a.ofLp j := by
    rw [← add_mul, hsum, one_mul]
  have hr : c₁ * (u.ofLp j + b.ofLp j) + c₂ * (u.ofLp j + b.ofLp j) = u.ofLp j + b.ofLp j := by
    rw [← add_mul, hsum, one_mul]
  exact ⟨by nlinarith [(hx j).1, (hy j).1], by nlinarith [(hx j).2, (hy j).2]⟩

/-- Closed-form coordinatewise metric projection onto `roadPricingPhi a b u`. -/
@[expose] noncomputable def roadPricingProj {n : ℕ} (a b u w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ max (u.ofLp j + a.ofLp j) (min (u.ofLp j + b.ofLp j) (w.ofLp j))

/-- Definitional unfolding of `roadPricingProj`. -/
theorem roadPricingProj_def {n : ℕ} (a b u w : EuclideanSpace ℝ (Fin n)) :
    roadPricingProj a b u w =
      WithLp.toLp 2 fun j : Fin n ↦
        max (u.ofLp j + a.ofLp j) (min (u.ofLp j + b.ofLp j) (w.ofLp j)) := rfl

/-- Coordinate evaluation of `roadPricingProj`. -/
@[simp, grind =]
theorem roadPricingProj_apply {n : ℕ} (a b u w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (roadPricingProj a b u w).ofLp j =
      max (u.ofLp j + a.ofLp j) (min (u.ofLp j + b.ofLp j) (w.ofLp j)) := rfl

/-- The Hilbert metric projection onto `roadPricingPhi a b u` coincides with
`roadPricingProj a b u`. -/
theorem hilbertProjection_roadPricingPhi {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    (hab : ∀ j, a.ofLp j ≤ b.ofLp j) (u w : EuclideanSpace ℝ (Fin n)) :
    GameTheory.hilbertProjection (roadPricingPhi a b u) (roadPricingPhi_nonempty hab u)
      (roadPricingPhi_isComplete a b u) (roadPricingPhi_convex a b u) w =
      roadPricingProj a b u w := by
  symm
  rw [hilbertProjection_eq_iff (roadPricingPhi_nonempty hab u)
    (roadPricingPhi_isComplete a b u) (roadPricingPhi_convex a b u)]
  refine ⟨fun j ↦ ?_, fun y hy ↦ ?_⟩
  · rw [roadPricingProj_apply]
    exact ⟨le_max_left _ _, max_le (by linarith [hab j]) (min_le_left _ _)⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [star_trivial, PiLp.sub_apply, roadPricingProj_apply]
    have hj := coord_proj_Icc_inner_nonpos (w.ofLp j) (by linarith [hab j]) (hy j).1 (hy j).2
    linarith

/-- `roadPricingPhi a b` satisfies Eq. (2.4) with `μ = 1`. -/
theorem isMovingProjLip_roadPricingPhi {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    (hab : ∀ j, a.ofLp j ≤ b.ofLp j) :
    IsMovingProjLip (roadPricingPhi a b) (roadPricingPhi_nonempty hab)
      (roadPricingPhi_isComplete a b) (roadPricingPhi_convex a b) 1 := by
  intro u v w
  rw [hilbertProjection_roadPricingPhi hab, hilbertProjection_roadPricingPhi hab, one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, roadPricingProj_apply]
  have hcoord := abs_clipShift_sub_le (a := a.ofLp j) (b := b.ofLp j)
    (u₁ := u.ofLp j) (u₂ := v.ofLp j) (w := w.ofLp j)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoord 2

/-- Three-bridge lower-bound shift `A = (40, 0, 100)` from Example 6.2. -/
@[expose] noncomputable def roadPricingLower3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![40, 0, 100]

/-- Three-bridge upper-bound shift `B = (90, 50, 200)` from Example 6.2. -/
@[expose] noncomputable def roadPricingUpper3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![90, 50, 200]

/-- Componentwise feasibility `A ≤ B` for the three-bridge road-pricing bounds. -/
theorem roadPricingLower3_le_upper3 :
    ∀ j : Fin 3, roadPricingLower3.ofLp j ≤ roadPricingUpper3.ofLp j := by
  intro j
  fin_cases j <;> simp [roadPricingLower3, roadPricingUpper3] <;> norm_num

/-- The three-bridge moving flow-bound set satisfies Eq. (2.4) with `μ = 1`. -/
theorem isMovingProjLip_roadPricingPhi3 :
    IsMovingProjLip (roadPricingPhi roadPricingLower3 roadPricingUpper3)
      (roadPricingPhi_nonempty roadPricingLower3_le_upper3)
      (roadPricingPhi_isComplete _ _) (roadPricingPhi_convex _ _) 1 :=
  isMovingProjLip_roadPricingPhi roadPricingLower3_le_upper3

/-- **Road-pricing IQVIP reformulation** (Eq. (6.1)): `(-f u*) ∈ -Φ(u*)` and
`⟪z + (-f u*), u*⟫ ≤ 0` for all `z ∈ Φ(u*)` if and only if `u*` solves `IQVIP(-Φ, -f)`. -/
theorem roadPricing_iqvip_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → Set H) (f : H → H) (uStar : H) :
    ((-f uStar) ∈ -Φ uStar ∧ ∀ z ∈ Φ uStar, ⟪z + (-f uStar), uStar⟫_ℝ ≤ 0) ↔
      IsIQVIPSol (fun u ↦ -Φ u) (-f) uStar := by
  rw [isIQVIPSol_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h z hz ↦ ?_⟩
  · have hneg : -w ∈ Φ uStar := Set.mem_neg.mp hw
    have h1 := h (-w) hneg
    have heq : ⟪uStar, w - (-f) uStar⟫_ℝ = -⟪-w + (-f uStar), uStar⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left]
      congr 1
      simp [sub_eq_add_neg, add_comm]
    rw [heq]
    linarith
  · have hneg : -z ∈ -Φ uStar := by simpa using hz
    have h1 := h (-z) hneg
    have heq : ⟪uStar, -z - (-f) uStar⟫_ℝ = -⟪z + (-f uStar), uStar⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left]
      congr 1
      simp [sub_eq_add_neg, add_comm]
    rw [heq] at h1
    linarith

/-- Reflection symmetry of Hilbert metric projections: `P_{-C}(-z) = -P_C(z)`. -/
theorem hilbertProjection_neg_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
    (hne_neg : (-C).Nonempty) (hcomp_neg : IsComplete (-C)) (hconv_neg : Convex ℝ (-C))
    (z : H) :
    GameTheory.hilbertProjection (-C) hne_neg hcomp_neg hconv_neg (-z) =
      -GameTheory.hilbertProjection C hne hcomp hconv z := by
  symm
  rw [hilbertProjection_eq_iff hne_neg hcomp_neg hconv_neg]
  set p := GameTheory.hilbertProjection C hne hcomp hconv z
  refine ⟨by simpa [p] using GameTheory.hilbertProjection_mem C hne hcomp hconv z, fun y hy ↦ ?_⟩
  have hy_neg : -y ∈ C := Set.mem_neg.mp hy
  have hinner := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hy_neg
  have heq : ⟪-z - -p, y - -p⟫_ℝ = ⟪z - p, -y - p⟫_ℝ := by
    have h1 : -z - -p = -(z - p) := by abel
    have h2 : y - -p = -(-y - p) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  rw [heq]
  exact hinner

/-- Simplified road-pricing projection step (lines 828–829 of `main.tex`): with `g = -f`,
`u + (λ * ψ) • (P_{-Φ(u)}(-f(u) - α u) - (-f(u))) = u + (λ * ψ) • (f(u) - P_{Φ(u)}(f(u) + α u))`.
-/
theorem roadPricing_update_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) (hne_neg : ∀ u, (-Φ u).Nonempty)
    (hcomp_neg : ∀ u, IsComplete (-Φ u)) (hconv_neg : ∀ u, Convex ℝ (-Φ u))
    (f : H → H) (α lam psi : ℝ) (u : H) :
    u + (lam * psi) •
        (GameTheory.hilbertProjection (-Φ u) (hne_neg u) (hcomp_neg u) (hconv_neg u)
          (-f u - α • u) - (-f u)) =
      u + (lam * psi) •
        (f u - GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) (f u + α • u)) := by
  have harg : -f u - α • u = -(f u + α • u) := by abel
  rw [harg, hilbertProjection_neg_neg (hne u) (hcomp u) (hconv u)
    (hne_neg u) (hcomp_neg u) (hconv_neg u)]
  congr 2
  abel

/-- Bureau of Public Roads (BPR) link travel time function `t₀ * (1 + 0.15 * (flow / c) ^ 4)`. -/
@[expose] noncomputable def bprTravelTime (t₀ c flow : ℝ) : ℝ :=
  t₀ * (1 + 0.15 * (flow / c) ^ 4)

/-- Definitional unfolding of `bprTravelTime`. -/
theorem bprTravelTime_def (t₀ c flow : ℝ) :
    bprTravelTime t₀ c flow = t₀ * (1 + 0.15 * (flow / c) ^ 4) := rfl

/-- Nonnegativity of `bprTravelTime` when free-flow travel time `t₀ ≥ 0`. -/
theorem bprTravelTime_nonneg {t₀ c flow : ℝ} (ht₀ : 0 ≤ t₀) :
    0 ≤ bprTravelTime t₀ c flow := by
  rw [bprTravelTime_def]
  have hpow : 0 ≤ (flow / c) ^ 4 := by
    have hsq : (flow / c) ^ 4 = ((flow / c) ^ 2) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  nlinarith

/-- Strict monotonicity of `bprTravelTime t₀ c` on `[0, ∞)` for `0 < t₀` and `0 < c`. -/
theorem strictMonoOn_bprTravelTime {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c) :
    StrictMonoOn (bprTravelTime t₀ c) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [bprTravelTime_def, bprTravelTime_def]
  have hdiv : x / c < y / c := div_lt_div_of_pos_right hxy hc
  have hx_nn : 0 ≤ x / c := div_nonneg hx hc.le
  have hpow : (x / c) ^ 4 < (y / c) ^ 4 := pow_lt_pow_left₀ hdiv hx_nn (by decide)
  nlinarith

end RoadPricingExample

/-! ### 4. Compiling Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- **Erratum 1 (Section 2.1 Lemma, Item 1)**: on `H = ℝ` with `C = [0, 1]`, the unguarded formula
`v = P_C(u) ↔ ∀ w ∈ C, ⟪v - u, w - u⟫ ≤ 0` fails in both directions:
1. At `u = 2`, `v = 3` satisfies `∀ w ∈ C, ⟪v - u, w - u⟫ ≤ 0` even though `v ∉ C` and
   `v ≠ P_C(u)`.
2. At `u = 2`, the true projection `p = P_C(2) = 1 ∈ C` violates `∀ w ∈ C, ⟪p - u, w - u⟫ ≤ 0`
   (at `w = 0 ∈ C`, `⟪p - 2, 0 - 2⟫ = 2 > 0`). -/
theorem erratum_sec2_1_proj_iff_counterexample :
    ∃ (C : Set ℝ) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C),
      (∀ w ∈ C, ⟪(3 : ℝ) - 2, w - 2⟫_ℝ ≤ 0) ∧
      (3 : ℝ) ∉ C ∧
      (3 : ℝ) ≠ GameTheory.hilbertProjection C hne hcomp hconv 2 ∧
      ¬ ∀ w ∈ C, ⟪GameTheory.hilbertProjection C hne hcomp hconv 2 - 2, w - 2⟫_ℝ ≤ 0 := by
  let C : Set ℝ := Set.Icc (0 : ℝ) 1
  have hne : C.Nonempty := ⟨0, by simp [C]⟩
  have hcomp : IsComplete C := isClosed_Icc.isComplete
  have hconv : Convex ℝ C := convex_Icc 0 1
  have hp : GameTheory.hilbertProjection C hne hcomp hconv 2 = 1 := by
    symm
    rw [hilbertProjection_eq_iff hne hcomp hconv]
    refine ⟨by simp [C], fun w hw ↦ ?_⟩
    simp only [C, Set.mem_Icc] at hw
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith
  refine ⟨C, hne, hcomp, hconv, ?_, by simp [C], ?_, ?_⟩
  · intro w hw
    simp only [C, Set.mem_Icc] at hw
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith
  · rw [hp]
    norm_num
  · intro hforall
    have h0 := hforall 0 (by simp [C])
    rw [hp] at h0
    simp only [RCLike.inner_apply, conj_trivial] at h0
    norm_num at h0

/-- **Erratum 2 (Lemma 2.2, Parts 2 and 4)**: on `H = ℝ` with `f = id`, `Φ(u) = {0}`, `L = 1`,
`β = 1`, `μ = 0.5`, and `α = 2`, Assumption `(A)` (`√(L^2 + α^2 - 2αβ) + μ < α`) holds and
`u* = 0` solves `IQVIP(Φ, f)`, yet `√(L^2 + α^2 - 2αβ) + μ > β`, so the lower-bound factor
`β - √(L^2 + α^2 - 2αβ) - μ` in Lemma 2.2 Part 2 is strictly negative. -/
theorem erratum_lem2_2_beta_counterexample :
    let Φ : ℝ → Set ℝ := fun _ ↦ ({0} : Set ℝ)
    have hne : ∀ u, (Φ u).Nonempty := fun _ ↦ ⟨0, rfl⟩
    have hcomp : ∀ u, IsComplete (Φ u) := fun _ ↦ isClosed_singleton.isComplete
    have hconv : ∀ u, Convex ℝ (Φ u) := fun _ ↦ convex_singleton 0
    IsAssumptionA Φ hne hcomp hconv (id : ℝ → ℝ) 1 1 2 0.5 ∧
      IsIQVIPSol Φ (id : ℝ → ℝ) 0 ∧
      ((1 : ℝ) - Real.sqrt ((1 : ℝ) ^ 2 + 2 ^ 2 - 2 * 2 * 1) - 0.5) * ‖(1 : ℝ) - 0‖ ^ 2 < 0 := by
  dsimp only
  have hrad : (1 : ℝ) ^ 2 + 2 ^ 2 - 2 * 2 * 1 = 1 := by norm_num
  refine ⟨⟨fun u v ↦ by simp, fun u v ↦ by simp,
    by norm_num, fun u v w ↦ ?_, ?_⟩, ?_, ?_⟩
  · have hp0 : ∀ x : ℝ, GameTheory.hilbertProjection ({0} : Set ℝ) ⟨0, rfl⟩
        isClosed_singleton.isComplete (convex_singleton 0) x = 0 := fun x ↦
      Set.mem_singleton_iff.mp (GameTheory.hilbertProjection_mem _ _ _ _ x)
    simp only [hp0, sub_self, norm_zero]
    positivity
  · rw [hrad, Real.sqrt_one]
    norm_num
  · rw [isIQVIPSol_iff]
    exact ⟨rfl, fun y hy ↦ by simp at hy; simp [hy]⟩
  · rw [hrad, Real.sqrt_one]
    norm_num

/-- **Erratum 2 (Lemma 2.2, Part 4, line 365 of `main.tex`)**: even for the form with
`|β - μ - √(L^2 + α^2 - 2αβ)|`, Assumption `(A)` alone does not imply
`|β - μ - √(L^2 + α^2 - 2αβ)| * ‖u - u*‖ ≤ ‖T(u)‖`: on `H = ℝ` with `f(u) = 2u`
(`L = 2`, `β = 2`), `Φ(u) = {1.5 u}` (`μ = 1.5`), and `α = 4`, Assumption `(A)` holds
(`√(2^2 + 4^2 - 16) + 1.5 = 3.5 < 4`), `u* = 0` solves `IQVIP(Φ, f)`, yet at `u = 1` we have
`‖T(1)‖ = 0.5 < 1.5 = |2 - 1.5 - 2| * ‖1 - 0‖`. -/
theorem erratum_lem2_2_part4_counterexample :
    let Φ : ℝ → Set ℝ := fun u ↦ ({(1.5 : ℝ) * u} : Set ℝ)
    have hne : ∀ u, (Φ u).Nonempty := fun u ↦ ⟨1.5 * u, Set.mem_singleton _⟩
    have hcomp : ∀ u, IsComplete (Φ u) := fun _ ↦ isClosed_singleton.isComplete
    have hconv : ∀ u, Convex ℝ (Φ u) := fun _ ↦ convex_singleton _
    let f : ℝ → ℝ := fun u ↦ 2 * u
    IsAssumptionA Φ hne hcomp hconv f 2 2 4 1.5 ∧
      IsIQVIPSol Φ f 0 ∧
      ‖iqviResidual Φ hne hcomp hconv f 4 1‖ <
        |(2 : ℝ) - 1.5 - Real.sqrt ((2 : ℝ) ^ 2 + 4 ^ 2 - 2 * 4 * 2)| * ‖(1 : ℝ) - 0‖ := by
  intro Φ hne hcomp hconv f
  have hrad : (2 : ℝ) ^ 2 + 4 ^ 2 - 2 * 4 * 2 = 4 := by norm_num
  have hp : ∀ u x : ℝ, GameTheory.hilbertProjection (Φ u) (hne u) (hcomp u) (hconv u) x =
      1.5 * u := fun u x ↦
    Set.mem_singleton_iff.mp (GameTheory.hilbertProjection_mem (Φ u) (hne u) (hcomp u) (hconv u) x)
  refine ⟨⟨fun u v ↦ ?_, fun u v ↦ ?_, by norm_num, fun u v w ↦ ?_, ?_⟩, ?_, ?_⟩
  · dsimp [f]
    rw [show 2 * u - 2 * v = 2 * (u - v) by ring, abs_mul, abs_of_pos two_pos]
  · simp only [f, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (u - v)]
  · simp only [hp, Real.norm_eq_abs, show (1.5 : ℝ) * u - 1.5 * v = 1.5 * (u - v) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.5)]
    exact le_rfl
  · rw [hrad, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    norm_num
  · rw [isIQVIPSol_iff]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · simp [Φ, f]
    · simp only [Φ, Set.mem_singleton_iff, mul_zero] at hy
      simp [f, hy]
  · rw [iqviResidual_def, hp, hrad, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    simp [f]
    norm_num

/-- **Erratum 3** (Theorem 3.1, lines 441–453): without positive definiteness of the
Lyapunov function `V`, on `H = ℝ` with `T = id`, `u* = 0`, `V ≡ 0`, `K = 1`, and `p = 1/2`, the
differential inequality `deriv V u ≤ -K * (V u) ^ p` holds for all `u ≠ 0`, yet `u* = 0` is not
finite-time stable (`u(t) = exp t` is a global forward solution from `u₀ = 1` with `u(t) ≥ 1`). -/
theorem erratum_thm3_1_posdef_counterexample :
    let V : ℝ → ℝ := fun _ ↦ 0
    IsEquilibrium (id : ℝ → ℝ) 0 ∧
      Differentiable ℝ V ∧
      (∀ u ∈ (Set.univ \ ({0} : Set ℝ)), deriv V u ≤ -(1 : ℝ) * (V u) ^ ((1 : ℝ) / 2)) ∧
      ¬ IsFiniteTimeStable (id : ℝ → ℝ) 0 := by
  dsimp only
  refine ⟨rfl, differentiable_const 0, fun u _ ↦ ?_, fun hfts ↦ ?_⟩
  · simp [deriv_const]
  · obtain ⟨-, hlyap, -⟩ := hfts
    obtain ⟨δ, hδ, hstab⟩ := hlyap 1 zero_lt_one
    set x₀ : ℝ := min (δ / 2) (1 / 2)
    have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ) (by norm_num)
    have hx₀_lt : dist x₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
      linarith [min_le_left (δ / 2) (1 / 2)]
    let sol : ℝ → ℝ := fun t ↦ x₀ * Real.exp t
    have hsol : ODE.IsGlobalForwardODESol (id : ℝ → ℝ) Set.univ x₀ sol := by
      refine ⟨by simp [sol], fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
      simpa [sol] using ((Real.hasDerivAt_exp t).const_mul x₀).hasDerivWithinAt
    have hbound := hstab x₀ trivial hx₀_lt sol hsol (Real.log (2 / x₀)) ?_
    · have hexp : sol (Real.log (2 / x₀)) = 2 := by
        dsimp [sol]
        rw [Real.exp_log (div_pos two_pos hx₀_pos)]
        field_simp [hx₀_pos.ne']
      rw [Real.dist_eq, sub_zero, hexp, abs_of_pos two_pos] at hbound
      linarith
    · apply Real.log_nonneg
      rw [le_div_iff₀ hx₀_pos]
      linarith [min_le_right (δ / 2) (1 / 2)]

/-- **Erratum 4** (Theorems 5.2 and 5.3, lines 722–757): for the positive parameters `ν = 3`,
`s₁ = 1`, `s₂ = 1`, and `λ = 1`, the ceiling step horizon is `n* = ⌈ν π / (2 λ √(s₁ s₂))⌉ = 5`,
at which `π / 2 - (√(s₁ s₂) / ν) λ n* = π / 2 - 5 / 3 < 0`. -/
theorem erratum_thm5_2_ceil_sign_counterexample :
    let nu : ℝ := 3
    let s₁ : ℝ := 1
    let s₂ : ℝ := 1
    let lam : ℝ := 1
    let nStar : ℤ := ⌈nu * Real.pi / (2 * lam * Real.sqrt (s₁ * s₂))⌉
    nStar = 5 ∧
      Real.pi / 2 - (Real.sqrt (s₁ * s₂) / nu) * lam * (nStar : ℝ) < 0 := by
  dsimp only
  have hsq : Real.sqrt ((1 : ℝ) * 1) = 1 := by norm_num
  have hpi_gt := Real.pi_gt_d2
  have hpi_lt := Real.pi_lt_d2
  have hceil : ⌈(3 : ℝ) * Real.pi / (2 * 1 * Real.sqrt (1 * 1))⌉ = 5 := by
    rw [hsq, Int.ceil_eq_iff]
    norm_num
    constructor <;> linarith
  refine ⟨hceil, ?_⟩
  rw [hceil, hsq]
  push_cast
  linarith

end ErrataCounterexamples

end Papers.arxiv_2503_04590
