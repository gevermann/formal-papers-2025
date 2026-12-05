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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Poincaré Ball Model, Hyperbolic Translations, and Geodesics

Formalization of Section 2.1 of Eunku Park and Antoine Vigneron,
*Coresets for Farthest Point Problems in Hyperbolic Space* (`arXiv:2510.27491`), including
Equations (1)–(3) and
Proposition 1.

## Main definitions

* `Papers.arxiv_2510_27491.PoincareBall`: The `D`-dimensional Poincaré ball model
  `𝔹^D = {x ∈ ℝ^D | ‖x‖ < 1}` equipped with its hyperbolic metric `d_H`.
* `Papers.arxiv_2510_27491.PoincareBall.toHyperboloid`: Stereographic isometry into the
  upper sheet of the hyperboloid in Minkowski space `ℝ × ℝ^D`.
* `Papers.arxiv_2510_27491.PoincareBall.mobiusTranslate` and
  `Papers.arxiv_2510_27491.PoincareBall.mobiusToOrigin`: Hyperbolic translations `τ_h` and
  `μ_h = τ_h⁻¹` satisfying `μ_h(h) = O`.
* `Papers.arxiv_2510_27491.PoincareBall.mobiusToOriginAlgo`: Cost-instrumented (`TimeM ℕ`)
  evaluation of `μ_h(p)` in `O(D)` arithmetic operations.
* `Papers.arxiv_2510_27491.PoincareBall.geodesic`: Explicit constant-speed geodesic segment
  joining any two points of `𝔹^D`.

## Main results

* `Papers.arxiv_2510_27491.PoincareBall.dist_eq_arcosh`,
  `Papers.arxiv_2510_27491.PoincareBall.dist_eq_two_log`,
  `Papers.arxiv_2510_27491.PoincareBall.dist_origin_eq_two_artanh`:
  Closed-form hyperbolic distance formulas (Equations (1)–(3)).
* `Papers.arxiv_2510_27491.proposition_translation`: Proposition 1.
* `Papers.arxiv_2510_27491.PoincareBall.instIsGeodesicSpace` and
  `Papers.arxiv_2510_27491.PoincareBall.eq_geodesic_of_isGeodesicSegment`:
  Existence and uniqueness of geodesic segments in `(𝔹^D, d_H)`.
* `Papers.arxiv_2510_27491.PoincareBall.two_mul_norm_sub_le_dist` and
  `Papers.arxiv_2510_27491.PoincareBall.dist_le_two_mul_cosh_sq_mul_norm`:
  Global lower bound and ball-local upper bound comparing `d_H` with the Euclidean norm.
-/

public section

namespace Papers.arxiv_2510_27491

open Real
open scoped RealInnerProductSpace

/-- The `D`-dimensional Poincaré ball model `𝔹^D = {x ∈ ℝ^D | ‖x‖ < 1}` of hyperbolic space. -/
@[ext]
structure PoincareBall (D : ℕ) where
  /-- Underlying Euclidean coordinate vector in `ℝ^D`. -/
  val : EuclideanSpace ℝ (Fin D)
  /-- Strict membership in the open Euclidean unit ball. -/
  norm_lt_one : ‖val‖ < 1

namespace PoincareBall

variable {D : ℕ}

/-- The origin `O = (0, ..., 0)` of the Poincaré ball `𝔹^D`. -/
def origin : PoincareBall D :=
  ⟨0, by simp⟩

instance instInhabited : Inhabited (PoincareBall D) :=
  ⟨origin⟩

@[simp]
theorem val_origin : (origin (D := D)).val = 0 := by rfl

/-- Negation of a point in the Poincaré ball (reflection through the origin `O`). -/
def neg (u : PoincareBall D) : PoincareBall D :=
  ⟨-u.val, by simpa using u.norm_lt_one⟩

instance instNeg : Neg (PoincareBall D) :=
  ⟨neg⟩

@[simp]
theorem val_neg (u : PoincareBall D) : (-u).val = -u.val := by rfl

@[simp]
theorem neg_neg_self (u : PoincareBall D) : -(-u) = u := by
  ext; simp

theorem norm_sq_lt_one (u : PoincareBall D) : ‖u.val‖ ^ 2 < 1 := by
  have h0 : 0 ≤ ‖u.val‖ := norm_nonneg _
  have h1 : ‖u.val‖ < 1 := u.norm_lt_one
  nlinarith

theorem one_sub_norm_sq_pos (u : PoincareBall D) : 0 < 1 - ‖u.val‖ ^ 2 := by
  linarith [u.norm_sq_lt_one]

theorem one_sub_norm_pos (u : PoincareBall D) : 0 < 1 - ‖u.val‖ := by
  linarith [u.norm_lt_one]

theorem one_add_norm_pos (u : PoincareBall D) : 0 < 1 + ‖u.val‖ := by
  linarith [norm_nonneg u.val]

/-! ### Hyperboloid Embedding and Lorentz Inner Product -/

/-- The Minkowski bilinear form `p.1 * q.1 - ⟪p.2, q.2⟫` on `ℝ × ℝ^D`. -/
noncomputable def lorentzInner (p q : ℝ × EuclideanSpace ℝ (Fin D)) : ℝ :=
  p.1 * q.1 - ⟪p.2, q.2⟫

theorem lorentzInner_eq (p q : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner p q = p.1 * q.1 - ⟪p.2, q.2⟫ := by rfl

theorem lorentzInner_comm (p q : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner p q = lorentzInner q p := by
  unfold lorentzInner
  rw [mul_comm, real_inner_comm]

theorem lorentzInner_self (p : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner p p = p.1 ^ 2 - ‖p.2‖ ^ 2 := by
  unfold lorentzInner
  rw [real_inner_self_eq_norm_sq]
  ring

theorem lorentzInner_add_left (p₁ p₂ q : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner (p₁ + p₂) q = lorentzInner p₁ q + lorentzInner p₂ q := by
  unfold lorentzInner
  simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

theorem lorentzInner_sub_left (p₁ p₂ q : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner (p₁ - p₂) q = lorentzInner p₁ q - lorentzInner p₂ q := by
  unfold lorentzInner
  simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

theorem lorentzInner_smul_left (c : ℝ) (p q : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner (c • p) q = c * lorentzInner p q := by
  unfold lorentzInner
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  ring

theorem lorentzInner_add_right (p q₁ q₂ : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner p (q₁ + q₂) = lorentzInner p q₁ + lorentzInner p q₂ := by
  rw [lorentzInner_comm, lorentzInner_add_left, lorentzInner_comm q₁ p, lorentzInner_comm q₂ p]

theorem lorentzInner_sub_right (p q₁ q₂ : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner p (q₁ - q₂) = lorentzInner p q₁ - lorentzInner p q₂ := by
  rw [lorentzInner_comm, lorentzInner_sub_left, lorentzInner_comm q₁ p, lorentzInner_comm q₂ p]

theorem lorentzInner_smul_right (c : ℝ) (p q : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner p (c • q) = c * lorentzInner p q := by
  rw [lorentzInner_comm, lorentzInner_smul_left, lorentzInner_comm]

/-- Stereographic map from the Poincaré ball `𝔹^D` to the upper hyperboloid sheet in `ℝ × ℝ^D`. -/
noncomputable def toHyperboloid (u : PoincareBall D) : ℝ × EuclideanSpace ℝ (Fin D) :=
  ((1 + ‖u.val‖ ^ 2) / (1 - ‖u.val‖ ^ 2), (2 / (1 - ‖u.val‖ ^ 2)) • u.val)

theorem toHyperboloid_fst (u : PoincareBall D) :
    (toHyperboloid u).1 = (1 + ‖u.val‖ ^ 2) / (1 - ‖u.val‖ ^ 2) := by rfl

theorem toHyperboloid_snd (u : PoincareBall D) :
    (toHyperboloid u).2 = (2 / (1 - ‖u.val‖ ^ 2)) • u.val := by rfl

theorem toHyperboloid_origin : toHyperboloid (origin (D := D)) = (1, 0) := by
  ext <;> simp [toHyperboloid]

theorem one_le_toHyperboloid_fst (u : PoincareBall D) : 1 ≤ (toHyperboloid u).1 := by
  rw [toHyperboloid_fst, one_le_div u.one_sub_norm_sq_pos]
  nlinarith [sq_nonneg ‖u.val‖]

theorem toHyperboloid_fst_pos (u : PoincareBall D) : 0 < (toHyperboloid u).1 :=
  lt_of_lt_of_le zero_lt_one (one_le_toHyperboloid_fst u)

theorem lorentzInner_self_toHyperboloid (u : PoincareBall D) :
    lorentzInner (toHyperboloid u) (toHyperboloid u) = 1 := by
  rw [lorentzInner_self, toHyperboloid_fst, toHyperboloid_snd, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos two_pos u.one_sub_norm_sq_pos)]
  have hpos : 1 - ‖u.val‖ ^ 2 ≠ 0 := u.one_sub_norm_sq_pos.ne'
  field_simp [hpos]
  ring

theorem lorentzInner_toHyperboloid (u v : PoincareBall D) :
    lorentzInner (toHyperboloid u) (toHyperboloid v) =
      1 + 2 * ‖u.val - v.val‖ ^ 2 / ((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)) := by
  unfold lorentzInner toHyperboloid
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [norm_sub_sq_real]
  have hu : 1 - ‖u.val‖ ^ 2 ≠ 0 := u.one_sub_norm_sq_pos.ne'
  have hv : 1 - ‖v.val‖ ^ 2 ≠ 0 := v.one_sub_norm_sq_pos.ne'
  field_simp [hu, hv]
  ring

theorem one_le_lorentzInner_toHyperboloid (u v : PoincareBall D) :
    1 ≤ lorentzInner (toHyperboloid u) (toHyperboloid v) := by
  rw [lorentzInner_toHyperboloid]
  have hnum : 0 ≤ 2 * ‖u.val - v.val‖ ^ 2 := by positivity
  have hden : 0 < (1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2) :=
    mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos
  linarith [div_nonneg hnum hden.le]

/-- Inverse stereographic projection from the upper hyperboloid sheet to `𝔹^D`. -/
noncomputable def ofHyperboloid (p : ℝ × EuclideanSpace ℝ (Fin D))
    (hp1 : 0 < p.1) (hp : lorentzInner p p = 1) : PoincareBall D where
  val := (1 + p.1)⁻¹ • p.2
  norm_lt_one := by
    have hnorm_sq : ‖p.2‖ ^ 2 = p.1 ^ 2 - 1 := by
      rw [lorentzInner_self] at hp
      linarith
    have hp_ge : 1 ≤ p.1 := by
      have : 1 ≤ p.1 ^ 2 := by linarith [sq_nonneg ‖p.2‖]
      nlinarith
    have h1p : 0 < 1 + p.1 := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1p)]
    have hsq : ((1 + p.1)⁻¹ * ‖p.2‖) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, inv_pow, hnorm_sq]
      rw [inv_mul_lt_iff₀ (pow_pos h1p 2)]
      nlinarith
    nlinarith [norm_nonneg p.2, inv_pos.mpr h1p]

theorem val_ofHyperboloid (p : ℝ × EuclideanSpace ℝ (Fin D))
    (hp1 : 0 < p.1) (hp : lorentzInner p p = 1) :
    (ofHyperboloid p hp1 hp).val = (1 + p.1)⁻¹ • p.2 := by rfl

theorem toHyperboloid_ofHyperboloid (p : ℝ × EuclideanSpace ℝ (Fin D))
    (hp1 : 0 < p.1) (hp : lorentzInner p p = 1) :
    toHyperboloid (ofHyperboloid p hp1 hp) = p := by
  have hnorm_sq : ‖p.2‖ ^ 2 = p.1 ^ 2 - 1 := by
    rw [lorentzInner_self] at hp
    linarith
  have h1p : 0 < 1 + p.1 := by linarith
  have hval_sq : ‖(ofHyperboloid p hp1 hp).val‖ ^ 2 = (p.1 - 1) / (p.1 + 1) := by
    rw [val_ofHyperboloid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1p),
      mul_pow, inv_pow, hnorm_sq]
    field_simp [h1p.ne']
    ring
  have h1sub : 1 - ‖(ofHyperboloid p hp1 hp).val‖ ^ 2 = 2 / (p.1 + 1) := by
    rw [hval_sq]
    field_simp [h1p.ne']
    ring
  ext1
  · rw [toHyperboloid_fst, hval_sq]
    field_simp [h1p.ne']
    ring
  · rw [toHyperboloid_snd, h1sub, val_ofHyperboloid, smul_smul]
    have hcoef : 2 / (2 / (p.1 + 1)) * (1 + p.1)⁻¹ = 1 := by
      field_simp [h1p.ne']
      ring
    rw [hcoef, one_smul]

theorem ofHyperboloid_toHyperboloid (u : PoincareBall D) :
    ofHyperboloid (toHyperboloid u) u.toHyperboloid_fst_pos
      u.lorentzInner_self_toHyperboloid = u := by
  ext1
  rw [val_ofHyperboloid, toHyperboloid_fst, toHyperboloid_snd, smul_smul]
  have hu : 1 - ‖u.val‖ ^ 2 ≠ 0 := u.one_sub_norm_sq_pos.ne'
  have hcoef :
      (1 + (1 + ‖u.val‖ ^ 2) / (1 - ‖u.val‖ ^ 2))⁻¹ * (2 / (1 - ‖u.val‖ ^ 2)) = 1 := by
    field_simp [hu]
    ring
  rw [hcoef, one_smul]

theorem toHyperboloid_injective : Function.Injective (toHyperboloid (D := D)) := by
  intro u v huv
  have := congrArg (fun x => (1 + x.1)⁻¹ • x.2) huv
  have hu := congrArg PoincareBall.val (ofHyperboloid_toHyperboloid u)
  have hv := congrArg PoincareBall.val (ofHyperboloid_toHyperboloid v)
  simp only [val_ofHyperboloid] at hu hv
  ext1
  rw [← hu, ← hv, this]

/-! ### Orthogonal Complement Positivity and Reverse Cauchy–Schwarz on the Hyperboloid -/

private theorem neg_lorentzInner_self_ge_of_orth {q w : ℝ × EuclideanSpace ℝ (Fin D)}
    (hq : lorentzInner q q = 1) (hw : lorentzInner w q = 0) :
    ‖w.2‖ ^ 2 ≤ q.1 ^ 2 * (-lorentzInner w w) := by
  have hqnorm : ‖q.2‖ ^ 2 = q.1 ^ 2 - 1 := by
    rw [lorentzInner_self] at hq
    linarith
  have hinner : w.1 * q.1 = ⟪w.2, q.2⟫ := by
    unfold lorentzInner at hw
    linarith
  have hcs : (w.1 * q.1) ^ 2 ≤ ‖w.2‖ ^ 2 * ‖q.2‖ ^ 2 := by
    rw [hinner]
    have h := abs_real_inner_le_norm w.2 q.2
    have hsq := sq_le_sq'
      (by linarith [abs_nonneg ⟪w.2, q.2⟫, norm_nonneg w.2, norm_nonneg q.2]) h
    simpa [mul_pow] using hsq
  rw [lorentzInner_self]
  nlinarith [hqnorm, hcs]

private theorem neg_lorentzInner_self_nonneg_of_orth {q w : ℝ × EuclideanSpace ℝ (Fin D)}
    (hq1 : 0 < q.1) (hq : lorentzInner q q = 1) (hw : lorentzInner w q = 0) :
    0 ≤ -lorentzInner w w := by
  have h := neg_lorentzInner_self_ge_of_orth hq hw
  have hq2 : 0 < q.1 ^ 2 := sq_pos_of_pos hq1
  nlinarith [sq_nonneg ‖w.2‖]

private theorem eq_zero_of_orth_of_lorentzInner_self_eq_zero {q w : ℝ × EuclideanSpace ℝ (Fin D)}
    (hq1 : 0 < q.1) (hq : lorentzInner q q = 1) (hw : lorentzInner w q = 0)
    (hww : lorentzInner w w = 0) : w = 0 := by
  have h := neg_lorentzInner_self_ge_of_orth hq hw
  rw [hww, neg_zero, mul_zero] at h
  have hw2 : w.2 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w.2])
  have hw1 : w.1 = 0 := by
    unfold lorentzInner at hw
    rw [hw2, inner_zero_left, sub_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_right hq1.ne'
  exact Prod.ext hw1 hw2

private theorem lorentzInner_sq_le_of_orth {q u v : ℝ × EuclideanSpace ℝ (Fin D)}
    (hq1 : 0 < q.1) (hq : lorentzInner q q = 1)
    (hu : lorentzInner u q = 0) (hv : lorentzInner v q = 0) :
    lorentzInner u v ^ 2 ≤ (-lorentzInner u u) * (-lorentzInner v v) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (-lorentzInner u u) +
      2 * t * (-lorentzInner u v) + (-lorentzInner v v) := by
    intro t
    have horth : lorentzInner (t • u + v) q = 0 := by
      rw [lorentzInner_add_left, lorentzInner_smul_left, hu, hv, mul_zero, add_zero]
    have hnn := neg_lorentzInner_self_nonneg_of_orth hq1 hq horth
    have hexp : lorentzInner (t • u + v) (t • u + v) =
        t ^ 2 * lorentzInner u u + 2 * t * lorentzInner u v + lorentzInner v v := by
      rw [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
        lorentzInner_smul_left, lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_smul_right, lorentzInner_comm v u]
      ring
    linarith
  have ha : 0 ≤ -lorentzInner u u := neg_lorentzInner_self_nonneg_of_orth hq1 hq hu
  by_cases ha0 : -lorentzInner u u = 0
  · have hu0 : u = 0 := eq_zero_of_orth_of_lorentzInner_self_eq_zero hq1 hq hu (by linarith)
    simp [hu0, lorentzInner]
  · have ha_pos : 0 < -lorentzInner u u := lt_of_le_of_ne ha (Ne.symm ha0)
    set A := -lorentzInner u u
    set B := lorentzInner u v
    set C := -lorentzInner v v
    have h := hquad (B / A)
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A + 2 * (B / A) * (-B) + C) := mul_nonneg ha h
    have hsimp : A * ((B / A) ^ 2 * A + 2 * (B / A) * (-B) + C) = A * C - B ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    linarith

private theorem lorentzInner_triangle {p q r : ℝ × EuclideanSpace ℝ (Fin D)}
    (hq1 : 0 < q.1) (hp : lorentzInner p p = 1) (hq : lorentzInner q q = 1)
    (hr : lorentzInner r r = 1) (hpq : 1 ≤ lorentzInner p q) (hqr : 1 ≤ lorentzInner q r) :
    lorentzInner p r ≤
      lorentzInner p q * lorentzInner q r +
        √(lorentzInner p q ^ 2 - 1) * √(lorentzInner q r ^ 2 - 1) := by
  set a := lorentzInner p q
  set b := lorentzInner q r
  set u := p - a • q
  set v := r - b • q
  have hu : lorentzInner u q = 0 := by
    simp only [u, lorentzInner_sub_left, lorentzInner_smul_left, hq]
    ring
  have hv : lorentzInner v q = 0 := by
    simp only [v, lorentzInner_sub_left, lorentzInner_smul_left, hq, lorentzInner_comm r q]
    ring
  have huu : -lorentzInner u u = a ^ 2 - 1 := by
    simp only [u, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_comm q p, hp, hq]
    ring
  have hvv : -lorentzInner v v = b ^ 2 - 1 := by
    simp only [v, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_comm r q, hr, hq]
    ring
  have huv : lorentzInner u v = lorentzInner p r - a * b := by
    simp only [u, v, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
      lorentzInner_smul_right, hq]
    ring
  have hcs := lorentzInner_sq_le_of_orth hq1 hq hu hv
  rw [huu, hvv, huv] at hcs
  have ha1 : 0 ≤ a ^ 2 - 1 := by nlinarith
  have hb1 : 0 ≤ b ^ 2 - 1 := by nlinarith
  have hle : lorentzInner p r - a * b ≤ √((a ^ 2 - 1) * (b ^ 2 - 1)) := by
    calc lorentzInner p r - a * b
        ≤ |lorentzInner p r - a * b| := le_abs_self _
      _ = √((lorentzInner p r - a * b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((a ^ 2 - 1) * (b ^ 2 - 1)) := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul ha1] at hle
  linarith

/-! ### Metric Space Structure and Closed-Form Distance Identities -/

/-- Hyperbolic distance `d_H(u, v)` on `𝔹^D` (Equation (1)). -/
noncomputable def hypDist (u v : PoincareBall D) : ℝ :=
  Real.arcosh (1 + 2 * ‖u.val - v.val‖ ^ 2 / ((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)))

theorem hypDist_eq_arcosh_lorentzInner (u v : PoincareBall D) :
    hypDist u v = Real.arcosh (lorentzInner (toHyperboloid u) (toHyperboloid v)) := by
  rw [hypDist, lorentzInner_toHyperboloid]

private theorem hypDist_self (u : PoincareBall D) : hypDist u u = 0 := by
  simp [hypDist]

private theorem hypDist_comm (u v : PoincareBall D) : hypDist u v = hypDist v u := by
  rw [hypDist_eq_arcosh_lorentzInner, hypDist_eq_arcosh_lorentzInner, lorentzInner_comm]

private theorem hypDist_triangle (u v w : PoincareBall D) :
    hypDist u w ≤ hypDist u v + hypDist v w := by
  rw [hypDist_eq_arcosh_lorentzInner, hypDist_eq_arcosh_lorentzInner,
    hypDist_eq_arcosh_lorentzInner]
  have huv := one_le_lorentzInner_toHyperboloid u v
  have hvw := one_le_lorentzInner_toHyperboloid v w
  have huw := one_le_lorentzInner_toHyperboloid u w
  have hnn_uv : 0 ≤ Real.arcosh (lorentzInner (toHyperboloid u) (toHyperboloid v)) :=
    Real.arcosh_nonneg huv
  have hnn_vw : 0 ≤ Real.arcosh (lorentzInner (toHyperboloid v) (toHyperboloid w)) :=
    Real.arcosh_nonneg hvw
  have hle : lorentzInner (toHyperboloid u) (toHyperboloid w) ≤
      Real.cosh (Real.arcosh (lorentzInner (toHyperboloid u) (toHyperboloid v)) +
        Real.arcosh (lorentzInner (toHyperboloid v) (toHyperboloid w))) := by
    rw [Real.cosh_add, Real.cosh_arcosh huv, Real.cosh_arcosh hvw,
      Real.sinh_arcosh huv, Real.sinh_arcosh hvw]
    exact lorentzInner_triangle v.toHyperboloid_fst_pos u.lorentzInner_self_toHyperboloid
      v.lorentzInner_self_toHyperboloid w.lorentzInner_self_toHyperboloid huv hvw
  have hcosh_pos : 0 < Real.cosh
      (Real.arcosh (lorentzInner (toHyperboloid u) (toHyperboloid v)) +
        Real.arcosh (lorentzInner (toHyperboloid v) (toHyperboloid w))) := Real.cosh_pos _
  calc Real.arcosh (lorentzInner (toHyperboloid u) (toHyperboloid w))
      ≤ Real.arcosh (Real.cosh
          (Real.arcosh (lorentzInner (toHyperboloid u) (toHyperboloid v)) +
            Real.arcosh (lorentzInner (toHyperboloid v) (toHyperboloid w)))) :=
        (Real.arcosh_le_arcosh (lt_of_lt_of_le zero_lt_one huw) hcosh_pos).mpr hle
    _ = Real.arcosh (lorentzInner (toHyperboloid u) (toHyperboloid v)) +
          Real.arcosh (lorentzInner (toHyperboloid v) (toHyperboloid w)) :=
        Real.arcosh_cosh (add_nonneg hnn_uv hnn_vw)

private theorem eq_of_hypDist_eq_zero {u v : PoincareBall D} (h : hypDist u v = 0) : u = v := by
  rw [hypDist_eq_arcosh_lorentzInner] at h
  have h1 : lorentzInner (toHyperboloid u) (toHyperboloid v) = 1 :=
    (Real.arcosh_eq_zero_iff (one_le_lorentzInner_toHyperboloid u v)).mp h
  rw [lorentzInner_toHyperboloid] at h1
  have hden : 0 < (1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2) :=
    mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos
  have hdiv : 2 * ‖u.val - v.val‖ ^ 2 / ((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)) = 0 := by
    linarith
  have hsq : ‖u.val - v.val‖ ^ 2 = 0 := by
    have hmul : 2 * ‖u.val - v.val‖ ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hden.ne'
    linarith
  have hsub : u.val - v.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact PoincareBall.ext (sub_eq_zero.mp hsub)

/-- The hyperbolic metric space structure `(𝔹^D, d_H)`. -/
noncomputable instance instMetricSpace : MetricSpace (PoincareBall D) where
  dist := hypDist
  dist_self u := by exact hypDist_self u
  dist_comm u v := by exact hypDist_comm u v
  dist_triangle u v w := by exact hypDist_triangle u v w
  eq_of_dist_eq_zero h := by exact eq_of_hypDist_eq_zero h

/-- Equation (1): `arcosh` formula for `d_H(u, v)`. -/
theorem dist_eq_arcosh (u v : PoincareBall D) :
    dist u v =
      Real.arcosh (1 + 2 * ‖u.val - v.val‖ ^ 2 / ((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2))) := by
  rfl

theorem dist_eq_arcosh_lorentzInner (u v : PoincareBall D) :
    dist u v = Real.arcosh (lorentzInner (toHyperboloid u) (toHyperboloid v)) :=
  hypDist_eq_arcosh_lorentzInner u v

theorem cosh_dist (u v : PoincareBall D) :
    Real.cosh (dist u v) = lorentzInner (toHyperboloid u) (toHyperboloid v) := by
  rw [dist_eq_arcosh_lorentzInner, Real.cosh_arcosh (one_le_lorentzInner_toHyperboloid u v)]

theorem sinh_half_dist (u v : PoincareBall D) :
    Real.sinh (dist u v / 2) =
      ‖u.val - v.val‖ / √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)) := by
  have hden : 0 < (1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2) :=
    mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos
  have hnn_l : 0 ≤ Real.sinh (dist u v / 2) :=
    Real.sinh_nonneg_iff.mpr (div_nonneg dist_nonneg two_pos.le)
  have hnn_r : 0 ≤ ‖u.val - v.val‖ / √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)) := by positivity
  have hsq : Real.sinh (dist u v / 2) ^ 2 =
      (‖u.val - v.val‖ / √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2))) ^ 2 := by
    have hcosh : Real.cosh (dist u v) = 1 + 2 * Real.sinh (dist u v / 2) ^ 2 := by
      have := Real.cosh_two_mul (dist u v / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      have h1 := Real.cosh_sq_sub_sinh_sq (dist u v / 2)
      linarith
    rw [cosh_dist, lorentzInner_toHyperboloid] at hcosh
    rw [div_pow, Real.sq_sqrt hden.le]
    have h2 : 2 * Real.sinh (dist u v / 2) ^ 2 =
        2 * (‖u.val - v.val‖ ^ 2 / ((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2))) := by
      rw [← mul_div_assoc]
      linarith
    linarith
  nlinarith

theorem mobius_denom_identity (u v : PoincareBall D) :
    ‖u.val‖ ^ 2 * ‖v.val‖ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1 =
      ‖u.val - v.val‖ ^ 2 + (1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2) := by
  rw [norm_sub_sq_real]
  ring

theorem mobius_denom_pos (u v : PoincareBall D) :
    0 < ‖u.val‖ ^ 2 * ‖v.val‖ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1 := by
  rw [mobius_denom_identity]
  have h1 : 0 ≤ ‖u.val - v.val‖ ^ 2 := sq_nonneg _
  have h2 : 0 < (1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2) :=
    mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos
  linarith

/-- Equation (2): logarithmic formula for `d_H(u, v)`. -/
theorem dist_eq_two_log (u v : PoincareBall D) :
    dist u v =
      2 * Real.log ((‖u.val - v.val‖ + √(‖u.val‖ ^ 2 * ‖v.val‖ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1)) /
        √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2))) := by
  have hden : 0 < (1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2) :=
    mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos
  have hcosh_half : Real.cosh (dist u v / 2) =
      √(‖u.val‖ ^ 2 * ‖v.val‖ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1) /
        √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)) := by
    have hsq : Real.cosh (dist u v / 2) ^ 2 =
        (√(‖u.val‖ ^ 2 * ‖v.val‖ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1) /
          √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2))) ^ 2 := by
      have h1 := Real.cosh_sq_sub_sinh_sq (dist u v / 2)
      rw [sinh_half_dist, div_pow, Real.sq_sqrt hden.le] at h1
      rw [div_pow, Real.sq_sqrt (mobius_denom_pos u v).le, Real.sq_sqrt hden.le,
        mobius_denom_identity, add_div, div_self hden.ne']
      linarith
    have hpos_l : 0 ≤ Real.cosh (dist u v / 2) := (Real.cosh_pos _).le
    have hpos_r : 0 ≤ √(‖u.val‖ ^ 2 * ‖v.val‖ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1) /
        √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)) := by positivity
    nlinarith
  have hexp : Real.exp (dist u v / 2) =
      (‖u.val - v.val‖ + √(‖u.val‖ ^ 2 * ‖v.val‖ ^ 2 - 2 * ⟪u.val, v.val⟫ + 1)) /
        √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)) := by
    have hsum : Real.exp (dist u v / 2) =
        Real.sinh (dist u v / 2) + Real.cosh (dist u v / 2) := by
      rw [Real.sinh_eq, Real.cosh_eq]; ring
    rw [hsum, sinh_half_dist, hcosh_half, add_div]
  rw [← hexp, Real.log_exp]
  ring

/-- Equation (3), `artanh` form: `d_H(O, v) = 2 * artanh ‖v‖`. -/
theorem dist_origin_eq_two_artanh (v : PoincareBall D) :
    dist (origin (D := D)) v = 2 * Real.artanh ‖v.val‖ := by
  have hmem : ‖v.val‖ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg v.val], v.norm_lt_one.le⟩
  rw [Real.artanh_eq_half_log hmem, dist_eq_two_log]
  simp only [val_origin, norm_zero, zero_sub, norm_neg, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, inner_zero_left, mul_zero, sub_zero, zero_add,
    Real.sqrt_one, one_mul]
  have h1 : 0 < 1 - ‖v.val‖ := v.one_sub_norm_pos
  have h2 : 0 < 1 + ‖v.val‖ := v.one_add_norm_pos
  have hsq : 1 - ‖v.val‖ ^ 2 = (1 - ‖v.val‖) * (1 + ‖v.val‖) := by ring
  have hratio : (‖v.val‖ + 1) / √(1 - ‖v.val‖ ^ 2) = √((1 + ‖v.val‖) / (1 - ‖v.val‖)) := by
    rw [Real.sqrt_div h2.le, hsq, Real.sqrt_mul h1.le]
    have hsqrt2 : 0 < √(1 + ‖v.val‖) := Real.sqrt_pos.mpr h2
    have hsqrt1 : 0 < √(1 - ‖v.val‖) := Real.sqrt_pos.mpr h1
    field_simp [hsqrt1.ne', hsqrt2.ne']
    rw [Real.sq_sqrt h2.le]
    ring
  rw [hratio, Real.log_sqrt (div_nonneg h2.le h1.le)]
  ring

/-- Equation (3), `log` form: `d_H(O, v) = log ((1 + ‖v‖) / (1 - ‖v‖))`. -/
theorem dist_origin_eq_log (v : PoincareBall D) :
    dist (origin (D := D)) v = Real.log ((1 + ‖v.val‖) / (1 - ‖v.val‖)) := by
  rw [dist_origin_eq_two_artanh]
  have hmem : ‖v.val‖ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg v.val], v.norm_lt_one.le⟩
  rw [Real.artanh_eq_half_log hmem]
  ring

theorem norm_eq_tanh_half_dist_origin (v : PoincareBall D) :
    ‖v.val‖ = Real.tanh (dist (origin (D := D)) v / 2) := by
  rw [dist_origin_eq_two_artanh, mul_div_cancel_left₀ _ two_ne_zero,
    Real.tanh_artanh ⟨by linarith [norm_nonneg v.val], v.norm_lt_one⟩]

private theorem tanh_mem_Ioo_neg_one_one (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Set.mem_Ioo, Real.tanh_eq_sinh_div_cosh]
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : Real.sinh x < Real.cosh x := Real.sinh_lt_cosh x
  have h2 : -Real.cosh x < Real.sinh x := by
    have := Real.sinh_lt_cosh (-x)
    rw [Real.sinh_neg, Real.cosh_neg] at this
    linarith
  exact ⟨(lt_div_iff₀ hc).mpr (by linarith), (div_lt_iff₀ hc).mpr (by linarith)⟩

theorem mem_closedBall_origin_iff (v : PoincareBall D) {R : ℝ} (_hR : 0 ≤ R) :
    v ∈ Metric.closedBall (origin (D := D)) R ↔ ‖v.val‖ ≤ Real.tanh (R / 2) := by
  rw [Metric.mem_closedBall, dist_comm, dist_origin_eq_two_artanh]
  have h1 : ‖v.val‖ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg v.val], v.norm_lt_one⟩
  have h2 : Real.tanh (R / 2) ∈ Set.Ioo (-1 : ℝ) 1 := tanh_mem_Ioo_neg_one_one (R / 2)
  rw [← Real.artanh_le_artanh_iff h1 h2, Real.artanh_tanh]
  constructor <;> intro h <;> linarith

/-! ### Hyperbolic Translations (Proposition 1) -/

private noncomputable def lorentzBoost (q p : ℝ × EuclideanSpace ℝ (Fin D)) :
    ℝ × EuclideanSpace ℝ (Fin D) :=
  (q.1 * p.1 + ⟪q.2, p.2⟫, p.2 + (p.1 + ⟪q.2, p.2⟫ / (q.1 + 1)) • q.2)

private theorem lorentzInner_lorentzBoost {q : ℝ × EuclideanSpace ℝ (Fin D)}
    (hq1 : 0 < q.1) (hq : lorentzInner q q = 1)
    (p₁ p₂ : ℝ × EuclideanSpace ℝ (Fin D)) :
    lorentzInner (lorentzBoost q p₁) (lorentzBoost q p₂) = lorentzInner p₁ p₂ := by
  have hqnorm : ⟪q.2, q.2⟫ = q.1 ^ 2 - 1 := by
    unfold lorentzInner at hq
    linarith
  have hq1_add : q.1 + 1 ≠ 0 := by linarith
  unfold lorentzInner lorentzBoost
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm p₁.2 q.2, real_inner_comm p₂.2 q.2, hqnorm]
  field_simp [hq1_add]
  ring

private theorem mobius_translate_denom_pos (h u : PoincareBall D) :
    0 < ‖h.val‖ ^ 2 * ‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1 := by
  have hneg : 0 < ‖(-h).val‖ ^ 2 * ‖u.val‖ ^ 2 - 2 * ⟪(-h).val, u.val⟫ + 1 :=
    mobius_denom_pos (-h) u
  simp only [val_neg, norm_neg, inner_neg_left] at hneg
  rw [real_inner_comm h.val u.val]
  linarith

/-- Raw hyperbolic translation `τ_h(u)` in `𝔹^D` sending `O` to `h` (Section 2.1). -/
noncomputable def mobiusTranslateFun (h u : PoincareBall D) : PoincareBall D where
  val := (‖h.val‖ ^ 2 * ‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1)⁻¹ •
    ((1 - ‖h.val‖ ^ 2) • u.val + (‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1) • h.val)
  norm_lt_one := by
    set d := ‖h.val‖ ^ 2 * ‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1
    have hd : 0 < d := mobius_translate_denom_pos h u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    have hnum_sq :
        ‖(1 - ‖h.val‖ ^ 2) • u.val + (‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1) • h.val‖ ^ 2 =
          d ^ 2 - (1 - ‖h.val‖ ^ 2) * (1 - ‖u.val‖ ^ 2) * d := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      simp only [mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hprod : 0 < (1 - ‖h.val‖ ^ 2) * (1 - ‖u.val‖ ^ 2) * d :=
      mul_pos (mul_pos h.one_sub_norm_sq_pos u.one_sub_norm_sq_pos) hd
    have hlt_sq : (d⁻¹ * ‖(1 - ‖h.val‖ ^ 2) • u.val +
        (‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1) • h.val‖) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, inv_pow, hnum_sq, inv_mul_lt_iff₀ (pow_pos hd 2)]
      linarith
    nlinarith [norm_nonneg ((1 - ‖h.val‖ ^ 2) • u.val +
      (‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1) • h.val), inv_pos.mpr hd]

private theorem toHyperboloid_mobiusTranslateFun (h u : PoincareBall D) :
    toHyperboloid (mobiusTranslateFun h u) =
      lorentzBoost (toHyperboloid h) (toHyperboloid u) := by
  set d := ‖h.val‖ ^ 2 * ‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1
  have hd : 0 < d := mobius_translate_denom_pos h u
  have hh : 1 - ‖h.val‖ ^ 2 ≠ 0 := h.one_sub_norm_sq_pos.ne'
  have hu : 1 - ‖u.val‖ ^ 2 ≠ 0 := u.one_sub_norm_sq_pos.ne'
  have hnum_sq :
      ‖(1 - ‖h.val‖ ^ 2) • u.val + (‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1) • h.val‖ ^ 2 =
        d ^ 2 - (1 - ‖h.val‖ ^ 2) * (1 - ‖u.val‖ ^ 2) * d := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    simp only [mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hnorm_sq : ‖(mobiusTranslateFun h u).val‖ ^ 2 =
      1 - (1 - ‖h.val‖ ^ 2) * (1 - ‖u.val‖ ^ 2) / d := by
    change ‖d⁻¹ • ((1 - ‖h.val‖ ^ 2) • u.val +
      (‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1) • h.val)‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow, inv_pow, hnum_sq]
    field_simp [hd.ne']
  have h1sub : 1 - ‖(mobiusTranslateFun h u).val‖ ^ 2 =
      (1 - ‖h.val‖ ^ 2) * (1 - ‖u.val‖ ^ 2) / d := by
    rw [hnorm_sq]; ring
  ext1
  · rw [toHyperboloid_fst, hnorm_sq]
    unfold lorentzBoost toHyperboloid
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm u.val h.val]
    have hd_ne : d ≠ 0 := hd.ne'
    dsimp only [d] at hd_ne ⊢
    field_simp [hd_ne, hh, hu]
    ring
  · rw [toHyperboloid_snd, h1sub]
    change (2 / ((1 - ‖h.val‖ ^ 2) * (1 - ‖u.val‖ ^ 2) / d)) •
        (d⁻¹ • ((1 - ‖h.val‖ ^ 2) • u.val +
          (‖u.val‖ ^ 2 + 2 * ⟪u.val, h.val⟫ + 1) • h.val)) =
      (lorentzBoost (toHyperboloid h) (toHyperboloid u)).2
    unfold lorentzBoost toHyperboloid
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm h.val u.val,
      smul_add, smul_smul]
    congr 1
    · congr 1
      field_simp [hd.ne', hh, hu]
    · congr 1
      have hden : (1 + ‖h.val‖ ^ 2) / (1 - ‖h.val‖ ^ 2) + 1 = 2 / (1 - ‖h.val‖ ^ 2) := by
        field_simp [hh]; ring
      rw [hden]
      field_simp [hd.ne', hh, hu]
      ring

private theorem mobiusTranslateFun_isometry (h : PoincareBall D) :
    Isometry (mobiusTranslateFun h) := by
  refine Isometry.of_dist_eq fun u v => ?_
  rw [dist_eq_arcosh_lorentzInner, dist_eq_arcosh_lorentzInner,
    toHyperboloid_mobiusTranslateFun, toHyperboloid_mobiusTranslateFun,
    lorentzInner_lorentzBoost h.toHyperboloid_fst_pos h.lorentzInner_self_toHyperboloid]

private theorem mobiusTranslateFun_origin (h : PoincareBall D) :
    mobiusTranslateFun h origin = h := by
  ext1
  simp [mobiusTranslateFun]

private theorem mobiusTranslateFun_neg_cancel (h u : PoincareBall D) :
    mobiusTranslateFun (-h) (mobiusTranslateFun h u) = u := by
  apply toHyperboloid_injective
  rw [toHyperboloid_mobiusTranslateFun, toHyperboloid_mobiusTranslateFun]
  have hneg : toHyperboloid (-h) = ((toHyperboloid h).1, -(toHyperboloid h).2) := by
    ext1
    · simp [toHyperboloid]
    · simp [toHyperboloid, smul_neg]
  rw [hneg]
  set q := toHyperboloid h
  set p := toHyperboloid u
  have hq1 : 0 < q.1 := h.toHyperboloid_fst_pos
  have hq : ⟪q.2, q.2⟫ = q.1 ^ 2 - 1 := by
    have := h.lorentzInner_self_toHyperboloid
    unfold lorentzInner at this
    linarith
  have hq1_add : q.1 + 1 ≠ 0 := by linarith
  unfold lorentzBoost
  ext1
  · simp only [inner_neg_left, inner_add_right, inner_smul_right, hq]
    field_simp [hq1_add]
    ring
  · simp only [inner_neg_left, inner_add_right, inner_smul_right, hq, smul_neg, add_assoc]
    rw [← sub_eq_add_neg, ← sub_smul]
    have hzero : (p.1 + ⟪q.2, p.2⟫ / (q.1 + 1)) -
        (q.1 * p.1 +
          (⟪q.2, p.2⟫ + (-⟪q.2, p.2⟫ + (p.1 + ⟪q.2, p.2⟫ / (q.1 + 1)) * -(q.1 ^ 2 - 1)) /
            (q.1 + 1))) = 0 := by
      field_simp [hq1_add]
      ring
    rw [hzero, zero_smul, add_zero]

/-- The hyperbolic translation isometry `τ_h : 𝔹^D ≃ᵢ 𝔹^D` satisfying `τ_h(O) = h`. -/
noncomputable def mobiusTranslate (h : PoincareBall D) : PoincareBall D ≃ᵢ PoincareBall D where
  toFun := mobiusTranslateFun h
  invFun := mobiusTranslateFun (-h)
  left_inv u := mobiusTranslateFun_neg_cancel h u
  right_inv u := by
    have := mobiusTranslateFun_neg_cancel (-h) u
    rwa [neg_neg_self] at this
  isometry_toFun := mobiusTranslateFun_isometry h

@[simp]
theorem mobiusTranslate_origin (h : PoincareBall D) : mobiusTranslate h origin = h :=
  mobiusTranslateFun_origin h

/-- The inverse hyperbolic translation `μ_h = τ_h⁻¹ : 𝔹^D ≃ᵢ 𝔹^D` mapping `h` to `O`. -/
noncomputable def mobiusToOrigin (h : PoincareBall D) : PoincareBall D ≃ᵢ PoincareBall D :=
  (mobiusTranslate h).symm

@[simp]
theorem mobiusToOrigin_self (h : PoincareBall D) : mobiusToOrigin h h = origin := by
  rw [mobiusToOrigin, IsometryEquiv.symm_apply_eq, mobiusTranslate_origin]

@[simp]
theorem mobiusToOrigin_symm (h : PoincareBall D) :
    (mobiusToOrigin h).symm = mobiusTranslate h := by rfl

theorem mobiusToOrigin_apply (h u : PoincareBall D) :
    mobiusToOrigin h u = mobiusTranslate (-h) u := by rfl

/-- Cost-instrumented evaluation of `μ_h(p)` in `5 * D + 5` elementary arithmetic operations
(`3 * D` for the three inner products `‖h‖²`, `‖p‖²`, `⟪p, h⟫`, `5` scalar operations, and
`2 * D` for the vector combination and scaling). -/
noncomputable def mobiusToOriginAlgo (h p : PoincareBall D) :
    Cslib.Algorithms.Lean.TimeM ℕ (PoincareBall D) :=
  ⟨mobiusToOrigin h p, 5 * D + 5⟩

@[simp]
theorem ret_mobiusToOriginAlgo (h p : PoincareBall D) :
    (mobiusToOriginAlgo h p).ret = mobiusToOrigin h p := by rfl

@[simp]
theorem time_mobiusToOriginAlgo (h p : PoincareBall D) :
    (mobiusToOriginAlgo h p).time = 5 * D + 5 := by rfl

/-! ### Geodesics in the Poincaré Ball -/

private theorem geodesic_hyp_spec {u v : PoincareBall D} (huv : u ≠ v) {t : ℝ} :
    let d := dist u v
    let p := toHyperboloid u
    let r := toHyperboloid v
    let q := (Real.sinh ((1 - t) * d) / Real.sinh d) • p +
      (Real.sinh (t * d) / Real.sinh d) • r
    0 < q.1 ∧ lorentzInner q q = 1 := by
  intro d p r q
  have hd : 0 < d := dist_pos.mpr huv
  have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
  have hpr : lorentzInner p r = Real.cosh d := (cosh_dist u v).symm
  have hpp : lorentzInner p p = 1 := u.lorentzInner_self_toHyperboloid
  have hrr : lorentzInner r r = 1 := v.lorentzInner_self_toHyperboloid
  have hqq : lorentzInner q q = 1 := by
    change lorentzInner
      ((Real.sinh ((1 - t) * d) / Real.sinh d) • p +
        (Real.sinh (t * d) / Real.sinh d) • r)
      ((Real.sinh ((1 - t) * d) / Real.sinh d) • p +
        (Real.sinh (t * d) / Real.sinh d) • r) = 1
    rw [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
      lorentzInner_smul_left, lorentzInner_smul_left, lorentzInner_smul_left,
      lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
      lorentzInner_smul_right, lorentzInner_smul_right,
      lorentzInner_comm r p, hpp, hrr, hpr]
    have htrig : Real.sinh ((1 - t) * d) ^ 2 +
        2 * Real.sinh ((1 - t) * d) * Real.sinh (t * d) * Real.cosh d +
        Real.sinh (t * d) ^ 2 = Real.sinh d ^ 2 := by
      have h1 : d = (1 - t) * d + t * d := by ring
      have h2 := Real.sinh_add ((1 - t) * d) (t * d)
      have h3 := Real.cosh_add ((1 - t) * d) (t * d)
      rw [← h1] at h2 h3
      have h4 := Real.cosh_sq_sub_sinh_sq ((1 - t) * d)
      have h5 := Real.cosh_sq_sub_sinh_sq (t * d)
      set a := Real.sinh ((1 - t) * d)
      set b := Real.sinh (t * d)
      set c := Real.cosh ((1 - t) * d)
      set e := Real.cosh (t * d)
      have hident : (a * e + c * b) ^ 2 - (a ^ 2 + 2 * a * b * (c * e + a * b) + b ^ 2) =
          a ^ 2 * (e ^ 2 - b ^ 2 - 1) + b ^ 2 * (c ^ 2 - a ^ 2 - 1) := by ring
      rw [h2, h3]
      have h4' : c ^ 2 - a ^ 2 - 1 = 0 := by linarith
      have h5' : e ^ 2 - b ^ 2 - 1 = 0 := by linarith
      rw [h4', h5', mul_zero, mul_zero, add_zero] at hident
      linarith
    field_simp [hsd.ne']
    linarith [htrig]
  have hq1 : 0 < q.1 := by
    have hqp : lorentzInner q p = Real.cosh (t * d) := by
      change lorentzInner
        ((Real.sinh ((1 - t) * d) / Real.sinh d) • p +
          (Real.sinh (t * d) / Real.sinh d) • r) p = _
      rw [lorentzInner_add_left, lorentzInner_smul_left, lorentzInner_smul_left,
        lorentzInner_comm r p, hpp, hpr]
      have hsinh_sub : Real.sinh ((1 - t) * d) + Real.sinh (t * d) * Real.cosh d =
          Real.cosh (t * d) * Real.sinh d := by
        have h1 := Real.sinh_sub d (t * d)
        have h2 : d - t * d = (1 - t) * d := by ring
        rw [h2] at h1
        linarith
      field_simp [hsd.ne']
      linarith
    have hqp_pos : 0 < lorentzInner q p := by
      rw [hqp]
      exact Real.cosh_pos _
    have hp1 : 0 < p.1 := u.toHyperboloid_fst_pos
    have hpn : ‖p.2‖ < p.1 := by
      rw [lorentzInner_self] at hpp
      nlinarith [norm_nonneg p.2]
    have hqn : ‖q.2‖ < |q.1| := by
      rw [lorentzInner_self] at hqq
      have : ‖q.2‖ ^ 2 < q.1 ^ 2 := by linarith
      have h1 : |‖q.2‖| < |q.1| := sq_lt_sq.mp this
      rwa [abs_of_nonneg (norm_nonneg q.2)] at h1
    by_contra hle
    push Not at hle
    have hq_abs : |q.1| = -q.1 := abs_of_nonpos hle
    have hcs : -(‖q.2‖ * ‖p.2‖) ≤ ⟪q.2, p.2⟫ := by
      have := abs_real_inner_le_norm q.2 p.2
      linarith [neg_abs_le ⟪q.2, p.2⟫]
    have hneg : lorentzInner q p ≤ 0 := by
      unfold lorentzInner
      nlinarith [hcs, hpn, hqn, hq_abs, norm_nonneg q.2, norm_nonneg p.2]
    linarith
  exact ⟨hq1, hqq⟩

/-- Explicit unit-interval geodesic segment `[u, v]` in `(𝔹^D, d_H)` via the hyperboloid model. -/
noncomputable def geodesic (u v : PoincareBall D) (t : ℝ) : PoincareBall D :=
  @dite _ (u = v) (Classical.propDecidable _) (fun _ => u) fun huv =>
    let d := dist u v
    let q := (Real.sinh ((1 - t) * d) / Real.sinh d) • toHyperboloid u +
      (Real.sinh (t * d) / Real.sinh d) • toHyperboloid v
    ofHyperboloid q (geodesic_hyp_spec huv (t := t)).1 (geodesic_hyp_spec huv (t := t)).2

theorem toHyperboloid_geodesic {u v : PoincareBall D} (huv : u ≠ v) (t : ℝ) :
    toHyperboloid (geodesic u v t) =
      (Real.sinh ((1 - t) * dist u v) / Real.sinh (dist u v)) • toHyperboloid u +
        (Real.sinh (t * dist u v) / Real.sinh (dist u v)) • toHyperboloid v := by
  unfold geodesic
  rw [dite_eq_right_of_eq_false (eq_false huv)]
  exact toHyperboloid_ofHyperboloid _ _ _

/-- The explicit curve `geodesic u v` is a `TauCeti.IsGeodesicSegment` from `u` to `v`. -/
theorem isGeodesicSegment_geodesic (u v : PoincareBall D) :
    TauCeti.IsGeodesicSegment (geodesic u v) u v := by
  by_cases huv : u = v
  · subst huv
    have hfun : geodesic u u = fun _ => u := by
      ext t; simp [geodesic]
    rw [hfun]
    exact TauCeti.isGeodesicSegment_const u
  · have hd : 0 < dist u v := dist_pos.mpr huv
    have hsd : 0 < Real.sinh (dist u v) := Real.sinh_pos_iff.mpr hd
    refine ⟨?_, ?_, ?_⟩
    · apply toHyperboloid_injective
      rw [toHyperboloid_geodesic huv 0]
      simp [div_self hsd.ne']
    · apply toHyperboloid_injective
      rw [toHyperboloid_geodesic huv 1]
      simp [div_self hsd.ne']
    · intro s _ t _
      rw [dist_eq_arcosh_lorentzInner, toHyperboloid_geodesic huv s,
        toHyperboloid_geodesic huv t]
      set d := dist u v
      set p := toHyperboloid u
      set r := toHyperboloid v
      have hpp : lorentzInner p p = 1 := u.lorentzInner_self_toHyperboloid
      have hrr : lorentzInner r r = 1 := v.lorentzInner_self_toHyperboloid
      have hpr : lorentzInner p r = Real.cosh d := (cosh_dist u v).symm
      have hinner :
          lorentzInner
            ((Real.sinh ((1 - s) * d) / Real.sinh d) • p +
              (Real.sinh (s * d) / Real.sinh d) • r)
            ((Real.sinh ((1 - t) * d) / Real.sinh d) • p +
              (Real.sinh (t * d) / Real.sinh d) • r) =
            Real.cosh ((s - t) * d) := by
        rw [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
          lorentzInner_smul_left, lorentzInner_smul_left, lorentzInner_smul_left,
          lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
          lorentzInner_smul_right, lorentzInner_smul_right,
          lorentzInner_comm r p, hpp, hrr, hpr]
        have h1 : Real.sinh ((1 - s) * d) =
            Real.sinh d * Real.cosh (s * d) - Real.cosh d * Real.sinh (s * d) := by
          have := Real.sinh_sub d (s * d)
          have heq : d - s * d = (1 - s) * d := by ring
          rwa [heq] at this
        have h2 : Real.sinh ((1 - t) * d) =
            Real.sinh d * Real.cosh (t * d) - Real.cosh d * Real.sinh (t * d) := by
          have := Real.sinh_sub d (t * d)
          have heq : d - t * d = (1 - t) * d := by ring
          rwa [heq] at this
        have h3 : Real.cosh ((s - t) * d) =
            Real.cosh (s * d) * Real.cosh (t * d) - Real.sinh (s * d) * Real.sinh (t * d) := by
          have := Real.cosh_sub (s * d) (t * d)
          have heq : s * d - t * d = (s - t) * d := by ring
          rwa [heq] at this
        have h4 := Real.cosh_sq_sub_sinh_sq d
        rw [h1, h2, h3]
        set cs := Real.cosh (s * d)
        set ss := Real.sinh (s * d)
        set ct := Real.cosh (t * d)
        set st := Real.sinh (t * d)
        set cd := Real.cosh d
        set sd := Real.sinh d
        field_simp [hsd.ne']
        have hident :
            ((sd * cs - cd * ss) * (sd * ct - cd * st) +
              (sd * cs - cd * ss) * st * cd +
              ss * (sd * ct - cd * st) * cd +
              ss * st) - sd ^ 2 * (cs * ct - ss * st) =
            ss * st * (1 - (cd ^ 2 - sd ^ 2)) := by ring
        have h4' : 1 - (cd ^ 2 - sd ^ 2) = 0 := by linarith
        rw [h4', mul_zero] at hident
        linarith
      rw [hinner, ← Real.cosh_abs, abs_mul, abs_of_pos hd,
        Real.arcosh_cosh (mul_nonneg (abs_nonneg _) hd.le)]

/-- The Poincaré ball `(𝔹^D, d_H)` is a geodesic metric space (`TauCeti.IsGeodesicSpace`). -/
instance instIsGeodesicSpace : TauCeti.IsGeodesicSpace (PoincareBall D) where
  exists_isGeodesicSegment u v := ⟨geodesic u v, isGeodesicSegment_geodesic u v⟩

/-- Uniqueness of metric-betweenness points in `(𝔹^D, d_H)`: any point `w` satisfying
`dist u w + dist w v = dist u v` equals `geodesic u v (dist u w / dist u v)`. -/
theorem eq_geodesic_of_dist_add_dist_eq {u v w : PoincareBall D}
    (huv : u ≠ v) (hadd : dist u w + dist w v = dist u v) :
    w = geodesic u v (dist u w / dist u v) := by
  have hd : 0 < dist u v := dist_pos.mpr huv
  set s := dist u w
  set t := dist w v
  have hs : 0 ≤ s := dist_nonneg
  have ht : 0 ≤ t := dist_nonneg
  by_cases hs0 : s = 0
  · have huw : u = w := dist_eq_zero.mp hs0
    subst huw
    have : dist u u / dist u v = 0 := by simp
    rw [this, (isGeodesicSegment_geodesic u v).source]
  · by_cases ht0 : t = 0
    · have hwv : w = v := dist_eq_zero.mp ht0
      subst hwv
      rw [div_self hd.ne', (isGeodesicSegment_geodesic u w).target]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      set p := toHyperboloid u
      set q := toHyperboloid w
      set r := toHyperboloid v
      have hpq : lorentzInner p q = Real.cosh s := (cosh_dist u w).symm
      have hqr : lorentzInner q r = Real.cosh t := (cosh_dist w v).symm
      have hpr : lorentzInner p r = Real.cosh (s + t) := by
        rw [hadd]; exact (cosh_dist u v).symm
      have hpp : lorentzInner p p = 1 := u.lorentzInner_self_toHyperboloid
      have hqq : lorentzInner q q = 1 := w.lorentzInner_self_toHyperboloid
      have hrr : lorentzInner r r = 1 := v.lorentzInner_self_toHyperboloid
      set x := p - Real.cosh s • q
      set y := r - Real.cosh t • q
      have hxq : lorentzInner x q = 0 := by
        simp only [x, lorentzInner_sub_left, lorentzInner_smul_left, hpq, hqq]; ring
      have hyq : lorentzInner y q = 0 := by
        simp only [y, lorentzInner_sub_left, lorentzInner_smul_left, lorentzInner_comm r q,
          hqr, hqq]
        ring
      have hxx : lorentzInner x x = -Real.sinh s ^ 2 := by
        simp only [x, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
          lorentzInner_smul_right, lorentzInner_comm q p, hpp, hqq, hpq]
        linarith [Real.cosh_sq_sub_sinh_sq s]
      have hyy : lorentzInner y y = -Real.sinh t ^ 2 := by
        simp only [y, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
          lorentzInner_smul_right, lorentzInner_comm r q, hrr, hqq, hqr]
        linarith [Real.cosh_sq_sub_sinh_sq t]
      have hxy : lorentzInner x y = Real.sinh s * Real.sinh t := by
        simp only [x, y, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_smul_left,
          lorentzInner_smul_right, hqq, hpq, hqr, hpr, Real.cosh_add]
        ring
      set z := Real.sinh t • x + Real.sinh s • y
      have hzq : lorentzInner z q = 0 := by
        simp only [z, lorentzInner_add_left, lorentzInner_smul_left, hxq, hyq]
        ring
      have hzz : lorentzInner z z = 0 := by
        simp only [z, lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
          lorentzInner_smul_right, lorentzInner_comm y x, hxx, hyy, hxy]
        ring
      have hz0 : z = 0 := eq_zero_of_orth_of_lorentzInner_self_eq_zero
        w.toHyperboloid_fst_pos hqq hzq hzz
      apply toHyperboloid_injective
      rw [toHyperboloid_geodesic huv (s / dist u v)]
      have h1 : (1 - s / dist u v) * dist u v = t := by
        have : (1 - s / dist u v) * dist u v = dist u v - s := by
          field_simp [hd.ne']
        linarith
      have h2 : s / dist u v * dist u v = s := div_mul_cancel₀ s hd.ne'
      rw [h1, h2]
      have hsd : Real.sinh (dist u v) ≠ 0 := (Real.sinh_pos_iff.mpr hd).ne'
      have hcomb : Real.sinh (dist u v) • q = Real.sinh t • p + Real.sinh s • r := by
        have hadd_sinh : Real.sinh (dist u v) =
            Real.sinh t * Real.cosh s + Real.sinh s * Real.cosh t := by
          rw [← hadd, Real.sinh_add]; ring
        have hz_eq : Real.sinh t • p + Real.sinh s • r -
            (Real.sinh t * Real.cosh s + Real.sinh s * Real.cosh t) • q = 0 := by
          have : Real.sinh t • p + Real.sinh s • r -
              (Real.sinh t * Real.cosh s + Real.sinh s * Real.cosh t) • q = z := by
            simp only [z, x, y, smul_sub, smul_smul, add_smul]
            abel
          rw [this, hz0]
        rw [hadd_sinh]
        exact (sub_eq_zero.mp hz_eq).symm
      have hq_eq : q = (Real.sinh (dist u v))⁻¹ • (Real.sinh t • p + Real.sinh s • r) := by
        rw [← hcomb, inv_smul_smul₀ hsd]
      change q = (Real.sinh t / Real.sinh (dist u v)) • p +
        (Real.sinh s / Real.sinh (dist u v)) • r
      rw [hq_eq, smul_add, smul_smul, smul_smul]
      simp [div_eq_inv_mul]

/-- Uniqueness of geodesic segments in `(𝔹^D, d_H)`: every `TauCeti.IsGeodesicSegment γ u v`
agrees with `geodesic u v` on `[0, 1]`. -/
theorem eq_geodesic_of_isGeodesicSegment {γ : ℝ → PoincareBall D} {u v : PoincareBall D}
    (hγ : TauCeti.IsGeodesicSegment γ u v) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    γ t = geodesic u v t := by
  by_cases huv : u = v
  · subst huv
    have h0 : dist u (γ t) = 0 := by rw [hγ.dist_source_apply ht, dist_self, mul_zero]
    rw [← dist_eq_zero.mp h0]
    simp [geodesic]
  · have hd : 0 < dist u v := dist_pos.mpr huv
    have hadd : dist u (γ t) + dist (γ t) v = dist u v := by
      rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
      ring
    have heq := eq_geodesic_of_dist_add_dist_eq huv hadd
    rw [hγ.dist_source_apply ht, mul_div_cancel_right₀ t hd.ne'] at heq
    exact heq

/-! ### Comparison Between Hyperbolic and Euclidean Metrics -/

private theorem self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun y : ℝ => Real.sinh y - y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((Real.continuous_sinh.sub continuous_id).continuousOn)
    · exact ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
    · intro y _
      have hd : HasDerivAt (fun z : ℝ => Real.sinh z - z) (Real.cosh y - 1) y :=
        (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
      rw [hd.deriv]
      linarith [Real.one_le_cosh y]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.sinh_zero, sub_zero] at hle
  linarith

/-- Upper bound `d_H(u, v) ≤ 2 * cosh(R / 2)² * ‖u - v‖` on any hyperbolic ball `B_H(O, R)`. -/
theorem dist_le_two_mul_cosh_sq_mul_norm {R : ℝ} (hR : 0 ≤ R) {u v : PoincareBall D}
    (hu : u ∈ Metric.closedBall (origin (D := D)) R)
    (hv : v ∈ Metric.closedBall (origin (D := D)) R) :
    dist u v ≤ 2 * Real.cosh (R / 2) ^ 2 * ‖u.val - v.val‖ := by
  have hden : 0 < (1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2) :=
    mul_pos u.one_sub_norm_sq_pos v.one_sub_norm_sq_pos
  set A := ‖u.val - v.val‖ / √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2))
  have hA_nn : 0 ≤ A := by positivity
  have hd_le_2A : dist u v ≤ 2 * A := by
    have h1 : Real.sinh (dist u v / 2) ≤ Real.sinh A := by
      rw [sinh_half_dist]; exact self_le_sinh hA_nn
    have h2 : dist u v / 2 ≤ A := Real.sinh_le_sinh.mp h1
    linarith
  have hu_norm : ‖u.val‖ ≤ Real.tanh (R / 2) := (mem_closedBall_origin_iff u hR).mp hu
  have hv_norm : ‖v.val‖ ≤ Real.tanh (R / 2) := (mem_closedBall_origin_iff v hR).mp hv
  have hsech : 1 - Real.tanh (R / 2) ^ 2 = (Real.cosh (R / 2) ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc : Real.cosh (R / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq (R / 2)
    field_simp [hc]
    linarith
  have hu_sub : (Real.cosh (R / 2) ^ 2)⁻¹ ≤ 1 - ‖u.val‖ ^ 2 := by
    rw [← hsech]
    have hnn : 0 ≤ ‖u.val‖ := norm_nonneg _
    nlinarith
  have hv_sub : (Real.cosh (R / 2) ^ 2)⁻¹ ≤ 1 - ‖v.val‖ ^ 2 := by
    rw [← hsech]
    have hnn : 0 ≤ ‖v.val‖ := norm_nonneg _
    nlinarith
  have hprod : ((Real.cosh (R / 2) ^ 2)⁻¹) ^ 2 ≤ (1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2) := by
    rw [sq]
    exact mul_le_mul hu_sub hv_sub (by positivity) u.one_sub_norm_sq_pos.le
  have hsqrt_ge : (Real.cosh (R / 2) ^ 2)⁻¹ ≤ √((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)) := by
    have := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_sq (by positivity)] at this
  have hinv_le : (√((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)))⁻¹ ≤ Real.cosh (R / 2) ^ 2 := by
    calc (√((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)))⁻¹
        ≤ ((Real.cosh (R / 2) ^ 2)⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) hsqrt_ge
      _ = Real.cosh (R / 2) ^ 2 := inv_inv _
  calc dist u v ≤ 2 * A := hd_le_2A
    _ = 2 * ((√((1 - ‖u.val‖ ^ 2) * (1 - ‖v.val‖ ^ 2)))⁻¹ * ‖u.val - v.val‖) := by
        simp [A, div_eq_inv_mul]
    _ ≤ 2 * (Real.cosh (R / 2) ^ 2 * ‖u.val - v.val‖) := by
        gcongr
    _ = 2 * Real.cosh (R / 2) ^ 2 * ‖u.val - v.val‖ := by ring

private theorem lorentzInner_lincomb (a b c e : ℝ)
    {p ξ : ℝ × EuclideanSpace ℝ (Fin D)}
    (hpp : lorentzInner p p = 1) (hpξ : lorentzInner p ξ = 0)
    (hξξ : lorentzInner ξ ξ = -1) :
    lorentzInner (a • p + b • ξ) (c • p + e • ξ) = a * c - b * e := by
  rw [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
    lorentzInner_smul_left, lorentzInner_smul_left, lorentzInner_smul_left,
    lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
    lorentzInner_smul_right, lorentzInner_smul_right, lorentzInner_comm ξ p,
    hpp, hpξ, hξξ]
  ring

/-- Global lower bound `2 * ‖u - v‖ ≤ d_H(u, v)` on all of `𝔹^D`. -/
theorem two_mul_norm_sub_le_dist (u v : PoincareBall D) :
    2 * ‖u.val - v.val‖ ≤ dist u v := by
  by_cases huv : u = v
  · subst huv; simp
  · set d := dist u v
    have hd : 0 < d := dist_pos.mpr huv
    have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
    set p := toHyperboloid u
    set r := toHyperboloid v
    set ξ : ℝ × EuclideanSpace ℝ (Fin D) := (Real.sinh d)⁻¹ • (r - Real.cosh d • p)
    have hpp : lorentzInner p p = 1 := u.lorentzInner_self_toHyperboloid
    have hrr : lorentzInner r r = 1 := v.lorentzInner_self_toHyperboloid
    have hpr : lorentzInner p r = Real.cosh d := (cosh_dist u v).symm
    have hpξ : lorentzInner p ξ = 0 := by
      simp only [ξ, lorentzInner_smul_right, lorentzInner_sub_right, hpr, hpp]
      ring
    have hξξ : lorentzInner ξ ξ = -1 := by
      simp only [ξ, lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_sub_left,
        lorentzInner_sub_right, lorentzInner_comm r p, hpp, hrr, hpr]
      have hcs := Real.cosh_sq_sub_sinh_sq d
      field_simp [hsd.ne']
      linarith
    let f : ℝ → ℝ := fun s => Real.cosh s * p.1 + Real.sinh s * ξ.1
    let g : ℝ → EuclideanSpace ℝ (Fin D) := fun s => Real.cosh s • p.2 + Real.sinh s • ξ.2
    let γE : ℝ → EuclideanSpace ℝ (Fin D) := fun s => (1 + f s)⁻¹ • g s
    let γE' : ℝ → EuclideanSpace ℝ (Fin D) := fun s =>
      (1 + f s)⁻¹ • (Real.sinh s • p.2 + Real.cosh s • ξ.2) +
        (-(Real.sinh s * p.1 + Real.cosh s * ξ.1) / (1 + f s) ^ 2) • g s
    have hf_ge : ∀ s ∈ Set.Icc (0 : ℝ) d, 1 ≤ f s := by
      intro s _
      have h_eq : (f s, g s) = toHyperboloid (geodesic u v (s / d)) := by
        have hgeo := toHyperboloid_geodesic huv (s / d)
        change toHyperboloid (geodesic u v (s / d)) =
          (Real.sinh ((1 - s / d) * d) / Real.sinh d) • p +
            (Real.sinh (s / d * d) / Real.sinh d) • r at hgeo
        rw [hgeo, div_mul_cancel₀ s hd.ne']
        have h1 : Real.sinh ((1 - s / d) * d) =
            Real.sinh d * Real.cosh s - Real.cosh d * Real.sinh s := by
          have := Real.sinh_sub d s
          have heq : (1 - s / d) * d = d - s := by field_simp [hd.ne']
          rw [heq]; exact this
        rw [h1]
        ext1
        · simp only [f, ξ, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
          field_simp [hsd.ne']
          ring
        · simp only [g, ξ, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_sub, smul_smul]
          rw [sub_div, mul_div_cancel_left₀ _ hsd.ne', sub_smul, mul_div_assoc]
          have hc1 : Real.sinh s * (Real.sinh d)⁻¹ = Real.sinh s / Real.sinh d := by
            rw [div_eq_mul_inv]
          have hc2 : Real.sinh s * ((Real.sinh d)⁻¹ * Real.cosh d) =
              Real.cosh d * (Real.sinh s / Real.sinh d) := by
            field_simp [hsd.ne']
          rw [hc1, hc2]
          abel
      have h1 := one_le_toHyperboloid_fst (geodesic u v (s / d))
      rw [← h_eq] at h1
      exact h1
    have hhasDeriv : ∀ s ∈ Set.Icc (0 : ℝ) d, HasDerivWithinAt γE (γE' s) (Set.Icc 0 d) s := by
      intro s hs
      have h1f : 0 < 1 + f s := by linarith [hf_ge s hs]
      have hdf : HasDerivAt f (Real.sinh s * p.1 + Real.cosh s * ξ.1) s :=
        ((Real.hasDerivAt_cosh s).mul_const p.1).add
          ((Real.hasDerivAt_sinh s).mul_const ξ.1)
      have hdg : HasDerivAt g (Real.sinh s • p.2 + Real.cosh s • ξ.2) s :=
        ((Real.hasDerivAt_cosh s).smul_const p.2).add
          ((Real.hasDerivAt_sinh s).smul_const ξ.2)
      have hdinv : HasDerivAt (fun x => (1 + f x)⁻¹)
          (-(Real.sinh s * p.1 + Real.cosh s * ξ.1) / (1 + f s) ^ 2) s :=
        (hdf.const_add (1 : ℝ)).inv h1f.ne'
      exact (hdinv.smul hdg).hasDerivWithinAt
    have hnorm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) d, ‖γE' s‖ ≤ (1 / 2 : ℝ) := by
      intro s hs
      have h1f : 0 < 1 + f s := by linarith [hf_ge s hs]
      set t := f s
      set t' := Real.sinh s * p.1 + Real.cosh s * ξ.1
      set x := g s
      set x' := Real.sinh s • p.2 + Real.cosh s • ξ.2
      have hlor_tx : t ^ 2 - ‖x‖ ^ 2 = 1 := by
        have heq : (t, x) = Real.cosh s • p + Real.sinh s • ξ := Prod.ext rfl rfl
        have h := lorentzInner_lincomb (Real.cosh s) (Real.sinh s) (Real.cosh s) (Real.sinh s)
          hpp hpξ hξξ
        rw [← heq, lorentzInner_self] at h
        linarith [Real.cosh_sq_sub_sinh_sq s]
      have hlor_tx' : t' ^ 2 - ‖x'‖ ^ 2 = -1 := by
        have heq : (t', x') = Real.sinh s • p + Real.cosh s • ξ := Prod.ext rfl rfl
        have h := lorentzInner_lincomb (Real.sinh s) (Real.cosh s) (Real.sinh s) (Real.cosh s)
          hpp hpξ hξξ
        rw [← heq, lorentzInner_self] at h
        linarith [Real.cosh_sq_sub_sinh_sq s]
      have hlor_orth : t * t' - ⟪x, x'⟫ = 0 := by
        have heq1 : (t, x) = Real.cosh s • p + Real.sinh s • ξ := Prod.ext rfl rfl
        have heq2 : (t', x') = Real.sinh s • p + Real.cosh s • ξ := Prod.ext rfl rfl
        have h := lorentzInner_lincomb (Real.cosh s) (Real.sinh s) (Real.sinh s) (Real.cosh s)
          hpp hpξ hξξ
        rw [← heq1, ← heq2] at h
        unfold lorentzInner at h
        linarith
      have hnorm_sq : ‖(1 + t)⁻¹ • x' + (-t' / (1 + t) ^ 2) • x‖ ^ 2 = ((1 + t)⁻¹) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_comm x x']
        simp only [mul_pow, Real.norm_eq_abs, sq_abs]
        have hx2 : ‖x‖ ^ 2 = t ^ 2 - 1 := by linarith
        have hx'2 : ‖x'‖ ^ 2 = t' ^ 2 + 1 := by linarith
        have hxx' : ⟪x, x'⟫ = t * t' := by linarith
        rw [hx2, hx'2, hxx']
        field_simp [h1f.ne']
        ring
      have h1t_ge : 2 ≤ 1 + t := by linarith [hf_ge s hs]
      have hinv_le : (1 + t)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [one_div]
        exact inv_anti₀ two_pos h1t_ge
      have hnorm_eq : ‖(1 + t)⁻¹ • x' + (-t' / (1 + t) ^ 2) • x‖ = (1 + t)⁻¹ := by
        have hnn : 0 ≤ (1 + t)⁻¹ := (inv_pos.mpr h1f).le
        nlinarith [norm_nonneg ((1 + t)⁻¹ • x' + (-t' / (1 + t) ^ 2) • x), hnorm_sq]
      change ‖(1 + t)⁻¹ • x' + (-t' / (1 + t) ^ 2) • x‖ ≤ 1 / 2
      rw [hnorm_eq]
      exact hinv_le
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γE) (f' := γE') (C := (1 / 2 : ℝ))
      hhasDeriv hnorm_deriv (convex_Icc (0 : ℝ) d)
      (Set.left_mem_Icc.mpr hd.le) (Set.right_mem_Icc.mpr hd.le)
    have hγ0 : γE 0 = u.val := by
      have hf0 : f 0 = p.1 := by simp [f]
      have hg0 : g 0 = p.2 := by simp [g]
      have hu := congrArg PoincareBall.val (ofHyperboloid_toHyperboloid u)
      change (1 + f 0)⁻¹ • g 0 = u.val
      rw [hf0, hg0]
      exact hu
    have hγd : γE d = v.val := by
      have hfd : f d = r.1 := by
        simp only [f, ξ, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
        field_simp [hsd.ne']; ring
      have hgd : g d = r.2 := by
        simp only [g, ξ, Prod.snd_sub, Prod.smul_snd, smul_sub, smul_smul]
        have hc : Real.sinh d * (Real.sinh d)⁻¹ = 1 := mul_inv_cancel₀ hsd.ne'
        have hc2 : Real.sinh d * ((Real.sinh d)⁻¹ * Real.cosh d) = Real.cosh d := by
          field_simp [hsd.ne']
        rw [hc, hc2, one_smul]
        abel
      have hv := congrArg PoincareBall.val (ofHyperboloid_toHyperboloid v)
      change (1 + f d)⁻¹ • g d = v.val
      rw [hfd, hgd]
      exact hv
    rw [hγd, hγ0, sub_zero, norm_sub_rev, Real.norm_eq_abs, abs_of_pos hd] at hbound
    linarith

end PoincareBall

/-- **Proposition 1:** For any point `h ∈ 𝔹^D`, there is an isometry
`μ_h` of `(𝔹^D, d_H)` such that `μ_h(h) = O`, and for every `p ∈ 𝔹^D`, `μ_h(p)` can be computed in
`O_D(1)` arithmetic time (`5 * D + 5` operations, independent of `h` and `p`). -/
theorem proposition_translation (D : ℕ) (h : PoincareBall D) :
    ∃ (μ : PoincareBall D ≃ᵢ PoincareBall D)
      (eval : PoincareBall D → Cslib.Algorithms.Lean.TimeM ℕ (PoincareBall D)),
      μ h = PoincareBall.origin ∧
      (∀ p : PoincareBall D, (eval p).ret = μ p ∧ (eval p).time ≤ 5 * D + 5) :=
  ⟨PoincareBall.mobiusToOrigin h, PoincareBall.mobiusToOriginAlgo h,
    PoincareBall.mobiusToOrigin_self h, fun _ => ⟨rfl, le_rfl⟩⟩

end Papers.arxiv_2510_27491

end
