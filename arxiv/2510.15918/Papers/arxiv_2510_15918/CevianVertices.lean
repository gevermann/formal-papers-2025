module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathew Miltonhardy, "The One-Seventh Area
   Triangle in the Complex Plane: Proving the Proportionality Using Features of the Complex
   Number System", arXiv:2510.15918 (v1), https://arxiv.org/abs/2510.15918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FeynmanTriangle
public import Mathlib.Analysis.Convex.Between
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2510_15918.TriangleArea

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edge Division Points and Inner Cevian Vertices

This module formalizes Section 3 and the coordinate table of Section 4 of `arXiv:2510.15918v1`:
the one-third clockwise edge division points `(P, Q, R)`, the simultaneous conjugate-multiplication
equations determining the cevian intersections `(α, β, γ)`, their coordinates in standard position,
and their equivariance under translations and rotations of the complex plane.

## Main declarations

- `Papers.«arxiv-2510.15918».edgePointP`, `Papers.«arxiv-2510.15918».edgePointQ`,
  `Papers.«arxiv-2510.15918».edgePointR`: points one-third along the opposite edges in a
  clockwise orientation.
- `Papers.«arxiv-2510.15918».innerVertexAlpha`, `Papers.«arxiv-2510.15918».innerVertexBeta`,
  `Papers.«arxiv-2510.15918».innerVertexGamma`: vertices of the inner cevian triangle.
- `Papers.«arxiv-2510.15918».alpha_solve_u_v`, `Papers.«arxiv-2510.15918».beta_solve_u_v`,
  `Papers.«arxiv-2510.15918».gamma_solve_u_v`: determination of `(α, β, γ)` from the
  simultaneous cevian equations via complex conjugation and imaginary parts.
- `Papers.«arxiv-2510.15918».innerVertexAlpha_standard`,
  `Papers.«arxiv-2510.15918».innerVertexBeta_standard`,
  `Papers.«arxiv-2510.15918».innerVertexGamma_standard`: explicit complex coordinates in
  standard position.

## Source correspondence

- `main.tex:132-154` (Subsection 3.1): edge division points `P`, `Q`, `R`.
- `main.tex:161-204` (`eqn:findingAlpha`, Subsubsection 3.2.1): determination of `α = (3/7) P`.
- `main.tex:205-250` (`eqn:findingBeta`, Subsubsection 3.2.2): determination of
  `β = q + (3/7)(Q - q)`.
- `main.tex:251-295` (`eqn:findingGamma`, Subsubsection 3.2.3): determination of `γ = (6/7) P`.
- `main.tex:300-304` (Section 4): coordinate summary of `(p, q, r)`, `(P, Q, R)`, `(α, β, γ)`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2510_15918

open Complex Real

/-- Point one-third along the edge from `r` to `q` (`main.tex:135`). -/
@[expose] noncomputable def edgePointP (q r : ℂ) : ℂ :=
  r + (1 / 3 : ℝ) • (q - r)

theorem edgePointP_def (q r : ℂ) : edgePointP q r = r + (1 / 3 : ℝ) • (q - r) := rfl

/-- Point one-third along the edge from `p` to `r` (`main.tex:143`). -/
@[expose] noncomputable def edgePointQ (p r : ℂ) : ℂ :=
  p + (1 / 3 : ℝ) • (r - p)

theorem edgePointQ_def (p r : ℂ) : edgePointQ p r = p + (1 / 3 : ℝ) • (r - p) := rfl

/-- Point two-thirds along the edge from `p` to `q`, i.e. one-third from `q` to `p`
(`main.tex:151`). -/
@[expose] noncomputable def edgePointR (p q : ℂ) : ℂ :=
  p + (2 / 3 : ℝ) • (q - p)

theorem edgePointR_def (p q : ℂ) : edgePointR p q = p + (2 / 3 : ℝ) • (q - p) := rfl

/-- Equivalent clockwise characterization `R = q + (1 / 3) • (p - q)`. -/
theorem edgePointR_eq_q_add_third (p q : ℂ) :
    edgePointR p q = q + (1 / 3 : ℝ) • (p - q) := by
  rw [edgePointR_def, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- Standard-position coordinates of `P` for `q = b` and `r = x + i y` (`main.tex:137`). -/
theorem edgePointP_standard (b x y : ℝ) :
    edgePointP (b : ℂ) ((x : ℂ) + (y : ℂ) * I) =
      (((2 / 3 : ℝ) * x + (1 / 3 : ℝ) * b : ℝ) : ℂ) + (((2 / 3 : ℝ) * y : ℝ) : ℂ) * I := by
  rw [edgePointP_def, Complex.real_smul]
  push_cast
  ring

/-- Standard-position coordinates of `Q` for `p = 0` and `r = x + i y` (`main.tex:145`). -/
theorem edgePointQ_standard (x y : ℝ) :
    edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) =
      (((1 / 3 : ℝ) * x : ℝ) : ℂ) + (((1 / 3 : ℝ) * y : ℝ) : ℂ) * I := by
  rw [edgePointQ_def, Complex.real_smul]
  push_cast
  ring

/-- Standard-position coordinates of `R` for `p = 0` and `q = b` (`main.tex:153`). -/
theorem edgePointR_standard (b : ℝ) :
    edgePointR 0 (b : ℂ) = (((2 / 3 : ℝ) * b : ℝ) : ℂ) := by
  rw [edgePointR_def, Complex.real_smul]
  push_cast
  ring

/-- Inner vertex `α = p + (3 / 7) • (P - p)` (`main.tex:203`). -/
@[expose] noncomputable def innerVertexAlpha (p q r : ℂ) : ℂ :=
  p + (3 / 7 : ℝ) • (edgePointP q r - p)

theorem innerVertexAlpha_def (p q r : ℂ) :
    innerVertexAlpha p q r = p + (3 / 7 : ℝ) • (edgePointP q r - p) := rfl

/-- Inner vertex `β = q + (3 / 7) • (Q - q)` (`main.tex:249`). -/
@[expose] noncomputable def innerVertexBeta (p q r : ℂ) : ℂ :=
  q + (3 / 7 : ℝ) • (edgePointQ p r - q)

theorem innerVertexBeta_def (p q r : ℂ) :
    innerVertexBeta p q r = q + (3 / 7 : ℝ) • (edgePointQ p r - q) := rfl

/-- Inner vertex `γ = p + (6 / 7) • (P - p)` (`main.tex:294`). -/
@[expose] noncomputable def innerVertexGamma (p q r : ℂ) : ℂ :=
  p + (6 / 7 : ℝ) • (edgePointP q r - p)

theorem innerVertexGamma_def (p q r : ℂ) :
    innerVertexGamma p q r = p + (6 / 7 : ℝ) • (edgePointP q r - p) := rfl

/-- `α` also lies on the cevian from `q` to `Q` at parameter `v = 6 / 7`. -/
theorem innerVertexAlpha_eq_q_cevian (p q r : ℂ) :
    innerVertexAlpha p q r = q + (6 / 7 : ℝ) • (edgePointQ p r - q) := by
  rw [innerVertexAlpha_def, edgePointP_def, edgePointQ_def]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- `β` also lies on the cevian from `r` to `R` at parameter `v = 6 / 7`. -/
theorem innerVertexBeta_eq_r_cevian (p q r : ℂ) :
    innerVertexBeta p q r = r + (6 / 7 : ℝ) • (edgePointR p q - r) := by
  rw [innerVertexBeta_def, edgePointQ_def, edgePointR_def]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- `γ` also lies on the cevian from `r` to `R` at parameter `v = 3 / 7`. -/
theorem innerVertexGamma_eq_r_cevian (p q r : ℂ) :
    innerVertexGamma p q r = r + (3 / 7 : ℝ) • (edgePointR p q - r) := by
  rw [innerVertexGamma_def, edgePointP_def, edgePointR_def]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Conjugate-multiplication identity `eqn:findingAlpha` (`main.tex:175`). -/
theorem alpha_conjugate_eq {q r α : ℂ} {u v : ℝ}
    (h1 : α = u • edgePointP q r) (h2 : α = q + v • (edgePointQ 0 r - q)) :
    (u : ℂ) * edgePointP q r * starRingEnd ℂ (edgePointQ 0 r - q) =
      q * starRingEnd ℂ (edgePointQ 0 r - q) +
        (v : ℂ) * (edgePointQ 0 r - q) * starRingEnd ℂ (edgePointQ 0 r - q) := by
  have heq : (u : ℂ) * edgePointP q r = q + (v : ℂ) * (edgePointQ 0 r - q) := by
    rw [← Complex.real_smul, ← h1, h2, Complex.real_smul]
  calc
    (u : ℂ) * edgePointP q r * starRingEnd ℂ (edgePointQ 0 r - q)
      = (q + (v : ℂ) * (edgePointQ 0 r - q)) * starRingEnd ℂ (edgePointQ 0 r - q) := by rw [heq]
    _ = q * starRingEnd ℂ (edgePointQ 0 r - q) +
          (v : ℂ) * (edgePointQ 0 r - q) * starRingEnd ℂ (edgePointQ 0 r - q) := by ring

/-- Real and imaginary parts of the left-hand side of `eqn:findingAlpha` (`main.tex:181-185`). -/
theorem alpha_lhs_re_im (b x y u : ℝ) :
    let q : ℂ := (b : ℂ)
    let r : ℂ := (x : ℂ) + (y : ℂ) * I
    ((u : ℂ) * edgePointP q r * starRingEnd ℂ (edgePointQ 0 r - q)).re =
        u * (((2 / 3 : ℝ) * x + (1 / 3 : ℝ) * b) * ((1 / 3 : ℝ) * x - b) + (2 / 9 : ℝ) * y ^ 2) ∧
      ((u : ℂ) * edgePointP q r * starRingEnd ℂ (edgePointQ 0 r - q)).im =
        -(7 / 9 : ℝ) * u * b * y := by
  dsimp only
  rw [edgePointP_standard, edgePointQ_standard]
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> ring

/-- Real and imaginary parts of the right-hand side of `eqn:findingAlpha` (`main.tex:189-192`). -/
theorem alpha_rhs_re_im (b x y v : ℝ) :
    let q : ℂ := (b : ℂ)
    let r : ℂ := (x : ℂ) + (y : ℂ) * I
    (q * starRingEnd ℂ (edgePointQ 0 r - q) +
        (v : ℂ) * (edgePointQ 0 r - q) * starRingEnd ℂ (edgePointQ 0 r - q)).re =
        b * ((1 / 3 : ℝ) * x - b) + v * ‖edgePointQ 0 r - q‖ ^ 2 ∧
      (q * starRingEnd ℂ (edgePointQ 0 r - q) +
        (v : ℂ) * (edgePointQ 0 r - q) * starRingEnd ℂ (edgePointQ 0 r - q)).im =
        -(1 / 3 : ℝ) * b * y := by
  dsimp only
  have hv_term :
      (v : ℂ) * (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) *
        starRingEnd ℂ (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) =
      ((v * ‖edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hv_term]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  rw [edgePointQ_standard]
  simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Solving `eqn:findingAlpha` for `u = 3 / 7` (and `v = 6 / 7`) when `b ≠ 0` and `y ≠ 0`
(`main.tex:196-203`). -/
theorem alpha_solve_u_v {b x y u v : ℝ} {α : ℂ} (hb : b ≠ 0) (hy : y ≠ 0)
    (h1 : α = u • edgePointP (b : ℂ) ((x : ℂ) + (y : ℂ) * I))
    (h2 : α = (b : ℂ) + v • (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ))) :
    u = 3 / 7 ∧ v = 6 / 7 ∧ α = innerVertexAlpha 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
  have hconj := alpha_conjugate_eq h1 h2
  have him :
      ((u : ℂ) * edgePointP (b : ℂ) ((x : ℂ) + (y : ℂ) * I) *
        starRingEnd ℂ (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ))).im =
      ((b : ℂ) * starRingEnd ℂ (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) +
        (v : ℂ) * (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) *
          starRingEnd ℂ (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ))).im :=
    congrArg Complex.im hconj
  rw [(alpha_lhs_re_im b x y u).2, (alpha_rhs_re_im b x y v).2] at him
  have hu : u = 3 / 7 := by
    have hprod : (7 * u - 3) * (b * y) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h7 | hby
    · linarith
    · exact absurd hby (mul_ne_zero hb hy)
  have hα : α = innerVertexAlpha 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
    rw [h1, hu, innerVertexAlpha_def]
    simp
  have hv : v = 6 / 7 := by
    have hα2 : (b : ℂ) + (6 / 7 : ℝ) • (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) =
        (b : ℂ) + v • (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) := by
      rw [← innerVertexAlpha_eq_q_cevian, ← hα, h2]
    have hv_smul : v • (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) =
        (6 / 7 : ℝ) • (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) :=
      (add_left_cancel hα2).symm
    have hdiff : ((v - 6 / 7 : ℝ) : ℂ) *
        (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) = 0 := by
      rw [← Complex.real_smul, sub_smul, hv_smul, sub_self]
    have him2 := congrArg Complex.im hdiff
    rw [edgePointQ_standard] at him2
    have him3 : v - 6 / 7 = 0 ∨ y = 0 := by
      simpa [Complex.mul_im] using him2
    rcases him3 with hv0 | hy0
    · linarith
    · exact absurd hy0 hy
  exact ⟨hu, hv, hα⟩

/-- Conjugate-multiplication identity `eqn:findingBeta` (`main.tex:219`). -/
theorem beta_conjugate_eq {b : ℝ} {r β : ℂ} {u v : ℝ}
    (h1 : β = (b : ℂ) + u • (edgePointQ 0 r - (b : ℂ)))
    (h2 : β = r + v • (edgePointR 0 (b : ℂ) - r)) :
    (b : ℂ) * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) +
        (u : ℂ) * (edgePointQ 0 r - (b : ℂ)) * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) =
      r * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) +
        (v : ℂ) * (edgePointR 0 (b : ℂ) - r) * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) := by
  have heq : (b : ℂ) + (u : ℂ) * (edgePointQ 0 r - (b : ℂ)) =
      r + (v : ℂ) * (edgePointR 0 (b : ℂ) - r) := by
    rw [← Complex.real_smul, ← h1, h2, Complex.real_smul]
  calc
    (b : ℂ) * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) +
        (u : ℂ) * (edgePointQ 0 r - (b : ℂ)) * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r)
      = ((b : ℂ) + (u : ℂ) * (edgePointQ 0 r - (b : ℂ))) *
          starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) := by ring
    _ = (r + (v : ℂ) * (edgePointR 0 (b : ℂ) - r)) *
          starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) := by rw [heq]
    _ = r * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) +
          (v : ℂ) * (edgePointR 0 (b : ℂ) - r) * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) := by ring

/-- Imaginary parts of the left- and right-hand sides of `eqn:findingBeta` (`main.tex:225-237`). -/
theorem beta_lhs_rhs_im (b x y u v : ℝ) :
    let q : ℂ := (b : ℂ)
    let r : ℂ := (x : ℂ) + (y : ℂ) * I
    (q * starRingEnd ℂ (edgePointR 0 q - r) +
        (u : ℂ) * (edgePointQ 0 r - q) * starRingEnd ℂ (edgePointR 0 q - r)).im =
        b * y + u * (-(7 / 9 : ℝ) * b * y) ∧
      (r * starRingEnd ℂ (edgePointR 0 q - r) +
        (v : ℂ) * (edgePointR 0 q - r) * starRingEnd ℂ (edgePointR 0 q - r)).im =
        (2 / 3 : ℝ) * b * y := by
  dsimp only
  have hv_term :
      (v : ℂ) * (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) *
        starRingEnd ℂ (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) =
      ((v * ‖edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hv_term]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [edgePointQ_standard, edgePointR_standard]
  simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp [Complex.mul_re, Complex.mul_im]
  constructor <;> ring

/-- Solving `eqn:findingBeta` for `u = 3 / 7` (and `v = 6 / 7`) when `b ≠ 0` and `y ≠ 0`
(`main.tex:241-249`). -/
theorem beta_solve_u_v {b x y u v : ℝ} {β : ℂ} (hb : b ≠ 0) (hy : y ≠ 0)
    (h1 : β = (b : ℂ) + u • (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)))
    (h2 : β = ((x : ℂ) + (y : ℂ) * I) + v • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I))) :
    u = 3 / 7 ∧ v = 6 / 7 ∧ β = innerVertexBeta 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
  have hconj := beta_conjugate_eq h1 h2
  have him := congrArg Complex.im hconj
  rw [(beta_lhs_rhs_im b x y u v).1, (beta_lhs_rhs_im b x y u v).2] at him
  have hu : u = 3 / 7 := by
    have hprod : (7 * u - 3) * (b * y) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h7 | hby
    · linarith
    · exact absurd hby (mul_ne_zero hb hy)
  have hβ : β = innerVertexBeta 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
    rw [h1, hu, innerVertexBeta_def]
  have hv : v = 6 / 7 := by
    have hβ2 : ((x : ℂ) + (y : ℂ) * I) +
        (6 / 7 : ℝ) • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) =
        ((x : ℂ) + (y : ℂ) * I) +
        v • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) := by
      rw [← innerVertexBeta_eq_r_cevian, ← hβ, h2]
    have hv_smul : v • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) =
        (6 / 7 : ℝ) • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) :=
      (add_left_cancel hβ2).symm
    have hdiff : ((v - 6 / 7 : ℝ) : ℂ) *
        (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) = 0 := by
      rw [← Complex.real_smul, sub_smul, hv_smul, sub_self]
    have him2 := congrArg Complex.im hdiff
    rw [edgePointR_standard] at him2
    have him3 : v - 6 / 7 = 0 ∨ y = 0 := by
      simpa [Complex.mul_im] using him2
    rcases him3 with hv0 | hy0
    · linarith
    · exact absurd hy0 hy
  exact ⟨hu, hv, hβ⟩

/-- Conjugate-multiplication identity `eqn:findingGamma` (`main.tex:265`). -/
theorem gamma_conjugate_eq {b : ℝ} {r γ : ℂ} {u v : ℝ}
    (h1 : γ = u • edgePointP (b : ℂ) r)
    (h2 : γ = r + v • (edgePointR 0 (b : ℂ) - r)) :
    (u : ℂ) * edgePointP (b : ℂ) r * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) =
      r * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) +
        (v : ℂ) * (edgePointR 0 (b : ℂ) - r) * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) := by
  have heq : (u : ℂ) * edgePointP (b : ℂ) r = r + (v : ℂ) * (edgePointR 0 (b : ℂ) - r) := by
    rw [← Complex.real_smul, ← h1, h2, Complex.real_smul]
  calc
    (u : ℂ) * edgePointP (b : ℂ) r * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r)
      = (r + (v : ℂ) * (edgePointR 0 (b : ℂ) - r)) *
          starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) := by rw [heq]
    _ = r * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) +
          (v : ℂ) * (edgePointR 0 (b : ℂ) - r) * starRingEnd ℂ (edgePointR 0 (b : ℂ) - r) := by ring

/-- Imaginary parts of the left- and right-hand sides of `eqn:findingGamma` (`main.tex:271-283`). -/
theorem gamma_lhs_rhs_im (b x y u v : ℝ) :
    let q : ℂ := (b : ℂ)
    let r : ℂ := (x : ℂ) + (y : ℂ) * I
    ((u : ℂ) * edgePointP q r * starRingEnd ℂ (edgePointR 0 q - r)).im =
        (7 / 9 : ℝ) * u * b * y ∧
      (r * starRingEnd ℂ (edgePointR 0 q - r) +
        (v : ℂ) * (edgePointR 0 q - r) * starRingEnd ℂ (edgePointR 0 q - r)).im =
        (2 / 3 : ℝ) * b * y := by
  dsimp only
  have hv_term :
      (v : ℂ) * (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) *
        starRingEnd ℂ (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) =
      ((v * ‖edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hv_term]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [edgePointP_standard, edgePointR_standard]
  simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp [Complex.mul_re, Complex.mul_im]
  constructor <;> ring

/-- Solving `eqn:findingGamma` for `u = 6 / 7` (and `v = 3 / 7`) when `b ≠ 0` and `y ≠ 0`
(`main.tex:287-294`). -/
theorem gamma_solve_u_v {b x y u v : ℝ} {γ : ℂ} (hb : b ≠ 0) (hy : y ≠ 0)
    (h1 : γ = u • edgePointP (b : ℂ) ((x : ℂ) + (y : ℂ) * I))
    (h2 : γ = ((x : ℂ) + (y : ℂ) * I) + v • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I))) :
    u = 6 / 7 ∧ v = 3 / 7 ∧ γ = innerVertexGamma 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
  have hconj := gamma_conjugate_eq h1 h2
  have him := congrArg Complex.im hconj
  rw [(gamma_lhs_rhs_im b x y u v).1, (gamma_lhs_rhs_im b x y u v).2] at him
  have hu : u = 6 / 7 := by
    have hprod : (7 * u - 6) * (b * y) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h7 | hby
    · linarith
    · exact absurd hby (mul_ne_zero hb hy)
  have hγ : γ = innerVertexGamma 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
    rw [h1, hu, innerVertexGamma_def]
    simp
  have hv : v = 3 / 7 := by
    have hγ2 : ((x : ℂ) + (y : ℂ) * I) +
        (3 / 7 : ℝ) • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) =
        ((x : ℂ) + (y : ℂ) * I) +
        v • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) := by
      rw [← innerVertexGamma_eq_r_cevian, ← hγ, h2]
    have hv_smul : v • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) =
        (3 / 7 : ℝ) • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) :=
      (add_left_cancel hγ2).symm
    have hdiff : ((v - 3 / 7 : ℝ) : ℂ) *
        (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I)) = 0 := by
      rw [← Complex.real_smul, sub_smul, hv_smul, sub_self]
    have him2 := congrArg Complex.im hdiff
    rw [edgePointR_standard] at him2
    have him3 : v - 3 / 7 = 0 ∨ y = 0 := by
      simpa [Complex.mul_im] using him2
    rcases him3 with hv0 | hy0
    · linarith
    · exact absurd hy0 hy
  exact ⟨hu, hv, hγ⟩

/-- Standard-position coordinates of `α` (`main.tex:301`). -/
theorem innerVertexAlpha_standard (b x y : ℝ) :
    innerVertexAlpha 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) =
      (((2 / 7 : ℝ) * x + (1 / 7 : ℝ) * b : ℝ) : ℂ) + (((2 / 7 : ℝ) * y : ℝ) : ℂ) * I := by
  rw [innerVertexAlpha_def, edgePointP_standard, Complex.real_smul]
  push_cast
  ring

/-- Standard-position coordinates of `β` (`main.tex:302`). -/
theorem innerVertexBeta_standard (b x y : ℝ) :
    innerVertexBeta 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) =
      (((1 / 7 : ℝ) * x + (4 / 7 : ℝ) * b : ℝ) : ℂ) + (((1 / 7 : ℝ) * y : ℝ) : ℂ) * I := by
  rw [innerVertexBeta_def, edgePointQ_standard, Complex.real_smul]
  push_cast
  ring

/-- Standard-position coordinates of `γ` (`main.tex:303`). -/
theorem innerVertexGamma_standard (b x y : ℝ) :
    innerVertexGamma 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) =
      (((4 / 7 : ℝ) * x + (2 / 7 : ℝ) * b : ℝ) : ℂ) + (((4 / 7 : ℝ) * y : ℝ) : ℂ) * I := by
  rw [innerVertexGamma_def, edgePointP_standard, Complex.real_smul]
  push_cast
  ring

/-- Equivariance of `innerVertexAlpha` under complex similarity maps `z ↦ u * (z + w)`. -/
theorem innerVertexAlpha_rigidMotion (u w p q r : ℂ) :
    innerVertexAlpha (u * (p + w)) (u * (q + w)) (u * (r + w)) =
      u * (innerVertexAlpha p q r + w) := by
  rw [innerVertexAlpha_def, innerVertexAlpha_def, edgePointP_def, edgePointP_def]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Equivariance of `innerVertexBeta` under complex similarity maps `z ↦ u * (z + w)`. -/
theorem innerVertexBeta_rigidMotion (u w p q r : ℂ) :
    innerVertexBeta (u * (p + w)) (u * (q + w)) (u * (r + w)) =
      u * (innerVertexBeta p q r + w) := by
  rw [innerVertexBeta_def, innerVertexBeta_def, edgePointQ_def, edgePointQ_def]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Equivariance of `innerVertexGamma` under complex similarity maps `z ↦ u * (z + w)`. -/
theorem innerVertexGamma_rigidMotion (u w p q r : ℂ) :
    innerVertexGamma (u * (p + w)) (u * (q + w)) (u * (r + w)) =
      u * (innerVertexGamma p q r + w) := by
  rw [innerVertexGamma_def, innerVertexGamma_def, edgePointP_def, edgePointP_def]
  simp only [Complex.real_smul]
  push_cast
  ring

/-! ### `AffineMap.lineMap` and `affineSegment` Bridges -/

/-- `edgePointP q r` as an affine combination `AffineMap.lineMap r q (1 / 3)`. -/
theorem edgePointP_eq_lineMap (q r : ℂ) :
    edgePointP q r = AffineMap.lineMap r q (1 / 3 : ℝ) := by
  rw [edgePointP_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- `edgePointQ p r` as an affine combination `AffineMap.lineMap p r (1 / 3)`. -/
theorem edgePointQ_eq_lineMap (p r : ℂ) :
    edgePointQ p r = AffineMap.lineMap p r (1 / 3 : ℝ) := by
  rw [edgePointQ_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- `edgePointR p q` as an affine combination `AffineMap.lineMap p q (2 / 3)`. -/
theorem edgePointR_eq_lineMap (p q : ℂ) :
    edgePointR p q = AffineMap.lineMap p q (2 / 3 : ℝ) := by
  rw [edgePointR_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- Symmetric `AffineMap.lineMap` form of `edgePointR p q` measured from `q` to `p`. -/
theorem edgePointR_eq_lineMap_symm (p q : ℂ) :
    edgePointR p q = AffineMap.lineMap q p (1 / 3 : ℝ) := by
  rw [edgePointR_eq_q_add_third, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- `edgePointP q r` lies on the closed affine segment from `r` to `q`. -/
theorem edgePointP_mem_segment (q r : ℂ) : edgePointP q r ∈ affineSegment ℝ r q := by
  rw [edgePointP_eq_lineMap]
  exact Set.mem_image_of_mem _ (by norm_num)

/-- `edgePointQ p r` lies on the closed affine segment from `p` to `r`. -/
theorem edgePointQ_mem_segment (p r : ℂ) : edgePointQ p r ∈ affineSegment ℝ p r := by
  rw [edgePointQ_eq_lineMap]
  exact Set.mem_image_of_mem _ (by norm_num)

/-- `edgePointR p q` lies on the closed affine segment from `p` to `q`. -/
theorem edgePointR_mem_segment (p q : ℂ) : edgePointR p q ∈ affineSegment ℝ p q := by
  rw [edgePointR_eq_lineMap]
  exact Set.mem_image_of_mem _ (by norm_num)

/-! ### Bridge to `Affine.Triangle.clockwiseThirdPoint` and `Affine.Triangle.feynmanVertex` -/

/-- Index `0` of `Affine.Triangle.clockwiseThirdPoint` agrees with `edgePointP`. -/
theorem clockwiseThirdPoint_zero_eq_edgePointP (t : Affine.Triangle ℝ ℂ) :
    t.clockwiseThirdPoint 0 = edgePointP (t.points 1) (t.points 2) := by
  rw [Affine.Triangle.clockwiseThirdPoint_def, edgePointP_eq_lineMap]
  rfl

/-- Index `1` of `Affine.Triangle.clockwiseThirdPoint` agrees with `edgePointQ`. -/
theorem clockwiseThirdPoint_one_eq_edgePointQ (t : Affine.Triangle ℝ ℂ) :
    t.clockwiseThirdPoint 1 = edgePointQ (t.points 0) (t.points 2) := by
  rw [Affine.Triangle.clockwiseThirdPoint_def, edgePointQ_eq_lineMap]
  rfl

/-- Index `2` of `Affine.Triangle.clockwiseThirdPoint` agrees with `edgePointR`. -/
theorem clockwiseThirdPoint_two_eq_edgePointR (t : Affine.Triangle ℝ ℂ) :
    t.clockwiseThirdPoint 2 = edgePointR (t.points 0) (t.points 1) := by
  rw [Affine.Triangle.clockwiseThirdPoint_def, edgePointR_eq_lineMap_symm]
  rfl

/-- Index `0` of `Affine.Triangle.feynmanVertex` agrees with `innerVertexAlpha`. -/
theorem feynmanVertex_zero_eq_alpha (t : Affine.Triangle ℝ ℂ) :
    t.feynmanVertex 0 = innerVertexAlpha (t.points 0) (t.points 1) (t.points 2) := by
  rw [Affine.Triangle.feynmanVertex_def, clockwiseThirdPoint_zero_eq_edgePointP,
    innerVertexAlpha_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- Index `1` of `Affine.Triangle.feynmanVertex` agrees with `innerVertexBeta`. -/
theorem feynmanVertex_one_eq_beta (t : Affine.Triangle ℝ ℂ) :
    t.feynmanVertex 1 = innerVertexBeta (t.points 0) (t.points 1) (t.points 2) := by
  rw [Affine.Triangle.feynmanVertex_def, clockwiseThirdPoint_one_eq_edgePointQ,
    innerVertexBeta_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- Index `2` of `Affine.Triangle.feynmanVertex` agrees with `innerVertexGamma`. -/
theorem feynmanVertex_two_eq_gamma (t : Affine.Triangle ℝ ℂ) :
    t.feynmanVertex 2 = innerVertexGamma (t.points 0) (t.points 1) (t.points 2) := by
  rw [Affine.Triangle.feynmanVertex_def, clockwiseThirdPoint_two_eq_edgePointR,
    innerVertexGamma_eq_r_cevian, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-! ### Bidirectional Standard-Position Simultaneous Cevian Solutions -/

/-- Exact bidirectional characterization of `(u, v, α)` in standard position
(`main.tex:196-203`). -/
theorem alpha_solve_u_v_iff {b x y u v : ℝ} {α : ℂ} (hb : b ≠ 0) (hy : y ≠ 0) :
    (α = u • edgePointP (b : ℂ) ((x : ℂ) + (y : ℂ) * I) ∧
        α = (b : ℂ) + v • (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ))) ↔
      (u = 3 / 7 ∧ v = 6 / 7 ∧ α = innerVertexAlpha 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I)) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ alpha_solve_u_v hb hy h1 h2, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  refine ⟨?_, innerVertexAlpha_eq_q_cevian _ _ _⟩
  rw [innerVertexAlpha_def]
  simp

/-- Exact bidirectional characterization of `(u, v, β)` in standard position
(`main.tex:241-249`). -/
theorem beta_solve_u_v_iff {b x y u v : ℝ} {β : ℂ} (hb : b ≠ 0) (hy : y ≠ 0) :
    (β = (b : ℂ) + u • (edgePointQ 0 ((x : ℂ) + (y : ℂ) * I) - (b : ℂ)) ∧
        β = ((x : ℂ) + (y : ℂ) * I) +
          v • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I))) ↔
      (u = 3 / 7 ∧ v = 6 / 7 ∧ β = innerVertexBeta 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I)) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ beta_solve_u_v hb hy h1 h2, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact ⟨innerVertexBeta_def _ _ _, innerVertexBeta_eq_r_cevian _ _ _⟩

/-- Exact bidirectional characterization of `(u, v, γ)` in standard position
(`main.tex:287-294`). -/
theorem gamma_solve_u_v_iff {b x y u v : ℝ} {γ : ℂ} (hb : b ≠ 0) (hy : y ≠ 0) :
    (γ = u • edgePointP (b : ℂ) ((x : ℂ) + (y : ℂ) * I) ∧
        γ = ((x : ℂ) + (y : ℂ) * I) +
          v • (edgePointR 0 (b : ℂ) - ((x : ℂ) + (y : ℂ) * I))) ↔
      (u = 6 / 7 ∧ v = 3 / 7 ∧ γ = innerVertexGamma 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I)) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ gamma_solve_u_v hb hy h1 h2, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  refine ⟨?_, innerVertexGamma_eq_r_cevian _ _ _⟩
  rw [innerVertexGamma_def]
  simp

/-! ### General-Position Cevian Intersection Characterizations and Segment Membership -/

/-- Exact bidirectional characterization of the cevian intersection `α = innerVertexAlpha p q r`
for any three non-collinear vertices `p, q, r : ℂ`. -/
theorem alpha_cevian_eq_iff {p q r α : ℂ} {u v : ℝ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    (α = p + u • (edgePointP q r - p) ∧ α = q + v • (edgePointQ p r - q)) ↔
      (u = 3 / 7 ∧ v = 6 / 7 ∧ α = innerVertexAlpha p q r) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    let t : Affine.Triangle ℝ ℂ := ⟨![p, q, r], hind⟩
    have h1' : α = AffineMap.lineMap (t.points 0) (t.clockwiseThirdPoint 0) u := by
      rw [clockwiseThirdPoint_zero_eq_edgePointP, AffineMap.lineMap_apply, vsub_eq_sub,
        vadd_eq_add, add_comm]
      exact h1
    have h2' : α = AffineMap.lineMap (t.points 1) (t.clockwiseThirdPoint 1) v := by
      rw [clockwiseThirdPoint_one_eq_edgePointQ, AffineMap.lineMap_apply, vsub_eq_sub,
        vadd_eq_add, add_comm]
      exact h2
    obtain ⟨hu, hv, hα⟩ := t.feynmanVertex_unique 0 h1' h2'
    rw [feynmanVertex_zero_eq_alpha] at hα
    exact ⟨hu, hv, hα⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨innerVertexAlpha_def p q r, innerVertexAlpha_eq_q_cevian p q r⟩

/-- Exact bidirectional characterization of the cevian intersection `β = innerVertexBeta p q r`
for any three non-collinear vertices `p, q, r : ℂ`. -/
theorem beta_cevian_eq_iff {p q r β : ℂ} {u v : ℝ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    (β = q + u • (edgePointQ p r - q) ∧ β = r + v • (edgePointR p q - r)) ↔
      (u = 3 / 7 ∧ v = 6 / 7 ∧ β = innerVertexBeta p q r) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    let t : Affine.Triangle ℝ ℂ := ⟨![p, q, r], hind⟩
    have h1' : β = AffineMap.lineMap (t.points 1) (t.clockwiseThirdPoint 1) u := by
      rw [clockwiseThirdPoint_one_eq_edgePointQ, AffineMap.lineMap_apply, vsub_eq_sub,
        vadd_eq_add, add_comm]
      exact h1
    have h2' : β = AffineMap.lineMap (t.points (1 + 1)) (t.clockwiseThirdPoint (1 + 1)) v := by
      have hi : (1 + 1 : Fin 3) = 2 := by decide
      rw [hi, clockwiseThirdPoint_two_eq_edgePointR, AffineMap.lineMap_apply, vsub_eq_sub,
        vadd_eq_add, add_comm]
      exact h2
    obtain ⟨hu, hv, hβ⟩ := t.feynmanVertex_unique 1 h1' h2'
    rw [feynmanVertex_one_eq_beta] at hβ
    exact ⟨hu, hv, hβ⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨innerVertexBeta_def p q r, innerVertexBeta_eq_r_cevian p q r⟩

/-- Exact bidirectional characterization of the cevian intersection `γ = innerVertexGamma p q r`
for any three non-collinear vertices `p, q, r : ℂ`. -/
theorem gamma_cevian_eq_iff {p q r γ : ℂ} {u v : ℝ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    (γ = p + u • (edgePointP q r - p) ∧ γ = r + v • (edgePointR p q - r)) ↔
      (u = 6 / 7 ∧ v = 3 / 7 ∧ γ = innerVertexGamma p q r) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    let t : Affine.Triangle ℝ ℂ := ⟨![p, q, r], hind⟩
    have h2' : γ = AffineMap.lineMap (t.points 2) (t.clockwiseThirdPoint 2) v := by
      rw [clockwiseThirdPoint_two_eq_edgePointR, AffineMap.lineMap_apply, vsub_eq_sub,
        vadd_eq_add, add_comm]
      exact h2
    have h1' : γ = AffineMap.lineMap (t.points (2 + 1)) (t.clockwiseThirdPoint (2 + 1)) u := by
      have hi : (2 + 1 : Fin 3) = 0 := by decide
      rw [hi, clockwiseThirdPoint_zero_eq_edgePointP, AffineMap.lineMap_apply, vsub_eq_sub,
        vadd_eq_add, add_comm]
      exact h1
    obtain ⟨hv, hu, hγ⟩ := t.feynmanVertex_unique 2 h2' h1'
    rw [feynmanVertex_two_eq_gamma] at hγ
    exact ⟨hu, hv, hγ⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨innerVertexGamma_def p q r, innerVertexGamma_eq_r_cevian p q r⟩

/-- `innerVertexAlpha p q r` lies on the closed cevian segment from `p` to `edgePointP q r`. -/
theorem innerVertexAlpha_mem_segment_pP (p q r : ℂ) :
    innerVertexAlpha p q r ∈ affineSegment ℝ p (edgePointP q r) := by
  refine ⟨3 / 7, by norm_num, ?_⟩
  rw [innerVertexAlpha_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- `innerVertexAlpha p q r` lies on the closed cevian segment from `q` to `edgePointQ p r`. -/
theorem innerVertexAlpha_mem_segment_qQ (p q r : ℂ) :
    innerVertexAlpha p q r ∈ affineSegment ℝ q (edgePointQ p r) := by
  refine ⟨6 / 7, by norm_num, ?_⟩
  rw [innerVertexAlpha_eq_q_cevian, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- `innerVertexBeta p q r` lies on the closed cevian segment from `q` to `edgePointQ p r`. -/
theorem innerVertexBeta_mem_segment_qQ (p q r : ℂ) :
    innerVertexBeta p q r ∈ affineSegment ℝ q (edgePointQ p r) := by
  refine ⟨3 / 7, by norm_num, ?_⟩
  rw [innerVertexBeta_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- `innerVertexBeta p q r` lies on the closed cevian segment from `r` to `edgePointR p q`. -/
theorem innerVertexBeta_mem_segment_rR (p q r : ℂ) :
    innerVertexBeta p q r ∈ affineSegment ℝ r (edgePointR p q) := by
  refine ⟨6 / 7, by norm_num, ?_⟩
  rw [innerVertexBeta_eq_r_cevian, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- `innerVertexGamma p q r` lies on the closed cevian segment from `p` to `edgePointP q r`. -/
theorem innerVertexGamma_mem_segment_pP (p q r : ℂ) :
    innerVertexGamma p q r ∈ affineSegment ℝ p (edgePointP q r) := by
  refine ⟨6 / 7, by norm_num, ?_⟩
  rw [innerVertexGamma_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- `innerVertexGamma p q r` lies on the closed cevian segment from `r` to `edgePointR p q`. -/
theorem innerVertexGamma_mem_segment_rR (p q r : ℂ) :
    innerVertexGamma p q r ∈ affineSegment ℝ r (edgePointR p q) := by
  refine ⟨3 / 7, by norm_num, ?_⟩
  rw [innerVertexGamma_eq_r_cevian, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

end Papers.arxiv_2510_15918
