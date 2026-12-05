module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amalia Adlerteg, Linus Carlsson, "Bounds of
   sub-triangles", arXiv:2505.03749 (v1), https://arxiv.org/abs/2505.03749. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Definitions for Longest-Edge Trisection (LE3) on Normalized Triangles

Defines the space `Sigma` of normalized triangles in the Poincaré upper half-plane, the ordered
interior angles `alpha ≤ beta ≤ gamma`, the three longest-edge trisection normalization maps
`W_L`, `W_M`, `W_R` via `GL (Fin 2) ℝ` Möbius actions, the LE3 orbit `orbit`, the fixed/periodic
centers `ω₁, ω₂, ω₃`, the hyperbolic disks `C₁, C₂, C₃` of radius `ln √2`, and the distinguished
points `z_eq`, `z_right`, `z_gamma_prime`, `S10_true`, and `S10_paper`.
-/

@[expose] public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-- The space `Σ` of normalized triangles in the Poincaré upper half-plane `ℍ`:
vertices `0`, `1`, and `z` with `0 < z.im`, `z.re ≤ 1/2`, and `‖(z : ℂ) - 1‖ ≤ 1`,
so that `‖(z : ℂ)‖ ≤ ‖(z : ℂ) - 1‖ ≤ 1`. -/
def Sigma : Set UpperHalfPlane :=
  { z : UpperHalfPlane | z.re ≤ 1 / 2 ∧ ‖(z : ℂ) - 1‖ ≤ 1 }

lemma mem_sigma_iff {z : UpperHalfPlane} :
    z ∈ Sigma ↔ z.re ≤ 1 / 2 ∧ ‖(z : ℂ) - 1‖ ≤ 1 :=
  Iff.rfl

/-- Smallest interior angle `α` of the normalized triangle `(0, 1, z)`, located at `1`. -/
noncomputable def alpha (z : UpperHalfPlane) : ℝ :=
  ∠ (0 : ℂ) 1 (z : ℂ)

/-- Middle interior angle `β` of the normalized triangle `(0, 1, z)`, located at `0`. -/
noncomputable def beta (z : UpperHalfPlane) : ℝ :=
  ∠ (1 : ℂ) 0 (z : ℂ)

/-- Largest interior angle `γ` of the normalized triangle `(0, 1, z)`, located at `z`. -/
noncomputable def gamma (z : UpperHalfPlane) : ℝ :=
  ∠ (0 : ℂ) (z : ℂ) 1

lemma alpha_def (z : UpperHalfPlane) : alpha z = ∠ (0 : ℂ) 1 (z : ℂ) := rfl

lemma beta_def (z : UpperHalfPlane) : beta z = ∠ (1 : ℂ) 0 (z : ℂ) := rfl

lemma gamma_def (z : UpperHalfPlane) : gamma z = ∠ (0 : ℂ) (z : ℂ) 1 := rfl

/-- Helper constructing an invertible `2 × 2` real matrix from entries with nonzero determinant. -/
noncomputable def mkGL2 (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by
    simpa [Matrix.det_fin_two] using hdet)

@[simp]
lemma mkGL2_apply_00 (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (mkGL2 a b c d hdet) 0 0 = a := rfl

@[simp]
lemma mkGL2_apply_01 (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (mkGL2 a b c d hdet) 0 1 = b := rfl

@[simp]
lemma mkGL2_apply_10 (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (mkGL2 a b c d hdet) 1 0 = c := rfl

@[simp]
lemma mkGL2_apply_11 (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (mkGL2 a b c d hdet) 1 1 = d := rfl

lemma mkGL2_det_val (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (mkGL2 a b c d hdet).det.val = a * d - b * c := by
  simp [mkGL2, Matrix.det_fin_two]

/-- Elementary translation `f₁(ζ) = ζ - z` (Eq. (1)). -/
def f1Translation (z ζ : ℂ) : ℂ := ζ - z

/-- Elementary rotation `f₂(ζ) = ζ * conj (1 - z) / ‖1 - z‖` (Eq. (2)). -/
noncomputable def f2Rotation (z ζ : ℂ) : ℂ :=
  ζ * (star (1 - z) / ‖1 - z‖)

/-- Elementary reflection/inversion `f₃(ζ) = conj ζ` (Eq. (3)). -/
def f3Inversion (ζ : ℂ) : ℂ := star ζ

/-- Elementary magnification `f₄(ζ) = ζ / ‖1 - z‖` (Eq. (4)). -/
noncomputable def f4Magnification (z ζ : ℂ) : ℂ :=
  ζ / ‖1 - z‖

/-- Chamber matrix `gL1a` for `W_L` (`1/3 ≤ ‖z‖`, `1/6 ≤ Re z`, `‖z - 1/3‖ ≤ 1/3`). -/
noncomputable def gL1a : GL (Fin 2) ℝ := mkGL2 3 (-1) 3 0 (by norm_num)

/-- Chamber matrix `gL1b` for `W_L` (`1/3 ≤ ‖z‖`, `1/6 ≤ Re z`, `1/3 < ‖z - 1/3‖`). -/
noncomputable def gL1b : GL (Fin 2) ℝ := mkGL2 0 1 3 0 (by norm_num)

/-- Chamber matrix `gL2a` for `W_L` (`‖z‖ < 1/3`, `1/3 ≤ ‖z - 1/3‖`). -/
noncomputable def gL2a : GL (Fin 2) ℝ := mkGL2 3 0 3 (-1) (by norm_num)

/-- Chamber matrix `gL2b` for `W_L` (`1/3 ≤ ‖z‖`, `Re z < 1/6`). -/
noncomputable def gL2b : GL (Fin 2) ℝ := mkGL2 0 1 (-3) 1 (by norm_num)

/-- Chamber matrix `gL3a` for `W_L` (`‖z‖ < 1/3`, `‖z - 1/3‖ < 1/3`, `Re z ≤ 1/6`). -/
noncomputable def gL3a : GL (Fin 2) ℝ := mkGL2 3 0 0 1 (by norm_num)

/-- Chamber matrix `gL3b` for `W_L` (`‖z‖ < 1/3`, `‖z - 1/3‖ < 1/3`, `1/6 < Re z`). -/
noncomputable def gL3b : GL (Fin 2) ℝ := mkGL2 (-3) 1 0 1 (by norm_num)

/-- Chamber matrix `gM1` for `W_M` (`1/3 ≤ ‖z - 1/3‖`). -/
noncomputable def gM1 : GL (Fin 2) ℝ := mkGL2 0 1 (-3) 2 (by norm_num)

/-- Chamber matrix `gM2` for `W_M` (`‖z - 1/3‖ < 1/3`, `1/3 < ‖z - 2/3‖`). -/
noncomputable def gM2 : GL (Fin 2) ℝ := mkGL2 3 (-1) 3 (-2) (by norm_num)

/-- Chamber matrix `gM3` for `W_M` (`‖z - 1/3‖ < 1/3`, `‖z - 2/3‖ ≤ 1/3`). -/
noncomputable def gM3 : GL (Fin 2) ℝ := mkGL2 3 (-1) 0 1 (by norm_num)

/-- Chamber matrix `gR1` for `W_R` (`‖z - 2/3‖ ≤ 1/3`). -/
noncomputable def gR1 : GL (Fin 2) ℝ := mkGL2 3 (-2) 3 (-3) (by norm_num)

/-- Chamber matrix `gR2` for `W_R` (`1/3 < ‖z - 2/3‖`). -/
noncomputable def gR2 : GL (Fin 2) ℝ := mkGL2 0 1 (-3) 3 (by norm_num)

/-- Conformal normalization `W_L` of the left sub-triangle `△(0, 1/3, z)`. -/
noncomputable def W_L (z : UpperHalfPlane) : UpperHalfPlane :=
  if 1 / 3 ≤ ‖(z : ℂ)‖ then
    if 1 / 6 ≤ z.re then
      if ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 then gL1a • z else gL1b • z
    else
      gL2b • z
  else
    if 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ then
      gL2a • z
    else
      if z.re ≤ 1 / 6 then gL3a • z else gL3b • z

/-- Conformal normalization `W_M` of the middle sub-triangle `△(1/3, 2/3, z)`. -/
noncomputable def W_M (z : UpperHalfPlane) : UpperHalfPlane :=
  if 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ then gM1 • z
  else if ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3 then gM3 • z
  else gM2 • z

/-- Conformal normalization `W_R` of the right sub-triangle `△(2/3, 1, z)`. -/
noncomputable def W_R (z : UpperHalfPlane) : UpperHalfPlane :=
  if ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3 then gR1 • z else gR2 • z

/-- Single LE3 step relation `w ∈ {W_L z, W_M z, W_R z}`. -/
def Le3Step (z w : UpperHalfPlane) : Prop :=
  w = W_L z ∨ w = W_M z ∨ w = W_R z

/-- The LE3 orbit `Γ_z` generated from starting triangle `z` under `{W_L, W_M, W_R}`. -/
def orbit (z : UpperHalfPlane) : Set UpperHalfPlane :=
  { w : UpperHalfPlane | Relation.ReflTransGen Le3Step z w }

lemma self_mem_orbit (z : UpperHalfPlane) : z ∈ orbit z :=
  Relation.ReflTransGen.refl

lemma wL_mem_orbit {z w : UpperHalfPlane} (hw : w ∈ orbit z) : W_L w ∈ orbit z :=
  hw.tail (Or.inl rfl)

lemma wM_mem_orbit {z w : UpperHalfPlane} (hw : w ∈ orbit z) : W_M w ∈ orbit z :=
  hw.tail (Or.inr (Or.inl rfl))

lemma wR_mem_orbit {z w : UpperHalfPlane} (hw : w ∈ orbit z) : W_R w ∈ orbit z :=
  hw.tail (Or.inr (Or.inr rfl))

/-- Periodic triangle `ω₁ = 1/3 + (√2 / 3) i`. -/
noncomputable def omega1 : UpperHalfPlane :=
  ⟨⟨1 / 3, Real.sqrt 2 / 3⟩, by positivity⟩

/-- Periodic triangle `ω₂ = 1/3 + (√2 / 6) i`. -/
noncomputable def omega2 : UpperHalfPlane :=
  ⟨⟨1 / 3, Real.sqrt 2 / 6⟩, by positivity⟩

/-- Periodic triangle `ω₃ = 4/9 + (√2 / 9) i`. -/
noncomputable def omega3 : UpperHalfPlane :=
  ⟨⟨4 / 9, Real.sqrt 2 / 9⟩, by positivity⟩

@[simp] lemma omega1_re : omega1.re = 1 / 3 := rfl
@[simp] lemma omega1_im : omega1.im = Real.sqrt 2 / 3 := rfl
@[simp] lemma omega2_re : omega2.re = 1 / 3 := rfl
@[simp] lemma omega2_im : omega2.im = Real.sqrt 2 / 6 := rfl
@[simp] lemma omega3_re : omega3.re = 4 / 9 := rfl
@[simp] lemma omega3_im : omega3.im = Real.sqrt 2 / 9 := rfl

/-- Hyperbolic circle radius `ln(√2)` from Section 2.2. -/
noncomputable def circleRadius : ℝ :=
  Real.log (Real.sqrt 2)

/-- Closed hyperbolic circle `C₁` of radius `ln(√2)` centered at `ω₁`. -/
noncomputable def C1 : Set UpperHalfPlane :=
  Metric.closedBall omega1 circleRadius

/-- Closed hyperbolic circle `C₂` of radius `ln(√2)` centered at `ω₂`. -/
noncomputable def C2 : Set UpperHalfPlane :=
  Metric.closedBall omega2 circleRadius

/-- Closed hyperbolic circle `C₃` of radius `ln(√2)` centered at `ω₃`. -/
noncomputable def C3 : Set UpperHalfPlane :=
  Metric.closedBall omega3 circleRadius

/-- Union `C₁ ∪ C₂ ∪ C₃` of the three invariant hyperbolic circles. -/
noncomputable def CUnion : Set UpperHalfPlane :=
  C1 ∪ C2 ∪ C3

/-- Equilateral triangle `z_eq = 1/2 + (√3 / 2) i`. -/
noncomputable def zEq : UpperHalfPlane :=
  ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, by positivity⟩

/-- Right isosceles triangle `z_right = 1/2 + (1 / 2) i` (`α = β = π/4, γ = π/2`). -/
noncomputable def zRight : UpperHalfPlane :=
  ⟨⟨1 / 2, 1 / 2⟩, by positivity⟩

/-- Extremal orbit point `z_{γ'} = 29/62 + (3√3 / 62) i` in `Γ_eq`. -/
noncomputable def zGammaPrime : UpperHalfPlane :=
  ⟨⟨29 / 62, 3 * Real.sqrt 3 / 62⟩, by positivity⟩

@[simp] lemma zEq_re : zEq.re = 1 / 2 := rfl
@[simp] lemma zEq_im : zEq.im = Real.sqrt 3 / 2 := rfl
@[simp] lemma zRight_re : zRight.re = 1 / 2 := rfl
@[simp] lemma zRight_im : zRight.im = 1 / 2 := rfl
@[simp] lemma zGammaPrime_re : zGammaPrime.re = 29 / 62 := rfl
@[simp] lemma zGammaPrime_im : zGammaPrime.im = 3 * Real.sqrt 3 / 62 := rfl

/-- Helper constructor for points `x + y * √3 * i` in `ℍ` (`0 < y`). -/
noncomputable def mkSqrt3 (x y : ℝ) (hy : 0 < y) : UpperHalfPlane :=
  ⟨⟨x, y * Real.sqrt 3⟩, by positivity⟩

@[simp] lemma mkSqrt3_re (x y : ℝ) (hy : 0 < y) : (mkSqrt3 x y hy).re = x := rfl
@[simp] lemma mkSqrt3_im (x y : ℝ) (hy : 0 < y) : (mkSqrt3 x y hy).im = y * Real.sqrt 3 := rfl

/-- The true 10-element set `S₁₀` of points in `Γ_eq` outside `C₁ ∪ C₂ ∪ C₃`. -/
noncomputable def S10True : Set UpperHalfPlane :=
  { mkSqrt3 (1 / 2) (1 / 2) (by norm_num),
    mkSqrt3 (1 / 14) (3 / 14) (by norm_num),
    mkSqrt3 (1 / 6) (1 / 6) (by norm_num),
    mkSqrt3 (5 / 26) (3 / 26) (by norm_num),
    mkSqrt3 (13 / 42) (1 / 14) (by norm_num),
    mkSqrt3 (5 / 14) (1 / 14) (by norm_num),
    mkSqrt3 (7 / 18) (1 / 18) (by norm_num),
    mkSqrt3 (29 / 62) (3 / 62) (by norm_num),
    mkSqrt3 (1 / 2) (1 / 18) (by norm_num),
    mkSqrt3 (1 / 2) (1 / 6) (by norm_num) }

/-- The 10-element set as literally typeset in `Manuscript.tex` lines 222–231. -/
noncomputable def S10Paper : Set UpperHalfPlane :=
  { mkSqrt3 (1 / 2) (1 / 2) (by norm_num),
    mkSqrt3 (1 / 14) (3 / 14) (by norm_num),
    mkSqrt3 (1 / 6) (1 / 6) (by norm_num),
    mkSqrt3 (5 / 26) (3 / 26) (by norm_num),
    mkSqrt3 (13 / 42) (3 / 14) (by norm_num),
    mkSqrt3 (5 / 14) (3 / 14) (by norm_num),
    mkSqrt3 (7 / 18) (3 / 18) (by norm_num),
    mkSqrt3 (29 / 62) (3 / 62) (by norm_num),
    mkSqrt3 (1 / 2) (1 / 18) (by norm_num),
    mkSqrt3 (1 / 2) (1 / 6) (by norm_num) }

end Papers.arxiv_2505_03749
