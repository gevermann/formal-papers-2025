/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Pontus Giselsson, "The
   Symmetry Coefficient of Positively Homogeneous Functions", arXiv:2504.18296,
   https://arxiv.org/abs/2504.18296. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanMirror.SymmetryDual
public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Strict

/-!
# Shared Definitions for arXiv:2504.18296

Shared definitions and basic API for Max Nilsson and Pontus Giselsson,
*The Symmetry Coefficient of Positively Homogeneous Functions* (`arXiv:2504.18296`).

All Legendre potentials, Bregman divergences, Fenchel conjugates, and symmetry coefficients use
canonical `PaperLib` and `TauCeti` carriers:
- `VariationalAnalysis.InGamma0`, `VariationalAnalysis.IsLegendre`,
  `VariationalAnalysis.IsRockafellarEssentiallySmooth`
- `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`
- `Optimization.erealBregmanDiv`, `Optimization.bregmanSymmetryCoeff`
- `EuclideanSpace ℝ (Fin n)` and `Matrix.PosDef`
-/

public section

namespace Papers.arxiv_2504_18296

open Filter Metric Set Topology
open PaperLib
open PaperLib.Optimization (bregmanSymmetryCoeff erealBregmanDiv)
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsEssentiallySmooth IsEssentiallyStrictlyConvex IsLegendre
  IsRockafellarEssentiallySmooth)
open scoped InnerProductSpace

/-! ### Positive Homogeneity -/

/-- Positive homogeneity of degree `p` of a map `f : E → F` over a set `S ⊆ E`:
`f (lam • x) = (lam ^ p) • f x` whenever `lam > 0`, `x ∈ S`, and `lam • x ∈ S`.
Matches Section 1.2 of Nilsson–Giselsson (`arXiv:2504.18296`). -/
def IsPosHomOn {E F : Type*} [SMul ℝ E] [SMul ℝ F] (p : ℝ) (S : Set E) (f : E → F) : Prop :=
  ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x : E⦄, x ∈ S → lam • x ∈ S →
    f (lam • x) = (lam ^ p) • f x

theorem isPosHomOn_def {E F : Type*} [SMul ℝ E] [SMul ℝ F] (p : ℝ) (S : Set E) (f : E → F) :
    IsPosHomOn p S f =
      (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x : E⦄, x ∈ S → lam • x ∈ S →
        f (lam • x) = (lam ^ p) • f x) := by rfl

@[simp]
theorem isPosHomOn_iff {E F : Type*} [SMul ℝ E] [SMul ℝ F] {p : ℝ} {S : Set E} {f : E → F} :
    IsPosHomOn p S f ↔
      ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x : E⦄, x ∈ S → lam • x ∈ S →
        f (lam • x) = (lam ^ p) • f x := by rfl

/-- Positive homogeneity of degree `p` of an extended-real function `h : E → EReal` over `S ⊆ E`:
`h (lam • x) = (lam ^ p : ℝ) * h x` whenever `lam > 0`, `x ∈ S`, and `lam • x ∈ S`.
Matches Section 1.2 of Nilsson–Giselsson (`arXiv:2504.18296`). -/
def IsERealPosHomOn {E : Type*} [SMul ℝ E] (p : ℝ) (S : Set E) (h : E → EReal) : Prop :=
  ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x : E⦄, x ∈ S → lam • x ∈ S →
    h (lam • x) = ((lam ^ p : ℝ) : EReal) * h x

theorem isERealPosHomOn_def {E : Type*} [SMul ℝ E] (p : ℝ) (S : Set E) (h : E → EReal) :
    IsERealPosHomOn p S h =
      (∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x : E⦄, x ∈ S → lam • x ∈ S →
        h (lam • x) = ((lam ^ p : ℝ) : EReal) * h x) := by rfl

@[simp]
theorem isERealPosHomOn_iff {E : Type*} [SMul ℝ E] {p : ℝ} {S : Set E} {h : E → EReal} :
    IsERealPosHomOn p S h ↔
      ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x : E⦄, x ∈ S → lam • x ∈ S →
        h (lam • x) = ((lam ^ p : ℝ) : EReal) * h x := by rfl

/-! ### Standard Power and Piecewise-Quadratic Potentials -/

/-- The one-dimensional `p`-th power potential `x ↦ |x|^p` viewed as an `EReal`-valued function. -/
noncomputable def absPow (p : ℝ) (x : ℝ) : EReal :=
  ((|x| ^ p : ℝ) : EReal)

theorem absPow_def (p : ℝ) : absPow p = fun x : ℝ ↦ ((|x| ^ p : ℝ) : EReal) := by rfl

@[simp]
theorem absPow_apply (p x : ℝ) : absPow p x = ((|x| ^ p : ℝ) : EReal) := by rfl

/-- The separable `ℓ_p^p` power potential `x ↦ ∑ i, |x i|^p` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lpNormPow (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∑ i : Fin n, |x i| ^ p : ℝ) : EReal)

theorem lpNormPow_def (n : ℕ) (p : ℝ) :
    lpNormPow n p = fun x : EuclideanSpace ℝ (Fin n) ↦ ((∑ i : Fin n, |x i| ^ p : ℝ) : EReal) := by
  rfl

@[simp]
theorem lpNormPow_apply (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpNormPow n p x = ((∑ i : Fin n, |x i| ^ p : ℝ) : EReal) := by rfl

/-- The Euclidean `p`-th power potential `x ↦ ‖x‖^p` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l2NormPow (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((‖x‖ ^ p : ℝ) : EReal)

theorem l2NormPow_def (n : ℕ) (p : ℝ) :
    l2NormPow n p = fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ ^ p : ℝ) : EReal) := by rfl

@[simp]
theorem l2NormPow_apply (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l2NormPow n p x = ((‖x‖ ^ p : ℝ) : EReal) := by rfl

/-- The asymmetric piecewise-quadratic potential `h_{a, b}` from Remark 3.9:
`a * x^2` for `x ≥ 0` and `b * x^2` for `x < 0`. -/
noncomputable def piecewiseQuad (a b : ℝ) (x : ℝ) : EReal :=
  ((if 0 ≤ x then a * x ^ 2 else b * x ^ 2 : ℝ) : EReal)

theorem piecewiseQuad_def (a b : ℝ) :
    piecewiseQuad a b =
      fun x : ℝ ↦ ((if 0 ≤ x then a * x ^ 2 else b * x ^ 2 : ℝ) : EReal) := by rfl

@[simp]
theorem piecewiseQuad_apply (a b x : ℝ) :
    piecewiseQuad a b x = ((if 0 ≤ x then a * x ^ 2 else b * x ^ 2 : ℝ) : EReal) := by rfl

/-! ### Auxiliary Functions `f_p` and `g_p` for Section 4 -/

/-- The ratio function `f_p : ℝ → ℝ` from Equation (4.1) (`eq:definition of f_p`):
`(|u|^p - p u + (p - 1)) / ((p - 1)|u|^p - p sgn(u)|u|^{p-1} + 1)` for `u ≠ 1`, and `1` at `u = 1`.
-/
noncomputable def fp (p u : ℝ) : ℝ :=
  if u = 1 then 1
  else (|u| ^ p - p * u + (p - 1)) / ((p - 1) * |u| ^ p - p * Real.sign u * |u| ^ (p - 1) + 1)

theorem fp_def (p : ℝ) :
    fp p = fun u : ℝ ↦
      if u = 1 then 1
      else (|u| ^ p - p * u + (p - 1)) /
        ((p - 1) * |u| ^ p - p * Real.sign u * |u| ^ (p - 1) + 1) := by rfl

@[simp]
theorem fp_one (p : ℝ) : fp p 1 = 1 := by simp [fp]

theorem fp_of_ne_one {p u : ℝ} (hu : u ≠ 1) :
    fp p u =
      (|u| ^ p - p * u + (p - 1)) /
        ((p - 1) * |u| ^ p - p * Real.sign u * |u| ^ (p - 1) + 1) := by
  simp [fp, hu]

/-- The stationary-point function `g_p : ℝ → ℝ` from Equation (4.2) (`eq:defintion of g_p`):
`u^{2(p-1)} - (p - 1)^2 u^p - 2 p (p - 2) u^{p-1} - (p - 1)^2 u^{p-2} + 1`. -/
noncomputable def gp (p u : ℝ) : ℝ :=
  u ^ (2 * (p - 1)) - (p - 1) ^ 2 * u ^ p - 2 * p * (p - 2) * u ^ (p - 1) -
    (p - 1) ^ 2 * u ^ (p - 2) + 1

theorem gp_def (p : ℝ) :
    gp p = fun u : ℝ ↦
      u ^ (2 * (p - 1)) - (p - 1) ^ 2 * u ^ p - 2 * p * (p - 2) * u ^ (p - 1) -
        (p - 1) ^ 2 * u ^ (p - 2) + 1 := by rfl

@[simp]
theorem gp_apply (p u : ℝ) :
    gp p u =
      u ^ (2 * (p - 1)) - (p - 1) ^ 2 * u ^ p - 2 * p * (p - 2) * u ^ (p - 1) -
        (p - 1) ^ 2 * u ^ (p - 2) + 1 := by rfl

/-! ### Appendix Polynomials and Figurate Numbers (Section 6) -/

/-- The `n`-th triangular number `T_n = n(n + 1)/2` for `n > 0` and `0` for `n ≤ 0`,
matching Section 6 (`sections/6_Appendix.tex`). -/
def triangularNum (n : ℤ) : ℤ :=
  if n ≤ 0 then 0 else n * (n + 1) / 2

theorem triangularNum_def (n : ℤ) :
    triangularNum n = if n ≤ 0 then 0 else n * (n + 1) / 2 := by rfl

@[simp]
theorem triangularNum_of_nonpos {n : ℤ} (hn : n ≤ 0) : triangularNum n = 0 := by
  simp [triangularNum, hn]

theorem triangularNum_of_pos {n : ℤ} (hn : 0 < n) :
    triangularNum n = n * (n + 1) / 2 := by
  simp [triangularNum, not_le.mpr hn]

/-- The `n`-th tetrahedral number `Te_n = ∑_{k=1}^n T_k` for `n > 0` and `0` for `n ≤ 0`,
matching Section 6 (`sections/6_Appendix.tex`). -/
def tetrahedralNum (n : ℤ) : ℤ :=
  if n ≤ 0 then 0 else ∑ k ∈ Finset.Icc (1 : ℤ) n, triangularNum k

theorem tetrahedralNum_def (n : ℤ) :
    tetrahedralNum n = if n ≤ 0 then 0 else ∑ k ∈ Finset.Icc (1 : ℤ) n, triangularNum k := by rfl

@[simp]
theorem tetrahedralNum_of_nonpos {n : ℤ} (hn : n ≤ 0) : tetrahedralNum n = 0 := by
  simp [tetrahedralNum, hn]

/-- The polynomial `g_p(u)` over `ℝ` for an integer exponent `p ≥ 4`, matching Section 6. -/
def gpNat (p : ℕ) (u : ℝ) : ℝ :=
  u ^ (2 * (p - 1)) - ((p : ℝ) - 1) ^ 2 * u ^ p - 2 * (p : ℝ) * ((p : ℝ) - 2) * u ^ (p - 1) -
    ((p : ℝ) - 1) ^ 2 * u ^ (p - 2) + 1

theorem gpNat_def (p : ℕ) :
    gpNat p = fun u : ℝ ↦
      u ^ (2 * (p - 1)) - ((p : ℝ) - 1) ^ 2 * u ^ p - 2 * (p : ℝ) * ((p : ℝ) - 2) * u ^ (p - 1) -
        ((p : ℝ) - 1) ^ 2 * u ^ (p - 2) + 1 := by rfl

@[simp]
theorem gpNat_apply (p : ℕ) (u : ℝ) :
    gpNat p u =
      u ^ (2 * (p - 1)) - ((p : ℝ) - 1) ^ 2 * u ^ p - 2 * (p : ℝ) * ((p : ℝ) - 2) * u ^ (p - 1) -
        ((p : ℝ) - 1) ^ 2 * u ^ (p - 2) + 1 := by rfl

/-- `gpNat p u` coincides with `gp (p : ℝ) u` for all `p ≥ 2` and `u : ℝ`. -/
theorem gpNat_eq_gp {p : ℕ} (hp : 2 ≤ p) (u : ℝ) :
    gpNat p u = gp (p : ℝ) u := by
  have hp1 : 1 ≤ p := by omega
  have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp1
  have h3 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) hp
  have h1 : ((2 * (p - 1) : ℕ) : ℝ) = 2 * ((p : ℝ) - 1) := by
    push_cast [h2]; ring
  simp only [gpNat_apply, gp_apply]
  rw [← h1, ← h2, ← h3]
  simp only [Real.rpow_natCast]

/-- The palindromic factor `h_{1,p}(u)` from Section 6 (`sections/6_Appendix.tex:35`). -/
def h1Poly (p : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p - 3),
    (triangularNum (min (k : ℤ) ((p : ℤ) - 4 - k) + 1) : ℝ) * (-1 : ℝ) ^ k * u ^ k

theorem h1Poly_def (p : ℕ) :
    h1Poly p = fun u : ℝ ↦
      ∑ k ∈ Finset.range (p - 3),
        (triangularNum (min (k : ℤ) ((p : ℤ) - 4 - k) + 1) : ℝ) * (-1 : ℝ) ^ k * u ^ k := by rfl

@[simp]
theorem h1Poly_apply (p : ℕ) (u : ℝ) :
    h1Poly p u =
      ∑ k ∈ Finset.range (p - 3),
        (triangularNum (min (k : ℤ) ((p : ℤ) - 4 - k) + 1) : ℝ) * (-1 : ℝ) ^ k * u ^ k := by rfl

/-- The palindromic factor `h_{2,p}(u)` from Section 6 (`sections/6_Appendix.tex:35`). -/
def h2Poly (p : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ (p / 2 - 1) * ((p : ℝ) - 1) * u ^ (p / 2 - 1) +
    ∑ i ∈ Finset.range (p - 1), (-1 : ℝ) ^ i * u ^ i

theorem h2Poly_def (p : ℕ) :
    h2Poly p = fun u : ℝ ↦
      (-1 : ℝ) ^ (p / 2 - 1) * ((p : ℝ) - 1) * u ^ (p / 2 - 1) +
        ∑ i ∈ Finset.range (p - 1), (-1 : ℝ) ^ i * u ^ i := by rfl

@[simp]
theorem h2Poly_apply (p : ℕ) (u : ℝ) :
    h2Poly p u =
      (-1 : ℝ) ^ (p / 2 - 1) * ((p : ℝ) - 1) * u ^ (p / 2 - 1) +
        ∑ i ∈ Finset.range (p - 1), (-1 : ℝ) ^ i * u ^ i := by rfl

/-! ### Equivalence with the Paper's Definition of Legendre Function -/

/-- On a finite-dimensional real inner product space, `InGamma0 h ∧ IsLegendre h` is equivalent
to the paper's Section 1.2 definition: `h` is proper, closed (`LowerSemicontinuous`), convex
(`InGamma0`), essentially smooth in Rockafellar's boundary-steep sense
(`IsRockafellarEssentiallySmooth`), and strictly convex on `interior (dom h)`. -/
theorem inGamma0_and_isLegendre_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → EReal} :
    (InGamma0 h ∧ IsLegendre h) ↔
      InGamma0 h ∧ IsRockafellarEssentiallySmooth h ∧
        StrictConvexOn ℝ (interior {x : E | h x ≠ ⊤}) (fun x ↦ (h x).toReal) := by
  constructor
  · rintro ⟨hG, hL⟩
    have hRS : IsRockafellarEssentiallySmooth h :=
      (hG.isEssentiallySmooth_iff_isRockafellarEssentiallySmooth).mp hL.isEssentiallySmooth
    refine ⟨hG, hRS, ?_⟩
    have hmono := hG.isSetStrictlyMonotone_subdifferential_of_isEssentiallyStrictlyConvex
      hL.isEssentiallyStrictlyConvex
    have hsc := (hG.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn).mp hmono
    have hconv_dom : Convex ℝ {x : E | h x ≠ ⊤} := by
      intro x hx y hy a b ha hb hab
      change h (a • x + b • y) ≠ ⊤
      have hle : h (a • x + b • y) ≤ (((a * (h x).toReal + b * (h y).toReal : ℝ)) : EReal) := by
        have hpx : (x, (h x).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
          simp [EReal.coe_toReal hx (hG.ne_bot x)]
        have hpy : (y, (h y).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
          simp [EReal.coe_toReal hy (hG.ne_bot y)]
        have := hG.convex_epigraph hpx hpy ha hb hab
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    exact hsc (interior {x : E | h x ≠ ⊤}) hconv_dom.interior
      hG.interior_effDom_subset_effectiveDomain_subdifferential
  · rintro ⟨hG, hRS, hstrict⟩
    have hES : IsEssentiallySmooth h :=
      (hG.isEssentiallySmooth_iff_isRockafellarEssentiallySmooth).mpr hRS
    refine ⟨hG, hES, ?_⟩
    rw [hG.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
      hG.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
    intro s hs hsub
    have hsub_int : s ⊆ interior {x : E | h x ≠ ⊤} := by
      intro x hx
      by_contra hnot
      have hempty := hRS.subdifferential_eq_empty_of_notMem_interior hG hnot
      have hne : (subdifferential (innerₗ E) h x).Nonempty := hsub hx
      rw [hempty] at hne
      exact Set.not_nonempty_empty hne
    exact hstrict.subset hsub_int hs

/-- Helper: `bregmanSymmetryCoeff h ≤ erealBregmanDiv h x y / erealBregmanDiv h y x` for any
distinct `x, y ∈ interior (dom h)` of a Legendre function `h ∈ Γ₀(E)`. -/
theorem bregmanSymmetryCoeff_le_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → EReal} (hG : InGamma0 h) (hL : IsLegendre h)
    {x y : E} (hx : x ∈ interior {z : E | h z ≠ ⊤}) (hy : y ∈ interior {z : E | h z ≠ ⊤})
    (hxy : x ≠ y) :
    bregmanSymmetryCoeff h ≤ erealBregmanDiv h x y / erealBregmanDiv h y x := by
  have hyx_pos : 0 < erealBregmanDiv h y x :=
    lt_of_le_of_ne (Optimization.erealBregmanDiv_nonneg_of_isLegendre hG hL (interior_subset hy) hx)
      (Ne.symm fun h0 ↦ hxy.symm
        ((Optimization.erealBregmanDiv_eq_zero_iff_of_isLegendre hG hL (interior_subset hy) hx).mp
          h0))
  rw [le_div_iff₀ hyx_pos]
  exact Optimization.bregmanSymmetryCoeff_mul_le hG hL hx hy

/-- Helper: strict positivity of `erealBregmanDiv h x y` for distinct `x ∈ dom h` and
`y ∈ interior (dom h)` of a Legendre function `h ∈ Γ₀(E)`. -/
theorem erealBregmanDiv_pos_of_isLegendre {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → EReal} (hG : InGamma0 h)
    (hL : IsLegendre h) {x y : E} (hx : x ∈ {z : E | h z ≠ ⊤})
    (hy : y ∈ interior {z : E | h z ≠ ⊤}) (hxy : x ≠ y) :
    0 < erealBregmanDiv h x y :=
  lt_of_le_of_ne (Optimization.erealBregmanDiv_nonneg_of_isLegendre hG hL hx hy)
    (Ne.symm fun h0 ↦ hxy
      ((Optimization.erealBregmanDiv_eq_zero_iff_of_isLegendre hG hL hx hy).mp h0))

end Papers.arxiv_2504_18296
