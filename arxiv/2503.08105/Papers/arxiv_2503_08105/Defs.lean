module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayantu Guteta Fite, Hunduma Legesse Geleta,
   "Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a
   simply connected bounded Domain", arXiv:2503.08105, https://arxiv.org/abs/2503.08105.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Conformal.NormedSpace

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Foundational Definitions and Wirtinger Product Harmonicity for `arXiv:2503.08105`

This module establishes the foundational definitions and Wirtinger–Laplacian calculus for complex
harmonic mappings and their products under standard Lean axioms, corresponding to the preliminary
definitions and product-harmonicity infrastructure of Ayantu Guteta Fite and Hunduma Legesse Geleta,
*Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a simply
connected bounded Domain* (`arXiv:2503.08105`).

## Main declarations

* `Papers.«arxiv-2503.08105».IsRealHarmonicConjugateOn`,
  `Papers.«arxiv-2503.08105».IsComplexHarmonicConjugateOn`,
  `Papers.«arxiv-2503.08105».IsNormalizedComplexHarmonicConjugateOn`,
  `Papers.«arxiv-2503.08105».normalizedHarmonicConjugateDecomp`: real, $\mathbb{C}$-harmonic, and
  normalized $\mathbb{C}$-harmonic conjugates on a domain $\Omega \subseteq \mathbb{C}$, canonical
  construction $-i(h - \overline{g})$ from a decomposition $h + \overline{g}$, and uniqueness up to
  an additive constant on open connected domains.
* `Papers.«arxiv-2503.08105».IsSensePreservingAt`,
  `Papers.«arxiv-2503.08105».IsSenseReversingAt`,
  `Papers.«arxiv-2503.08105».IsSenseReversingOn`,
  `Papers.«arxiv-2503.08105».secondDilatation`,
  `Papers.«arxiv-2503.08105».intrinsicDilatation`: pointwise sense-preserving and sense-reversing
  predicates via `Complex.complexJacobian`, decomposed and intrinsic second dilatations
  $\omega = g' / h'$ and $\overline{\partial_{\bar z} f} / \partial_z f$, and the characterization
  of conformality at sense-preserving points by $\omega(z_0) = 0$.
* `Papers.«arxiv-2503.08105».harmonicCrossTerm`,
  `Papers.«arxiv-2503.08105».evalHarmonicPoly`,
  `Papers.«arxiv-2503.08105».analyticOnNhd_eval`,
  `Papers.«arxiv-2503.08105».harmonicPolyDegree`: the mixed cross-term
  $h\overline{G} + H\overline{g}$ in the product $(h + \overline{g})(H + \overline{G})$, analyticity
  and evaluation of harmonic polynomials $h(z) + \overline{g(z)}$, and decomposition-invariant
  degree $\max(\deg h, \deg g)$.
* `Papers.«arxiv-2503.08105».analyticOnNhd_planarWirtingerDeriv_of_harmonicOnNhd`,
  `Papers.«arxiv-2503.08105».differentiableOn_iff_planarWirtingerDerivBar_eq_zero`,
  `Papers.«arxiv-2503.08105».differentiableOn_conj_iff_planarWirtingerDeriv_eq_zero`,
  `Papers.«arxiv-2503.08105».eqOn_const_iff_wirtinger_eq_zero`,
  `Papers.«arxiv-2503.08105».laplacian_mul_conj_of_analyticAt`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_harmonicCrossTerm_iff`,
  `Papers.«arxiv-2503.08105».harmonicOnNhd_mul_iff_wirtinger`: analyticity of Wirtinger derivatives
  of harmonic functions, holomorphic/antiholomorphic/constant criteria, the identity
  $\Delta(A\overline{B}) = 4 A' \overline{B'}$, and the Wirtinger product harmonicity criterion
  $\partial_z f \cdot \partial_{\bar z} F + \partial_{\bar z} f \cdot \partial_z F = 0$.

## Implementation notes

In `secondDilatation_eq_zero_iff` and `conformalAt_add_conj_of_isSensePreservingAt_iff`, we make
explicit the standard regularity and orientation hypotheses (`deriv h z₀ ≠ 0` and
`IsSensePreservingAt f z₀`) guarding division at critical points and orientation preservation.

## Source correspondence

* Section 2, Preliminaries (`First_article_tex-Ayantu.tex`, lines 152–176): harmonic conjugates,
  complex Jacobian, sense-preserving and sense-reversing mappings, dilatation, and conformality.
* Section 3.1 & Section 3.3 infrastructure (`First_article_tex-Ayantu.tex`, lines 208–246,
  307–317): decomposed cross-term, Wirtinger–Laplacian product identity, and harmonic polynomial
  degree carriers.
-/

@[expose] public section

namespace Papers.arxiv_2503_08105

open Complex Filter InnerProductSpace Laplacian Metric Polynomial Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Real and complex harmonic conjugates -/

/-- A real-valued function `v : ℂ → ℝ` is a real harmonic conjugate of `u : ℂ → ℝ` on `Ω` if `v` is
harmonic on neighborhoods of `Ω` and `z ↦ (u z : ℂ) + I * (v z : ℂ)` is complex-differentiable on
`Ω`. -/
def IsRealHarmonicConjugateOn (v u : ℂ → ℝ) (Ω : Set ℂ) : Prop :=
  InnerProductSpace.HarmonicOnNhd v Ω ∧
    DifferentiableOn ℂ (fun z ↦ (u z : ℂ) + Complex.I * (v z : ℂ)) Ω

/-- Definitional characterization of `IsRealHarmonicConjugateOn`. -/
@[simp, grind =]
lemma isRealHarmonicConjugateOn_iff {v u : ℂ → ℝ} {Ω : Set ℂ} :
    IsRealHarmonicConjugateOn v u Ω ↔
      InnerProductSpace.HarmonicOnNhd v Ω ∧
        DifferentiableOn ℂ (fun z ↦ (u z : ℂ) + Complex.I * (v z : ℂ)) Ω :=
  Iff.rfl

/-- A complex-valued function `v : ℂ → ℂ` is a $\mathbb{C}$-harmonic conjugate of `u : ℂ → ℂ` on
`Ω` if `v` is harmonic on neighborhoods of `Ω` and `z ↦ u z + I * v z` is complex-differentiable
on `Ω`. -/
def IsComplexHarmonicConjugateOn (v u : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  InnerProductSpace.HarmonicOnNhd v Ω ∧
    DifferentiableOn ℂ (fun z ↦ u z + Complex.I * v z) Ω

/-- Definitional characterization of `IsComplexHarmonicConjugateOn`. -/
@[simp, grind =]
lemma isComplexHarmonicConjugateOn_iff {v u : ℂ → ℂ} {Ω : Set ℂ} :
    IsComplexHarmonicConjugateOn v u Ω ↔
      InnerProductSpace.HarmonicOnNhd v Ω ∧
        DifferentiableOn ℂ (fun z ↦ u z + Complex.I * v z) Ω :=
  Iff.rfl

/-- A complex-valued function `v : ℂ → ℂ` is a normalized $\mathbb{C}$-harmonic conjugate of
`u : ℂ → ℂ` on `Ω` (in the sense of Mortini) if `v` is harmonic on neighborhoods of `Ω`,
`z ↦ u z + I * v z` is holomorphic on `Ω`, and `z ↦ conj (u z - I * v z)` is holomorphic on `Ω`
(equivalently, `u - I * v` is antiholomorphic on `Ω`). -/
def IsNormalizedComplexHarmonicConjugateOn (v u : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  InnerProductSpace.HarmonicOnNhd v Ω ∧
    DifferentiableOn ℂ (fun z ↦ u z + Complex.I * v z) Ω ∧
    DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (u z - Complex.I * v z)) Ω

/-- Definitional characterization of `IsNormalizedComplexHarmonicConjugateOn`. -/
@[simp, grind =]
lemma isNormalizedComplexHarmonicConjugateOn_iff {v u : ℂ → ℂ} {Ω : Set ℂ} :
    IsNormalizedComplexHarmonicConjugateOn v u Ω ↔
      InnerProductSpace.HarmonicOnNhd v Ω ∧
        DifferentiableOn ℂ (fun z ↦ u z + Complex.I * v z) Ω ∧
        DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (u z - Complex.I * v z)) Ω :=
  Iff.rfl

/-- Every normalized $\mathbb{C}$-harmonic conjugate on `Ω` is a $\mathbb{C}$-harmonic conjugate
on `Ω`. -/
theorem IsNormalizedComplexHarmonicConjugateOn.isComplexHarmonicConjugateOn
    {v u : ℂ → ℂ} {Ω : Set ℂ} (h : IsNormalizedComplexHarmonicConjugateOn v u Ω) :
    IsComplexHarmonicConjugateOn v u Ω :=
  ⟨h.1, h.2.1⟩

/-- The canonical normalized $\mathbb{C}$-harmonic conjugate `-I * (h z - conj (g z))` associated
with a harmonic decomposition `u z = h z + conj (g z)`. -/
noncomputable def normalizedHarmonicConjugateDecomp (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  -Complex.I * (h z - starRingEnd ℂ (g z))

/-- Function-level unfolding of `normalizedHarmonicConjugateDecomp`. -/
lemma normalizedHarmonicConjugateDecomp_def (h g : ℂ → ℂ) :
    normalizedHarmonicConjugateDecomp h g =
      fun z ↦ -Complex.I * (h z - starRingEnd ℂ (g z)) :=
  rfl

/-- Pointwise evaluation of `normalizedHarmonicConjugateDecomp`. -/
@[simp, grind =]
lemma normalizedHarmonicConjugateDecomp_apply (h g : ℂ → ℂ) (z : ℂ) :
    normalizedHarmonicConjugateDecomp h g z =
      -Complex.I * (h z - starRingEnd ℂ (g z)) :=
  rfl

/-- For functions `h, g` analytic on neighborhoods of `Ω`, `normalizedHarmonicConjugateDecomp h g`
is a normalized $\mathbb{C}$-harmonic conjugate of `z ↦ h z + conj (g z)` on `Ω`. -/
theorem isNormalizedComplexHarmonicConjugateOn_decomp {h g : ℂ → ℂ} {Ω : Set ℂ}
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω) :
    IsNormalizedComplexHarmonicConjugateOn (normalizedHarmonicConjugateDecomp h g)
      (fun z ↦ h z + starRingEnd ℂ (g z)) Ω := by
  have hv_eq : normalizedHarmonicConjugateDecomp h g =
      fun z ↦ (-Complex.I * h z) + starRingEnd ℂ (-Complex.I * g z) := by
    ext z
    simp only [normalizedHarmonicConjugateDecomp_apply, map_mul, map_neg, conj_I]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hv_eq]
    exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
      (analyticOnNhd_const.mul hh) (analyticOnNhd_const.mul hg)
  · have hplus : (fun z ↦ (h z + starRingEnd ℂ (g z)) +
        Complex.I * normalizedHarmonicConjugateDecomp h g z) = fun z ↦ 2 * h z := by
      ext z
      simp only [normalizedHarmonicConjugateDecomp_apply]
      ring_nf
      simp only [I_sq]
      ring
    rw [hplus]
    exact (analyticOnNhd_const.mul hh).differentiableOn
  · have hminus : (fun z ↦ starRingEnd ℂ ((h z + starRingEnd ℂ (g z)) -
        Complex.I * normalizedHarmonicConjugateDecomp h g z)) = fun z ↦ 2 * g z := by
      ext z
      simp only [normalizedHarmonicConjugateDecomp_apply]
      have hinner : h z + starRingEnd ℂ (g z) -
          Complex.I * (-Complex.I * (h z - starRingEnd ℂ (g z))) =
          2 * starRingEnd ℂ (g z) := by
        ring_nf
        simp only [I_sq]
        ring
      rw [hinner, map_mul, map_ofNat, conj_conj]
    rw [hminus]
    exact (analyticOnNhd_const.mul hg).differentiableOn

/-- Two normalized $\mathbb{C}$-harmonic conjugates of the same function `u` on an open connected
domain `Ω` differ by an additive complex constant. -/
theorem eq_add_const_of_isNormalizedComplexHarmonicConjugateOn {v₁ v₂ u : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hv₁ : IsNormalizedComplexHarmonicConjugateOn v₁ u Ω)
    (hv₂ : IsNormalizedComplexHarmonicConjugateOn v₂ u Ω) :
    ∃ c : ℂ, ∀ z ∈ Ω, v₁ z = v₂ z + c := by
  let w : ℂ → ℂ := fun z ↦ v₁ z - v₂ z
  have hw_holo : DifferentiableOn ℂ w Ω := by
    have hdiff : DifferentiableOn ℂ
        (fun z ↦ -Complex.I * ((u z + Complex.I * v₁ z) - (u z + Complex.I * v₂ z))) Ω :=
      (hv₁.2.1.sub hv₂.2.1).const_mul (-Complex.I)
    refine hdiff.congr fun z _ ↦ ?_
    simp only [w]
    ring_nf
    simp only [I_sq]
    ring
  have hw_conj_holo : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (w z)) Ω := by
    have hdiff : DifferentiableOn ℂ
        (fun z ↦ -Complex.I * (starRingEnd ℂ (u z - Complex.I * v₁ z) -
          starRingEnd ℂ (u z - Complex.I * v₂ z))) Ω :=
      (hv₁.2.2.sub hv₂.2.2).const_mul (-Complex.I)
    refine hdiff.congr fun z _ ↦ ?_
    simp only [w, map_sub, map_mul, conj_I]
    ring_nf
    simp only [I_sq]
    ring
  have hw_an : AnalyticOnNhd ℂ w Ω := hw_holo.analyticOnNhd hΩ_open
  have hw_conj_an : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (w z)) Ω :=
    hw_conj_holo.analyticOnNhd hΩ_open
  have him : ∀ z ∈ Ω, ((fun z ↦ w z + starRingEnd ℂ (w z)) z).im = 0 := fun z _ ↦ by
    simp [add_im, conj_im]
  obtain ⟨c₁, hc₁⟩ := (hw_an.add hw_conj_an).eq_const_of_im_eq_const him hΩ_open hΩ_conn
  have hre : ∀ z ∈ Ω, ((fun z ↦ w z - starRingEnd ℂ (w z)) z).re = 0 := fun z _ ↦ by
    simp [sub_re, conj_re]
  obtain ⟨c₂, hc₂⟩ := (hw_an.sub hw_conj_an).eq_const_of_re_eq_const hre hΩ_open hΩ_conn
  refine ⟨(c₁ + c₂) / 2, fun z hz ↦ ?_⟩
  have h1 : w z + starRingEnd ℂ (w z) = c₁ := hc₁ z hz
  have h2 : w z - starRingEnd ℂ (w z) = c₂ := hc₂ z hz
  have hwz : w z = (c₁ + c₂) / 2 := by linear_combination (h1 + h2) / 2
  dsimp only [w] at hwz
  linear_combination hwz

/-! ### Section 2: Sense-preserving, sense-reversing, Jacobian, and dilatation -/

/-- A planar map `f : ℂ → ℂ` is *sense-preserving at `z₀`* if its complex Jacobian
`Complex.complexJacobian f z₀` is strictly positive. -/
def IsSensePreservingAt (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  0 < Complex.complexJacobian f z₀

/-- Definitional characterization of `IsSensePreservingAt`. -/
@[simp, grind =]
lemma isSensePreservingAt_iff {f : ℂ → ℂ} {z₀ : ℂ} :
    IsSensePreservingAt f z₀ ↔ 0 < Complex.complexJacobian f z₀ :=
  Iff.rfl

/-- A planar map `f : ℂ → ℂ` is *sense-reversing at `z₀`* if its complex Jacobian
`Complex.complexJacobian f z₀` is strictly negative. -/
def IsSenseReversingAt (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  Complex.complexJacobian f z₀ < 0

/-- Definitional characterization of `IsSenseReversingAt`. -/
@[simp, grind =]
lemma isSenseReversingAt_iff {f : ℂ → ℂ} {z₀ : ℂ} :
    IsSenseReversingAt f z₀ ↔ Complex.complexJacobian f z₀ < 0 :=
  Iff.rfl

/-- A planar map `f : ℂ → ℂ` is *sense-reversing on `Ω`* if its complex Jacobian is strictly
negative at every point of `Ω`. -/
def IsSenseReversingOn (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, Complex.complexJacobian f z < 0

/-- Definitional characterization of `IsSenseReversingOn`. -/
@[simp, grind =]
lemma isSenseReversingOn_iff {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsSenseReversingOn f Ω ↔ ∀ z ∈ Ω, Complex.complexJacobian f z < 0 :=
  Iff.rfl

/-- Bridge between `Complex.IsSensePreservingOn` and pointwise `IsSensePreservingAt`. -/
theorem isSensePreservingOn_iff_forall_isSensePreservingAt {f : ℂ → ℂ} {Ω : Set ℂ} :
    Complex.IsSensePreservingOn f Ω ↔ ∀ z ∈ Ω, IsSensePreservingAt f z := by
  rw [Complex.isSensePreservingOn_iff_complexJacobian_pos]
  rfl

/-- The analytic second dilatation `ω(z) = deriv g z / deriv h z` associated with a harmonic
decomposition `f = h + conj g`. -/
noncomputable def secondDilatation (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv g z / deriv h z

/-- Function-level unfolding of `secondDilatation`. -/
lemma secondDilatation_def (h g : ℂ → ℂ) :
    secondDilatation h g = fun z ↦ deriv g z / deriv h z :=
  rfl

/-- Pointwise evaluation of `secondDilatation`. -/
@[simp, grind =]
lemma secondDilatation_apply (h g : ℂ → ℂ) (z : ℂ) :
    secondDilatation h g z = deriv g z / deriv h z :=
  rfl

/-- The intrinsic second dilatation `conj (∂_{\bar z} f(z)) / ∂_z f(z)` of a planar mapping `f` at
`z`, defined directly from its scalar Wirtinger derivatives without choosing a decomposition. -/
noncomputable def intrinsicDilatation (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  starRingEnd ℂ (Complex.planarWirtingerDerivBar f z) / Complex.planarWirtingerDeriv f z

/-- Function-level unfolding of `intrinsicDilatation`. -/
lemma intrinsicDilatation_def (f : ℂ → ℂ) :
    intrinsicDilatation f =
      fun z ↦
        starRingEnd ℂ (Complex.planarWirtingerDerivBar f z) / Complex.planarWirtingerDeriv f z :=
  rfl

/-- Pointwise evaluation of `intrinsicDilatation`. -/
@[simp, grind =]
lemma intrinsicDilatation_apply (f : ℂ → ℂ) (z : ℂ) :
    intrinsicDilatation f z =
      starRingEnd ℂ (Complex.planarWirtingerDerivBar f z) / Complex.planarWirtingerDeriv f z :=
  rfl

/-- On a decomposed mapping `w ↦ h w + conj (g w)` with `h, g` complex-differentiable at `z`, the
intrinsic dilatation coincides with `secondDilatation h g z = deriv g z / deriv h z`. -/
theorem intrinsicDilatation_add_conj {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    intrinsicDilatation (fun w ↦ h w + starRingEnd ℂ (g w)) z = secondDilatation h g z := by
  rw [intrinsicDilatation_apply, secondDilatation_apply,
    Complex.planarWirtingerDeriv_add_conj hh hg,
    Complex.planarWirtingerDerivBar_add_conj hh hg, conj_conj]

/-- When `deriv h z₀ ≠ 0`, the second dilatation `secondDilatation h g z₀` vanishes if and only if
`deriv g z₀ = 0`. -/
theorem secondDilatation_eq_zero_iff {h g : ℂ → ℂ} {z₀ : ℂ} (hh' : deriv h z₀ ≠ 0) :
    secondDilatation h g z₀ = 0 ↔ deriv g z₀ = 0 := by
  rw [secondDilatation_apply, div_eq_zero_iff]
  exact or_iff_left hh'

/-- At a sense-preserving point `z₀` of `f = h + conj g` (where `h` and `g` are
complex-differentiable at `z₀`), `f` is conformal at `z₀` if and only if its second dilatation
`secondDilatation h g z₀` equals `0`. -/
theorem conformalAt_add_conj_of_isSensePreservingAt_iff {h g : ℂ → ℂ} {z₀ : ℂ}
    (hh : DifferentiableAt ℂ h z₀) (hg : DifferentiableAt ℂ g z₀)
    (hsense : IsSensePreservingAt (fun z ↦ h z + starRingEnd ℂ (g z)) z₀) :
    ConformalAt (fun z ↦ h z + starRingEnd ℂ (g z)) z₀ ↔ secondDilatation h g z₀ = 0 := by
  let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
  have hJ : 0 < ‖deriv h z₀‖ ^ 2 - ‖deriv g z₀‖ ^ 2 := by
    rw [isSensePreservingAt_iff, Complex.complexJacobian_add_conj hh hg] at hsense
    exact hsense
  have hh_norm_pos : 0 < ‖deriv h z₀‖ := by
    by_contra hle
    push Not at hle
    have hh0 : ‖deriv h z₀‖ = 0 := le_antisymm hle (norm_nonneg _)
    nlinarith [sq_nonneg ‖deriv g z₀‖]
  have hh_ne : deriv h z₀ ≠ 0 := norm_pos_iff.mp hh_norm_pos
  have hf_real : DifferentiableAt ℝ f z₀ :=
    (hh.restrictScalars ℝ).add (conjCLE.differentiableAt.comp z₀ (hg.restrictScalars ℝ))
  rw [secondDilatation_eq_zero_iff hh_ne]
  constructor
  · intro hconf
    rw [conformalAt_iff_isConformalMap_fderiv, isConformalMap_iff_is_complex_or_conj_linear]
      at hconf
    rcases hconf.1 with ⟨L, hL⟩ | ⟨L, hL⟩
    · have hf_complex : DifferentiableAt ℂ f z₀ := by
        rw [differentiableAt_iff_restrictScalars ℝ hf_real]
        exact ⟨L, hL⟩
      have hbar0 : Complex.planarWirtingerDerivBar f z₀ = 0 :=
        Complex.planarWirtingerDerivBar_of_differentiableAt hf_complex
      rw [Complex.planarWirtingerDerivBar_add_conj hh hg, map_eq_zero] at hbar0
      exact hbar0
    · exfalso
      have h1 : (fderiv ℝ f z₀ ∘L conjCLE.toContinuousLinearMap) 1 = L 1 := by
        have := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T 1) hL.symm
        simpa using this
      have hI : (fderiv ℝ f z₀ ∘L conjCLE.toContinuousLinearMap) Complex.I = Complex.I * L 1 := by
        have := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T Complex.I) hL.symm
        have hLI : L Complex.I = Complex.I * L 1 := by
          simpa using L.map_smul Complex.I (1 : ℂ)
        simpa [hLI] using this
      have hf1 : fderiv ℝ f z₀ 1 = deriv h z₀ + starRingEnd ℂ (deriv g z₀) := by
        rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
          Complex.planarWirtingerDeriv_add_conj hh hg,
          Complex.planarWirtingerDerivBar_add_conj hh hg]
        simp
      have hfnegI : fderiv ℝ f z₀ (-Complex.I) =
          -Complex.I * deriv h z₀ + Complex.I * starRingEnd ℂ (deriv g z₀) := by
        rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
          Complex.planarWirtingerDeriv_add_conj hh hg,
          Complex.planarWirtingerDerivBar_add_conj hh hg]
        simp only [map_neg, conj_I]
        ring
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
        map_one, conj_I, hf1, hfnegI] at h1 hI
      have hh0 : deriv h z₀ = 0 := by
        have hcomb : -Complex.I * deriv h z₀ + Complex.I * starRingEnd ℂ (deriv g z₀) =
            Complex.I * (deriv h z₀ + starRingEnd ℂ (deriv g z₀)) := hI.trans (by rw [← h1])
        have h2 : (-2 * Complex.I) * deriv h z₀ = 0 := by linear_combination hcomb
        rcases mul_eq_zero.mp h2 with h2I | hh0
        · exfalso
          have : Complex.I = 0 := by linear_combination -h2I / 2
          exact Complex.I_ne_zero this
        · exact hh0
      exact hh_ne hh0
  · intro hg0
    have hbar0 : Complex.planarWirtingerDerivBar f z₀ = 0 := by
      rw [Complex.planarWirtingerDerivBar_add_conj hh hg, hg0, map_zero]
    have hf_complex : DifferentiableAt ℂ f z₀ :=
      (Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero hf_real).mpr hbar0
    have hf_deriv : deriv f z₀ = deriv h z₀ := by
      rw [← Complex.planarWirtingerDeriv_of_differentiableAt hf_complex,
        Complex.planarWirtingerDeriv_add_conj hh hg]
    exact hf_complex.conformalAt (hf_deriv.symm ▸ hh_ne)

/-! ### Section 3: Decomposed harmonic product cross-term and harmonic polynomial carriers -/

/-- The mixed cross-term `h z * conj (G z) + H z * conj (g z)` arising in the product
`(h z + conj (g z)) * (H z + conj (G z))` of two decomposed harmonic mappings. -/
def harmonicCrossTerm (h g H G : ℂ → ℂ) (z : ℂ) : ℂ :=
  h z * starRingEnd ℂ (G z) + H z * starRingEnd ℂ (g z)

/-- Function-level unfolding of `harmonicCrossTerm`. -/
lemma harmonicCrossTerm_def (h g H G : ℂ → ℂ) :
    harmonicCrossTerm h g H G =
      fun z ↦ h z * starRingEnd ℂ (G z) + H z * starRingEnd ℂ (g z) :=
  rfl

/-- Pointwise evaluation of `harmonicCrossTerm`. -/
@[simp, grind =]
lemma harmonicCrossTerm_apply (h g H G : ℂ → ℂ) (z : ℂ) :
    harmonicCrossTerm h g H G z =
      h z * starRingEnd ℂ (G z) + H z * starRingEnd ℂ (g z) :=
  rfl

/-- Algebraic expansion of the product `(h z + conj (g z)) * (H z + conj (G z))` into the manifestly
harmonic part `h z * H z + conj (g z * G z)` plus `harmonicCrossTerm h g H G z`. -/
theorem mul_add_conj_eq_add_harmonicCrossTerm (h g H G : ℂ → ℂ) (z : ℂ) :
    (h z + starRingEnd ℂ (g z)) * (H z + starRingEnd ℂ (G z)) =
      (h z * H z + starRingEnd ℂ (g z * G z)) + harmonicCrossTerm h g H G z := by
  rw [harmonicCrossTerm_apply, map_mul]
  ring

/-- Evaluation `h.eval z + conj (g.eval z)` of a complex-valued harmonic polynomial represented by
analytic polynomial components `(h, g) : Polynomial ℂ × Polynomial ℂ`. -/
noncomputable def evalHarmonicPoly (h g : Polynomial ℂ) (z : ℂ) : ℂ :=
  h.eval z + starRingEnd ℂ (g.eval z)

/-- Function-level unfolding of `evalHarmonicPoly`. -/
lemma evalHarmonicPoly_def (h g : Polynomial ℂ) :
    evalHarmonicPoly h g = fun z ↦ h.eval z + starRingEnd ℂ (g.eval z) :=
  rfl

/-- Pointwise evaluation of `evalHarmonicPoly`. -/
@[simp, grind =]
lemma evalHarmonicPoly_apply (h g : Polynomial ℂ) (z : ℂ) :
    evalHarmonicPoly h g z = h.eval z + starRingEnd ℂ (g.eval z) :=
  rfl

/-- Complex polynomial evaluation `z ↦ p.eval z` is analytic on neighborhoods of any set `Ω`. -/
theorem analyticOnNhd_eval (p : Polynomial ℂ) (Ω : Set ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ p.eval z) Ω :=
  (p.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ Ω)

/-- Every harmonic polynomial `evalHarmonicPoly h g` is harmonic on neighborhoods of any set `Ω`. -/
theorem harmonicOnNhd_evalHarmonicPoly (h g : Polynomial ℂ) (Ω : Set ℂ) :
    InnerProductSpace.HarmonicOnNhd (evalHarmonicPoly h g) Ω := by
  rw [evalHarmonicPoly_def]
  exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (analyticOnNhd_eval h Ω) (analyticOnNhd_eval g Ω)

/-- The degree `max h.degree g.degree : WithBot ℕ` of a complex-valued harmonic polynomial
`evalHarmonicPoly h g`. -/
noncomputable def harmonicPolyDegree (h g : Polynomial ℂ) : WithBot ℕ :=
  max h.degree g.degree

/-- Unfolding lemma for `harmonicPolyDegree`. -/
@[simp, grind =]
lemma harmonicPolyDegree_apply (h g : Polynomial ℂ) :
    harmonicPolyDegree h g = max h.degree g.degree :=
  rfl

/-- Alias for unfolding `harmonicPolyDegree`. -/
lemma harmonicPolyDegree_def (h g : Polynomial ℂ) :
    harmonicPolyDegree h g = max h.degree g.degree :=
  rfl

private lemma infinite_ball_zero_one : (Metric.ball (0 : ℂ) 1).Infinite := by
  intro hfin
  have hinj : Function.Injective (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 2)) := by
    intro m n hmn
    have hm : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    have heq : (m : ℂ) + 2 = (n : ℂ) + 2 := by
      field_simp [hm, hn] at hmn
      linear_combination hmn.symm
    have hmn_c : (m : ℂ) = (n : ℂ) := add_right_cancel heq
    exact Nat.cast_injective hmn_c
  have hrange : Set.range (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 2)) ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨n, rfl⟩
    rw [mem_ball_zero_iff, norm_div, norm_one]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnorm : ‖((n : ℂ) + 2)‖ = (n : ℝ) + 2 := by
      have hcast : ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_of_nonneg (by positivity)]
    rw [hnorm]
    exact div_lt_one (by positivity) |>.mpr (by linarith)
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hrange)

/-- Uniqueness of polynomial components up to an additive constant: if two harmonic polynomials
`evalHarmonicPoly h₁ g₁` and `evalHarmonicPoly h₂ g₂` agree everywhere on `ℂ`, then there exists
`c : ℂ` such that `h₁ = h₂ + C c` and `g₁ = g₂ - C (conj c)`. -/
theorem exists_eq_add_C_of_evalHarmonicPoly_eq {h₁ g₁ h₂ g₂ : Polynomial ℂ}
    (heval : ∀ z : ℂ, evalHarmonicPoly h₁ g₁ z = evalHarmonicPoly h₂ g₂ z) :
    ∃ c : ℂ, h₁ = h₂ + Polynomial.C c ∧ g₁ = g₂ - Polynomial.C (starRingEnd ℂ c) := by
  let c : ℂ := starRingEnd ℂ (g₂.eval 0 - g₁.eval 0)
  let h₂' : Polynomial ℂ := h₂ + Polynomial.C c
  let g₂' : Polynomial ℂ := g₂ - Polynomial.C (starRingEnd ℂ c)
  have hg₀ : g₁.eval 0 = g₂'.eval 0 := by
    simp only [g₂', eval_sub, eval_C, c, conj_conj]
    ring
  have heq_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      h₁.eval z + starRingEnd ℂ (g₁.eval z) = h₂'.eval z + starRingEnd ℂ (g₂'.eval z) := by
    intro z _
    have hz := heval z
    simp only [evalHarmonicPoly_apply] at hz
    simp only [h₂', g₂', eval_add, eval_sub, eval_C, map_sub, conj_conj]
    linear_combination hz
  obtain ⟨hh_on, hg_on⟩ := Complex.eqOn_of_add_conj_eqOn_ball one_pos
    (analyticOnNhd_eval h₁ _) (analyticOnNhd_eval g₁ _)
    (analyticOnNhd_eval h₂' _) (analyticOnNhd_eval g₂' _) hg₀ heq_ball
  have hh_eq : h₁ = h₂' := Polynomial.eq_of_infinite_eval_eq h₁ h₂'
    (infinite_ball_zero_one.mono fun z hz ↦ hh_on hz)
  have hg_eq : g₁ = g₂' := Polynomial.eq_of_infinite_eval_eq g₁ g₂'
    (infinite_ball_zero_one.mono fun z hz ↦ hg_on hz)
  exact ⟨c, hh_eq, hg_eq⟩

private lemma degree_add_C_of_pos {h g : Polynomial ℂ} {c : ℂ}
    (hdeg : (0 : WithBot ℕ) < max h.degree g.degree) :
    max (h + Polynomial.C c).degree (g - Polynomial.C (starRingEnd ℂ c)).degree =
      max h.degree g.degree := by
  have hc1 : (Polynomial.C c).degree ≤ 0 := Polynomial.degree_C_le
  have hc2 : (-Polynomial.C (starRingEnd ℂ c)).degree ≤ 0 := by
    rw [← map_neg]
    exact Polynomial.degree_C_le
  have hsub_eq : g - Polynomial.C (starRingEnd ℂ c) = g + -Polynomial.C (starRingEnd ℂ c) :=
    sub_eq_add_neg _ _
  rw [hsub_eq]
  rcases lt_max_iff.mp hdeg with hh_pos | hg_pos
  · have hh_eq : (h + Polynomial.C c).degree = h.degree :=
      Polynomial.degree_add_eq_left_of_degree_lt (hc1.trans_lt hh_pos)
    rw [hh_eq]
    by_cases hg_pos' : (0 : WithBot ℕ) < g.degree
    · have hg_eq : (g + -Polynomial.C (starRingEnd ℂ c)).degree = g.degree :=
        Polynomial.degree_add_eq_left_of_degree_lt (hc2.trans_lt hg_pos')
      rw [hg_eq]
    · push Not at hg_pos'
      have hg_le : (g + -Polynomial.C (starRingEnd ℂ c)).degree ≤ 0 :=
        (Polynomial.degree_add_le _ _).trans (max_le hg_pos' hc2)
      rw [max_eq_left (hg_le.trans hh_pos.le), max_eq_left (hg_pos'.trans hh_pos.le)]
  · have hg_eq : (g + -Polynomial.C (starRingEnd ℂ c)).degree = g.degree :=
      Polynomial.degree_add_eq_left_of_degree_lt (hc2.trans_lt hg_pos)
    rw [hg_eq]
    by_cases hh_pos' : (0 : WithBot ℕ) < h.degree
    · have hh_eq : (h + Polynomial.C c).degree = h.degree :=
        Polynomial.degree_add_eq_left_of_degree_lt (hc1.trans_lt hh_pos')
      rw [hh_eq]
    · push Not at hh_pos'
      have hh_le : (h + Polynomial.C c).degree ≤ 0 :=
        (Polynomial.degree_add_le _ _).trans (max_le hh_pos' hc1)
      rw [max_eq_right (hh_le.trans hg_pos.le), max_eq_right (hh_pos'.trans hg_pos.le)]

/-- Well-definedness of `harmonicPolyDegree` for non-constant harmonic polynomials: if
`0 < harmonicPolyDegree h₁ g₁` and `evalHarmonicPoly h₁ g₁` agrees everywhere with
`evalHarmonicPoly h₂ g₂`, then `(h₁, g₁)` and `(h₂, g₂)` differ by a conjugate constant pair and
have identical `harmonicPolyDegree`. -/
theorem harmonicPolyDegree_eq_of_evalHarmonicPoly_eq {h₁ g₁ h₂ g₂ : Polynomial ℂ}
    (hdeg : (0 : WithBot ℕ) < harmonicPolyDegree h₁ g₁)
    (heval : ∀ z : ℂ, evalHarmonicPoly h₁ g₁ z = evalHarmonicPoly h₂ g₂ z) :
    (∃ c : ℂ, h₁ = h₂ + Polynomial.C c ∧ g₁ = g₂ - Polynomial.C (starRingEnd ℂ c)) ∧
      harmonicPolyDegree h₁ g₁ = harmonicPolyDegree h₂ g₂ := by
  obtain ⟨c, hh_eq, hg_eq⟩ := exists_eq_add_C_of_evalHarmonicPoly_eq heval
  refine ⟨⟨c, hh_eq, hg_eq⟩, ?_⟩
  have hdeg₂ : (0 : WithBot ℕ) < max h₂.degree g₂.degree := by
    by_contra hle
    push Not at hle
    have hh₂_le : h₂.degree ≤ 0 := (le_max_left _ _).trans hle
    have hg₂_le : g₂.degree ≤ 0 := (le_max_right _ _).trans hle
    have hh₁_le : h₁.degree ≤ 0 := by
      rw [hh_eq]
      exact (Polynomial.degree_add_le _ _).trans (max_le hh₂_le Polynomial.degree_C_le)
    have hg₁_le : g₁.degree ≤ 0 := by
      rw [hg_eq, sub_eq_add_neg, ← map_neg]
      exact (Polynomial.degree_add_le _ _).trans (max_le hg₂_le Polynomial.degree_C_le)
    have hmax_le : harmonicPolyDegree h₁ g₁ ≤ 0 := max_le hh₁_le hg₁_le
    exact not_lt_of_ge hmax_le hdeg
  rw [harmonicPolyDegree_apply, harmonicPolyDegree_apply, hh_eq, hg_eq]
  exact degree_add_C_of_pos hdeg₂

/-! ### Section 4: Wirtinger–Laplacian product characterization and holomorphy criteria -/

/-- Local decomposition of a harmonic function at an interior point: if `IsOpen Ω`, `x ∈ Ω`, and
`HarmonicOnNhd f Ω`, then on some open ball `Metric.ball x R ⊆ Ω` (`0 < R`), `f` decomposes as
`h + conj g` with `h, g` complex-analytic on `Metric.ball x R` and `g x = 0`. -/
private lemma exists_ball_decomp_of_harmonicOnNhd {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : InnerProductSpace.HarmonicOnNhd f Ω) {x : ℂ} (hx : x ∈ Ω) :
    ∃ R > 0, Metric.ball x R ⊆ Ω ∧
      ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball x R) ∧
        AnalyticOnNhd ℂ g (Metric.ball x R) ∧ g x = 0 ∧
        ∀ z ∈ Metric.ball x R, f z = h z + starRingEnd ℂ (g z) := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  obtain ⟨h, g, hh, hg, hgx, hdeq⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball (hf.mono hball)
  exact ⟨R, hR, hball, h, g, hh, hg, hgx, hdeq⟩

/-- If `f : ℂ → ℂ` is harmonic on neighborhoods of an open set `Ω`, then its holomorphic Wirtinger
derivative `Complex.planarWirtingerDeriv f` and the conjugate of its antiholomorphic Wirtinger
derivative `z ↦ conj (Complex.planarWirtingerDerivBar f z)` are both complex-analytic on
neighborhoods of `Ω`. -/
theorem analyticOnNhd_planarWirtingerDeriv_of_harmonicOnNhd {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : InnerProductSpace.HarmonicOnNhd f Ω) :
    AnalyticOnNhd ℂ (Complex.planarWirtingerDeriv f) Ω ∧
      AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (Complex.planarWirtingerDerivBar f z)) Ω := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨R, hR, _, h, g, hh, hg, _, hdeq⟩ := exists_ball_decomp_of_harmonicOnNhd hΩ hf hx
    have hev_f : ∀ᶠ z in 𝓝 x, f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hdeq w hw
    have hev : Complex.planarWirtingerDeriv f =ᶠ[𝓝 x] deriv h := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR), hev_f] with z hz hf_nhds
      rw [hf_nhds.planarWirtingerDeriv,
        Complex.planarWirtingerDeriv_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt]
    exact ((hh x (mem_ball_self hR)).deriv).congr hev.symm
  · obtain ⟨R, hR, _, h, g, hh, hg, _, hdeq⟩ := exists_ball_decomp_of_harmonicOnNhd hΩ hf hx
    have hev_f : ∀ᶠ z in 𝓝 x, f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hdeq w hw
    have hev : (fun z ↦ starRingEnd ℂ (Complex.planarWirtingerDerivBar f z)) =ᶠ[𝓝 x] deriv g := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR), hev_f] with z hz hf_nhds
      rw [hf_nhds.planarWirtingerDerivBar,
        Complex.planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt, conj_conj]
    exact ((hg x (mem_ball_self hR)).deriv).congr hev.symm

private lemma differentiableOn_iff_forall_differentiableAt
    {g : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    DifferentiableOn ℂ g Ω ↔ ∀ z ∈ Ω, DifferentiableAt ℂ g z :=
  ⟨fun hg z hz ↦ (hg z hz).differentiableAt (hΩ.mem_nhds hz),
    fun hg z hz ↦ (hg z hz).differentiableWithinAt⟩

/-- On an open set `Ω`, a harmonic function `f : ℂ → ℂ` is holomorphic (`DifferentiableOn ℂ f Ω`)
if and only if `Complex.planarWirtingerDerivBar f z = 0` for all `z ∈ Ω`. -/
theorem differentiableOn_iff_planarWirtingerDerivBar_eq_zero {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : InnerProductSpace.HarmonicOnNhd f Ω) :
    DifferentiableOn ℂ f Ω ↔ ∀ z ∈ Ω, Complex.planarWirtingerDerivBar f z = 0 := by
  rw [differentiableOn_iff_forall_differentiableAt hΩ]
  refine forall₂_congr fun z hz ↦ ?_
  exact Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero
    ((hf z hz).1.differentiableAt two_ne_zero)

/-- On an open set `Ω`, a harmonic function `f : ℂ → ℂ` is antiholomorphic
(`DifferentiableOn ℂ (fun z ↦ conj (f z)) Ω`) if and only if
`Complex.planarWirtingerDeriv f z = 0` for all `z ∈ Ω`. -/
theorem differentiableOn_conj_iff_planarWirtingerDeriv_eq_zero {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : InnerProductSpace.HarmonicOnNhd f Ω) :
    DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (f z)) Ω ↔
      ∀ z ∈ Ω, Complex.planarWirtingerDeriv f z = 0 := by
  rw [differentiableOn_iff_forall_differentiableAt hΩ]
  refine forall₂_congr fun z hz ↦ ?_
  have hf_real : DifferentiableAt ℝ f z := (hf z hz).1.differentiableAt two_ne_zero
  have hconj_real : DifferentiableAt ℝ (fun w ↦ starRingEnd ℂ (f w)) z :=
    conjCLE.differentiableAt.comp z hf_real
  rw [Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero hconj_real]
  have hbar_conj : Complex.planarWirtingerDerivBar (fun w ↦ starRingEnd ℂ (f w)) z =
      starRingEnd ℂ (Complex.planarWirtingerDeriv f z) := by
    have hcomp : (fun w ↦ starRingEnd ℂ (f w)) = (conj : ℂ → ℂ) ∘ f := rfl
    rw [hcomp,
      Complex.planarWirtingerDerivBar_comp (g := (conj : ℂ → ℂ)) conjCLE.differentiableAt hf_real,
      Complex.planarWirtingerDeriv_conj, Complex.planarWirtingerDerivBar_conj, zero_mul,
      zero_add, one_mul]
  rw [hbar_conj, map_eq_zero]

/-- On an open connected set `Ω`, a harmonic function `f : ℂ → ℂ` is constant on `Ω` if and only if
both `Complex.planarWirtingerDeriv f` and `Complex.planarWirtingerDerivBar f` vanish identically on
`Ω`. -/
theorem eqOn_const_iff_wirtinger_eq_zero {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hf : InnerProductSpace.HarmonicOnNhd f Ω) :
    (∃ c : ℂ, Set.EqOn f (fun _ ↦ c) Ω) ↔
      (∀ z ∈ Ω, Complex.planarWirtingerDeriv f z = 0) ∧
        (∀ z ∈ Ω, Complex.planarWirtingerDerivBar f z = 0) := by
  constructor
  · rintro ⟨c, hc⟩
    have hev : ∀ z ∈ Ω, f =ᶠ[𝓝 z] fun _ ↦ c := fun z hz ↦
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦ hc hw
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [(hev z hz).planarWirtingerDeriv, Complex.planarWirtingerDeriv_const]
    · rw [(hev z hz).planarWirtingerDerivBar, Complex.planarWirtingerDerivBar_const]
  · rintro ⟨hdz, hdzbar⟩
    have hf_holo : DifferentiableOn ℂ f Ω :=
      (differentiableOn_iff_planarWirtingerDerivBar_eq_zero hΩ hf).mpr hdzbar
    have hderiv_zero : Ω.EqOn (deriv f) 0 := fun z hz ↦ by
      have hf_at : DifferentiableAt ℂ f z := hf_holo.differentiableAt (hΩ.mem_nhds hz)
      rw [← Complex.planarWirtingerDeriv_of_differentiableAt hf_at]
      exact hdz z hz
    obtain ⟨c, hc⟩ := hΩ.exists_is_const_of_deriv_eq_zero hΩ_conn.isPreconnected hf_holo
      hderiv_zero
    exact ⟨c, hc⟩

private lemma fderiv_real_of_differentiableAt_complex {A : ℂ → ℂ} {z : ℂ}
    (hA : DifferentiableAt ℂ A z) (v : ℂ) :
    fderiv ℝ A z v = deriv A z * v := by
  rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
    Complex.planarWirtingerDeriv_of_differentiableAt hA,
    Complex.planarWirtingerDerivBar_of_differentiableAt hA, zero_mul, add_zero]

private lemma fderiv_real_conj_of_differentiableAt_complex {B : ℂ → ℂ} {z : ℂ}
    (hB : DifferentiableAt ℂ B z) (v : ℂ) :
    fderiv ℝ (fun w ↦ starRingEnd ℂ (B w)) z v =
      starRingEnd ℂ (deriv B z) * starRingEnd ℂ v := by
  have hcomp : (fun w ↦ starRingEnd ℂ (B w)) = (conj : ℂ → ℂ) ∘ B := rfl
  rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, hcomp,
    Complex.planarWirtingerDeriv_comp (g := (conj : ℂ → ℂ)) conjCLE.differentiableAt
      (hB.restrictScalars ℝ),
    Complex.planarWirtingerDerivBar_comp (g := (conj : ℂ → ℂ)) conjCLE.differentiableAt
      (hB.restrictScalars ℝ),
    Complex.planarWirtingerDeriv_conj, Complex.planarWirtingerDerivBar_conj,
    Complex.planarWirtingerDeriv_of_differentiableAt hB,
    Complex.planarWirtingerDerivBar_of_differentiableAt hB, map_zero]
  ring

private lemma fderiv_mul_conj_apply {A B : ℂ → ℂ} {z : ℂ}
    (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z) (v : ℂ) :
    fderiv ℝ (fun w ↦ A w * starRingEnd ℂ (B w)) z v =
      A z * (starRingEnd ℂ (deriv B z) * starRingEnd ℂ v) +
        starRingEnd ℂ (B z) * (deriv A z * v) := by
  have hA_real : DifferentiableAt ℝ A z := hA.restrictScalars ℝ
  have hB_real : DifferentiableAt ℝ (fun w ↦ starRingEnd ℂ (B w)) z :=
    conjCLE.differentiableAt.comp z (hB.restrictScalars ℝ)
  rw [fderiv_fun_mul hA_real hB_real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_real_conj_of_differentiableAt_complex hB, fderiv_real_of_differentiableAt_complex hA]

/-- Pointwise Laplacian formula for the product of a holomorphic function `A` and the conjugate of
a holomorphic function `B` on an open neighborhood where both are complex-analytic:
`Δ(A * conj B)(y) = 4 * deriv A y * conj (deriv B y)`. -/
private lemma laplacian_mul_conj_eq_four_mul_deriv {A B : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hA : AnalyticOnNhd ℂ A U) (hB : AnalyticOnNhd ℂ B U) {y : ℂ} (hy : y ∈ U) :
    (Δ (fun z ↦ A z * starRingEnd ℂ (B z))) y = 4 * deriv A y * starRingEnd ℂ (deriv B y) := by
  let φ : ℂ → ℂ := fun z ↦ A z * starRingEnd ℂ (B z)
  have hA_y : DifferentiableAt ℂ A y := (hA y hy).differentiableAt
  have hB_y : DifferentiableAt ℂ B y := (hB y hy).differentiableAt
  have hDA_y : DifferentiableAt ℂ (deriv A) y := (hA y hy).deriv.differentiableAt
  have hDB_y : DifferentiableAt ℂ (deriv B) y := (hB y hy).deriv.differentiableAt
  have hφ_contDiff : ContDiffAt ℝ 2 φ y :=
    ((hA y hy).contDiffAt.restrict_scalars ℝ).mul
      (conjCLE.contDiff.contDiffAt.comp y ((hB y hy).contDiffAt.restrict_scalars ℝ))
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ_contDiff.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hiter (v : ℂ) : iteratedFDeriv ℝ 2 φ y ![v, v] =
      fderiv ℝ (fun z ↦ fderiv ℝ φ z v) y v := by
    rw [iteratedFDeriv_two_apply]
    have hclm := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ φ) (u := fun _ : ℂ ↦ v) (x := y)
      hfderiv_diff (differentiableAt_const v)
    have happ := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) hclm
    simpa [fderiv_const] using happ.symm
  have hev_v (v : ℂ) : (fun z ↦ fderiv ℝ φ z v) =ᶠ[𝓝 y]
      fun z ↦ A z * (starRingEnd ℂ (deriv B z) * starRingEnd ℂ v) +
        starRingEnd ℂ (B z) * (deriv A z * v) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact fderiv_mul_conj_apply (hA z hz).differentiableAt (hB z hz).differentiableAt v
  have hsecond (v : ℂ) : fderiv ℝ (fun z ↦ fderiv ℝ φ z v) y v =
      2 * deriv A y * starRingEnd ℂ (deriv B y) * (v * starRingEnd ℂ v) +
        A y * (starRingEnd ℂ (deriv (deriv B) y) * (starRingEnd ℂ v) ^ 2) +
        starRingEnd ℂ (B y) * (deriv (deriv A) y * v ^ 2) := by
    rw [(hev_v v).fderiv_eq]
    have hA_r : DifferentiableAt ℝ A y := hA_y.restrictScalars ℝ
    have hB_r : DifferentiableAt ℝ (fun z ↦ starRingEnd ℂ (B z)) y :=
      conjCLE.differentiableAt.comp y (hB_y.restrictScalars ℝ)
    have hDA_r : DifferentiableAt ℝ (fun z ↦ deriv A z * v) y :=
      (hDA_y.restrictScalars ℝ).mul_const v
    have hDB_r : DifferentiableAt ℝ (fun z ↦ starRingEnd ℂ (deriv B z) * starRingEnd ℂ v) y :=
      (conjCLE.differentiableAt.comp y (hDB_y.restrictScalars ℝ)).mul_const (starRingEnd ℂ v)
    have hterm1 : DifferentiableAt ℝ
        (fun z ↦ A z * (starRingEnd ℂ (deriv B z) * starRingEnd ℂ v)) y := hA_r.mul hDB_r
    have hterm2 : DifferentiableAt ℝ (fun z ↦ starRingEnd ℂ (B z) * (deriv A z * v)) y :=
      hB_r.mul hDA_r
    rw [fderiv_fun_add hterm1 hterm2, fderiv_fun_mul hA_r hDB_r, fderiv_fun_mul hB_r hDA_r]
    have hd1 : fderiv ℝ (fun z ↦ starRingEnd ℂ (deriv B z) * starRingEnd ℂ v) y v =
        (starRingEnd ℂ (deriv (deriv B) y) * starRingEnd ℂ v) * starRingEnd ℂ v := by
      have hconj_DB : DifferentiableAt ℝ (fun z ↦ starRingEnd ℂ (deriv B z)) y :=
        conjCLE.differentiableAt.comp y (hDB_y.restrictScalars ℝ)
      rw [fderiv_mul_const hconj_DB (starRingEnd ℂ v), smul_apply,
        fderiv_real_conj_of_differentiableAt_complex hDB_y, smul_eq_mul]
      ring
    have hd2 : fderiv ℝ (fun z ↦ deriv A z * v) y v =
        (deriv (deriv A) y * v) * v := by
      rw [fderiv_mul_const (hDA_y.restrictScalars ℝ) v, smul_apply,
        fderiv_real_of_differentiableAt_complex hDA_y, smul_eq_mul]
      ring
    simp only [add_apply, smul_apply, smul_eq_mul, hd1, hd2,
      fderiv_real_of_differentiableAt_complex hA_y,
      fderiv_real_conj_of_differentiableAt_complex hB_y]
    ring
  have hlap := congrFun (laplacian_eq_iteratedFDeriv_complexPlane φ) y
  rw [hlap, hiter 1, hiter Complex.I, hsecond 1, hsecond Complex.I]
  simp only [map_one, conj_I]
  ring_nf
  simp only [I_sq]
  ring

/-- Germ-level Laplacian identity: if `AnalyticAt ℂ A x` and `AnalyticAt ℂ B x`, then
`Δ (fun z ↦ A z * conj (B z)) =ᶠ[𝓝 x] fun z ↦ 4 * deriv A z * conj (deriv B z)`. -/
theorem laplacian_mul_conj_of_analyticAt {A B : ℂ → ℂ} {x : ℂ}
    (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) :
    Laplacian.laplacian (fun z ↦ A z * starRingEnd ℂ (B z)) =ᶠ[𝓝 x]
      fun z ↦ 4 * deriv A z * starRingEnd ℂ (deriv B z) := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ A z} ∩ {z : ℂ | AnalyticAt ℂ B z}
  have hU_open : IsOpen U := isOpen_analyticAt ℂ A |>.inter (isOpen_analyticAt ℂ B)
  have hxU : x ∈ U := ⟨hA, hB⟩
  have hA_nhd : AnalyticOnNhd ℂ A U := fun z hz ↦ hz.1
  have hB_nhd : AnalyticOnNhd ℂ B U := fun z hz ↦ hz.2
  filter_upwards [hU_open.mem_nhds hxU] with y hy
  exact laplacian_mul_conj_eq_four_mul_deriv hU_open hA_nhd hB_nhd hy

/-- Harmonicity criterion for `harmonicCrossTerm h g H G` on an open set `Ω` when `h, g, H, G` are
complex-analytic on neighborhoods of `Ω`: `harmonicCrossTerm h g H G` is harmonic on `Ω` if and
only if `deriv h z * conj (deriv G z) + deriv H z * conj (deriv g z) = 0` for all `z ∈ Ω`. -/
theorem harmonicOnNhd_harmonicCrossTerm_iff {h g H G : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω)
    (hH : AnalyticOnNhd ℂ H Ω) (hG : AnalyticOnNhd ℂ G Ω) :
    InnerProductSpace.HarmonicOnNhd (harmonicCrossTerm h g H G) Ω ↔
      ∀ z ∈ Ω, deriv h z * starRingEnd ℂ (deriv G z) +
        deriv H z * starRingEnd ℂ (deriv g z) = 0 := by
  let k₁ : ℂ → ℂ := fun z ↦ h z * starRingEnd ℂ (G z)
  let k₂ : ℂ → ℂ := fun z ↦ H z * starRingEnd ℂ (g z)
  have hk₁_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 k₁ x := fun x hx ↦
    ((hh x hx).contDiffAt.restrict_scalars ℝ).mul
      (conjCLE.contDiff.contDiffAt.comp x ((hG x hx).contDiffAt.restrict_scalars ℝ))
  have hk₂_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 k₂ x := fun x hx ↦
    ((hH x hx).contDiffAt.restrict_scalars ℝ).mul
      (conjCLE.contDiff.contDiffAt.comp x ((hg x hx).contDiffAt.restrict_scalars ℝ))
  have hlap_eq : ∀ x ∈ Ω,
      Δ (harmonicCrossTerm h g H G) =ᶠ[𝓝 x]
        fun z ↦ 4 * (deriv h z * starRingEnd ℂ (deriv G z) +
          deriv H z * starRingEnd ℂ (deriv g z)) := by
    intro x hx
    have hsum : harmonicCrossTerm h g H G = k₁ + k₂ := rfl
    rw [hsum]
    filter_upwards [(hk₁_cd x hx).laplacian_add_nhds (hk₂_cd x hx),
      laplacian_mul_conj_of_analyticAt (hh x hx) (hG x hx),
      laplacian_mul_conj_of_analyticAt (hH x hx) (hg x hx)] with z hz h1 h2
    simp only [Pi.add_apply] at hz
    rw [hz, h1, h2]
    ring
  constructor
  · intro hharm z hz
    have h0 : (Δ (harmonicCrossTerm h g H G)) z = 0 := (hharm z hz).2.eq_of_nhds
    have hval : (Δ (harmonicCrossTerm h g H G)) z =
        4 * (deriv h z * starRingEnd ℂ (deriv G z) +
          deriv H z * starRingEnd ℂ (deriv g z)) := (hlap_eq z hz).eq_of_nhds
    rw [h0] at hval
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hval.symm).resolve_left h4
  · intro hzero x hx
    refine ⟨(hk₁_cd x hx).add (hk₂_cd x hx), ?_⟩
    filter_upwards [hlap_eq x hx, hΩ.mem_nhds hx] with z hz hzΩ
    rw [hz, hzero z hzΩ, mul_zero]
    rfl

/-- Master Wirtinger product harmonicity characterization: for two complex-valued harmonic
functions `f, F : ℂ → ℂ` on an open set `Ω`, their pointwise product `z ↦ f z * F z` is harmonic on
neighborhoods of `Ω` if and only if
`∂_z f(z) * ∂_{\bar z} F(z) + ∂_{\bar z} f(z) * ∂_z F(z) = 0` for all `z ∈ Ω`. -/
theorem harmonicOnNhd_mul_iff_wirtinger {f F : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : InnerProductSpace.HarmonicOnNhd f Ω)
    (hF : InnerProductSpace.HarmonicOnNhd F Ω) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) Ω ↔
      ∀ z ∈ Ω, Complex.planarWirtingerDeriv f z * Complex.planarWirtingerDerivBar F z +
        Complex.planarWirtingerDerivBar f z * Complex.planarWirtingerDeriv F z = 0 := by
  have hball_iff : ∀ {x : ℂ} {R : ℝ}, 0 < R → Metric.ball x R ⊆ Ω →
      (InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) (Metric.ball x R) ↔
        ∀ z ∈ Metric.ball x R,
          Complex.planarWirtingerDeriv f z * Complex.planarWirtingerDerivBar F z +
            Complex.planarWirtingerDerivBar f z * Complex.planarWirtingerDeriv F z = 0) := by
    intro x R _ hball
    let B : Set ℂ := Metric.ball x R
    obtain ⟨h, g, hh, hg, _, hdeq_f⟩ :=
      Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball (hf.mono hball)
    obtain ⟨H, G, hH, hG, _, hdeq_F⟩ :=
      Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball (hF.mono hball)
    have hdiag_harm : InnerProductSpace.HarmonicOnNhd
        (fun z ↦ h z * H z + starRingEnd ℂ (g z * G z)) B :=
      Complex.harmonicOnNhd_add_conj_of_analyticOnNhd (hh.mul hH) (hg.mul hG)
    have hprod_iff_cross : InnerProductSpace.HarmonicOnNhd (fun z ↦ f z * F z) B ↔
        InnerProductSpace.HarmonicOnNhd (harmonicCrossTerm h g H G) B := by
      refine forall₂_congr fun z hz ↦ ?_
      have hev : (fun w ↦ f w * F w) =ᶠ[𝓝 z]
          fun w ↦ (h w * H w + starRingEnd ℂ (g w * G w)) + harmonicCrossTerm h g H G w := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [hdeq_f w hw, hdeq_F w hw, mul_add_conj_eq_add_harmonicCrossTerm]
      rw [harmonicAt_congr_nhds hev]
      refine ⟨fun hsum ↦ ?_, fun hcross ↦ (hdiag_harm z hz).add hcross⟩
      have hsub := hsum.sub (hdiag_harm z hz)
      have heq : (fun w ↦ (h w * H w + starRingEnd ℂ (g w * G w)) + harmonicCrossTerm h g H G w) -
          (fun w ↦ h w * H w + starRingEnd ℂ (g w * G w)) = harmonicCrossTerm h g H G := by
        ext w; simp [Pi.sub_apply]
      rwa [heq] at hsub
    rw [hprod_iff_cross, harmonicOnNhd_harmonicCrossTerm_iff isOpen_ball hh hg hH hG]
    refine forall₂_congr fun z hz ↦ ?_
    have hf_z : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hdeq_f w hw
    have hF_z : F =ᶠ[𝓝 z] fun w ↦ H w + starRingEnd ℂ (G w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hdeq_F w hw
    have hwirt : Complex.planarWirtingerDeriv f z * Complex.planarWirtingerDerivBar F z +
        Complex.planarWirtingerDerivBar f z * Complex.planarWirtingerDeriv F z =
        deriv h z * starRingEnd ℂ (deriv G z) + deriv H z * starRingEnd ℂ (deriv g z) := by
      rw [hf_z.planarWirtingerDeriv, hf_z.planarWirtingerDerivBar,
        hF_z.planarWirtingerDeriv, hF_z.planarWirtingerDerivBar,
        Complex.planarWirtingerDeriv_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt,
        Complex.planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt,
        Complex.planarWirtingerDeriv_add_conj (hH z hz).differentiableAt
          (hG z hz).differentiableAt,
        Complex.planarWirtingerDerivBar_add_conj (hH z hz).differentiableAt
          (hG z hz).differentiableAt]
      ring
    rw [hwirt]
  constructor
  · intro hprod z hz
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
    exact (hball_iff hR hball).mp (hprod.mono hball) z (mem_ball_self hR)
  · intro hall x hx
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    exact (hball_iff hR hball).mpr (fun z hz ↦ hall z (hball hz)) x (mem_ball_self hR)

end Papers.arxiv_2503_08105
