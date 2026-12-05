module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, Kaito Sato, "Spectrally additive
   maps on the positive cones of the Wiener algebra", arXiv:2512.01173,
   https://arxiv.org/abs/2512.01173, DOI: https://doi.org/10.1007/s00013-026-02224-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01173.WienerAlgebra

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Papers.arxiv_2512_01173.RangeRigidity

/-!
# Spectrally Additive Surjections on the Full Wiener Algebra

This module characterizes surjective spectrally additive maps on the full Wiener algebra
$A(\mathbb{T})$ (`wienerCircleSubalgebra`) and on the convolution algebra $\ell_1(\mathbb{Z})$
(`DiscreteConvolution.AddLpOneAlgebra ℤ`), together with their representation as composition
operators along homeomorphisms of `Circle`, proved under standard Lean axioms.

Unlike maps restricted to the positive cone $A(\mathbb{T})_+$, a surjective spectrally additive
map on the full algebra $A(\mathbb{T})$ coincides with an arbitrary unital $\mathbb{C}$-algebra
automorphism of $A(\mathbb{T})$, and the induced homeomorphism $\varphi : \mathbb{T} \simeq_t
\mathbb{T}$ need not be a group isomorphism of $\mathbb{T}$.

## Main declarations

- `Papers.arxiv_2512_01173.exists_eval_eq_comp_of_spectrum_add`: every spectrally additive map
  $T : A(\mathbb{T}) \to A(\mathbb{T})$ acts by pointwise composition along a map
  $\varphi : \mathbb{T} \to \mathbb{T}$.
- `Papers.arxiv_2512_01173.surjective_spectrum_add_iff_algEquiv`: a map
  $T : A(\mathbb{T}) \to A(\mathbb{T})$ is surjective and satisfies
  $\sigma(T(f) + T(g)) = \sigma(f + g)$ for all $f, g \in A(\mathbb{T})$ if and only if $T$ is a
  unital $\mathbb{C}$-algebra automorphism of $A(\mathbb{T})$.
- `Papers.arxiv_2512_01173.existsUnique_homeomorph_of_algEquiv`: every unital
  $\mathbb{C}$-algebra automorphism $e$ of $A(\mathbb{T})$ is represented by a unique
  homeomorphism $\varphi : \mathbb{T} \simeq_t \mathbb{T}$ via $(e(f))(z) = f(\varphi(z))$.
- `Papers.arxiv_2512_01173.lpOne_surjective_spectrum_add_iff_algEquiv`: transport of the
  full-algebra spectral-additivity characterization to `DiscreteConvolution.AddLpOneAlgebra ℤ`.
- `Papers.arxiv_2512_01173.exists_surjective_spectrum_add_homeomorph_not_mulEquiv`: concrete
  antipodal-rotation automorphism witnessing that a surjective spectrally additive map on
  $A(\mathbb{T})$ need not induce a group isomorphism of $\mathbb{T}$.

## Source correspondence

- `arXiv:2512.01173` (`1201.tex`), lines 69–75:
  `surjective_spectrum_add_iff_algEquiv`, `existsUnique_homeomorph_of_algEquiv`,
  `lpOne_surjective_spectrum_add_iff_algEquiv`,
  `exists_surjective_spectrum_add_homeomorph_not_mulEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_01173

open Circle DiscreteConvolution Set
open scoped ComplexConjugate Topology

/-! ### Pointwise evaluation helpers on `wienerCircleSubalgebra` -/

private lemma coe_zero_apply (z : Circle) :
    (((0 : wienerCircleSubalgebra) : C(Circle, ℂ)) z) = 0 := rfl

private lemma coe_one_apply (z : Circle) :
    (((1 : wienerCircleSubalgebra) : C(Circle, ℂ)) z) = 1 := rfl

private lemma coe_add_apply (f g : wienerCircleSubalgebra) (z : Circle) :
    (((f + g : wienerCircleSubalgebra) : C(Circle, ℂ)) z) =
      (f : C(Circle, ℂ)) z + (g : C(Circle, ℂ)) z := rfl

private lemma coe_sub_apply (f g : wienerCircleSubalgebra) (z : Circle) :
    (((f - g : wienerCircleSubalgebra) : C(Circle, ℂ)) z) =
      (f : C(Circle, ℂ)) z - (g : C(Circle, ℂ)) z := rfl

private lemma coe_neg_apply (f : wienerCircleSubalgebra) (z : Circle) :
    (((-f : wienerCircleSubalgebra) : C(Circle, ℂ)) z) = -(f : C(Circle, ℂ)) z := rfl

private lemma coe_mul_apply (f g : wienerCircleSubalgebra) (z : Circle) :
    (((f * g : wienerCircleSubalgebra) : C(Circle, ℂ)) z) =
      (f : C(Circle, ℂ)) z * (g : C(Circle, ℂ)) z := rfl

private lemma coe_smul_apply (c : ℂ) (f : wienerCircleSubalgebra) (z : Circle) :
    (((c • f : wienerCircleSubalgebra) : C(Circle, ℂ)) z) = c * (f : C(Circle, ℂ)) z := rfl

private lemma coe_algebraMap_apply (c : ℂ) (z : Circle) :
    (((algebraMap ℂ wienerCircleSubalgebra c : wienerCircleSubalgebra) : C(Circle, ℂ)) z) = c :=
  rfl

/-! ### Oddness, range preservation, and unimodular homogeneity -/

private lemma range_add_eq {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f g : wienerCircleSubalgebra) :
    Set.range (fun z : Circle ↦ ((T f + T g : wienerCircleSubalgebra) : C(Circle, ℂ)) z) =
      Set.range (fun z : Circle ↦ ((f + g : wienerCircleSubalgebra) : C(Circle, ℂ)) z) := by
  rw [← spectrum_wienerCircleSubalgebra_eq_range,
    ← spectrum_wienerCircleSubalgebra_eq_range, hT_spec]

private lemma exists_eval_add_eq {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f g : wienerCircleSubalgebra) (ζ : Circle) :
    ∃ z : Circle, (T f : C(Circle, ℂ)) ζ + (T g : C(Circle, ℂ)) ζ =
      (f : C(Circle, ℂ)) z + (g : C(Circle, ℂ)) z := by
  have hmem : ((T f + T g : wienerCircleSubalgebra) : C(Circle, ℂ)) ζ ∈
      Set.range (fun z : Circle ↦ ((f + g : wienerCircleSubalgebra) : C(Circle, ℂ)) z) :=
    range_add_eq hT_spec f g ▸ mem_range_self ζ
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz.symm⟩

private lemma map_neg_of_spectrum_add {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f : wienerCircleSubalgebra) :
    T (-f) = -T f := by
  ext z
  obtain ⟨w, hw⟩ := exists_eval_add_eq hT_spec f (-f) z
  rw [coe_neg_apply] at hw
  change (T (-f) : C(Circle, ℂ)) z = -(T f : C(Circle, ℂ)) z
  linear_combination hw

private lemma map_zero_of_spectrum_add {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g)) :
    T 0 = 0 := by
  have hneg := map_neg_of_spectrum_add hT_spec 0
  rw [neg_zero] at hneg
  ext z
  have hz : (T 0 : C(Circle, ℂ)) z = -(T 0 : C(Circle, ℂ)) z :=
    congrArg (fun g : wienerCircleSubalgebra ↦ (g : C(Circle, ℂ)) z) hneg
  change (T 0 : C(Circle, ℂ)) z = 0
  linear_combination hz / 2

private lemma range_apply_eq {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f : wienerCircleSubalgebra) :
    Set.range (fun z : Circle ↦ (T f : C(Circle, ℂ)) z) =
      Set.range (fun z : Circle ↦ (f : C(Circle, ℂ)) z) := by
  have hspec := hT_spec f 0
  rw [map_zero_of_spectrum_add hT_spec, add_zero, add_zero,
    spectrum_wienerCircleSubalgebra_eq_range, spectrum_wienerCircleSubalgebra_eq_range] at hspec
  exact hspec

private lemma exists_eval_eq {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f : wienerCircleSubalgebra) (ζ : Circle) :
    ∃ z : Circle, (T f : C(Circle, ℂ)) ζ = (f : C(Circle, ℂ)) z := by
  obtain ⟨z, hz⟩ := range_apply_eq hT_spec f ▸ mem_range_self ζ
  exact ⟨z, hz.symm⟩

private lemma exists_eval_sub_eq {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f g : wienerCircleSubalgebra) (ζ : Circle) :
    ∃ z : Circle, (T f : C(Circle, ℂ)) ζ - (T g : C(Circle, ℂ)) ζ =
      (f : C(Circle, ℂ)) z - (g : C(Circle, ℂ)) z := by
  obtain ⟨z, hz⟩ := exists_eval_add_eq hT_spec f (-g) ζ
  rw [map_neg_of_spectrum_add hT_spec, coe_neg_apply, coe_neg_apply,
    ← sub_eq_add_neg, ← sub_eq_add_neg] at hz
  exact ⟨z, hz⟩

private lemma norm_apply_smul_unimodular {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    {u : wienerCircleSubalgebra} (hu : ∀ z : Circle, ‖(u : C(Circle, ℂ)) z‖ = 1)
    (c : ℂ) (ζ : Circle) :
    ‖(T (c • u) : C(Circle, ℂ)) ζ‖ = ‖c‖ := by
  obtain ⟨z, hz⟩ := exists_eval_eq hT_spec (c • u) ζ
  rw [hz, coe_smul_apply, norm_mul, hu z, mul_one]

private lemma norm_apply_unimodular {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    {u : wienerCircleSubalgebra} (hu : ∀ z : Circle, ‖(u : C(Circle, ℂ)) z‖ = 1) (ζ : Circle) :
    ‖(T u : C(Circle, ℂ)) ζ‖ = 1 := by
  have h := norm_apply_smul_unimodular hT_spec hu 1 ζ
  rwa [one_smul, norm_one] at h

private lemma mul_star_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : w * star w = 1 := by
  have hnsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  rw [Complex.star_def, Complex.mul_conj, hnsq, Complex.ofReal_one]

private lemma star_mul_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : star w * w = 1 := by
  rw [mul_comm, mul_star_of_norm_eq_one hw]

private lemma map_natCast_smul_unimodular {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    {u : wienerCircleSubalgebra} (hu : ∀ z : Circle, ‖(u : C(Circle, ℂ)) z‖ = 1) :
    ∀ k : ℕ, T ((k : ℂ) • u) = (k : ℂ) • T u
  | 0 => by rw [Nat.cast_zero, zero_smul, zero_smul]; exact map_zero_of_spectrum_add hT_spec
  | 1 => by rw [Nat.cast_one, one_smul, one_smul]
  | n + 2 => by
    let m : ℕ := n + 1
    have ih : T ((m : ℂ) • u) = (m : ℂ) • T u := map_natCast_smul_unimodular hT_spec hu m
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    change T (((m + 1 : ℕ) : ℂ) • u) = ((m + 1 : ℕ) : ℂ) • T u
    ext ζ
    let a : ℂ := (T (((m + 1 : ℕ) : ℂ) • u) : C(Circle, ℂ)) ζ
    let w : ℂ := (T u : C(Circle, ℂ)) ζ
    have hw_norm : ‖w‖ = 1 := norm_apply_unimodular hT_spec hu ζ
    have ha_norm : ‖a‖ = (m : ℝ) + 1 := by
      change ‖(T (((m + 1 : ℕ) : ℂ) • u) : C(Circle, ℂ)) ζ‖ = (m : ℝ) + 1
      rw [norm_apply_smul_unimodular hT_spec hu, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hsub_norm : ‖a - (m : ℂ) * w‖ = 1 := by
      obtain ⟨z, hz⟩ := exists_eval_sub_eq hT_spec (((m + 1 : ℕ) : ℂ) • u) ((m : ℂ) • u) ζ
      rw [ih, coe_smul_apply, coe_smul_apply, coe_smul_apply] at hz
      have hdiff : (((m + 1 : ℕ) : ℂ) * (u : C(Circle, ℂ)) z -
          (m : ℂ) * (u : C(Circle, ℂ)) z) = (u : C(Circle, ℂ)) z := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      change ‖(T (((m + 1 : ℕ) : ℂ) • u) : C(Circle, ℂ)) ζ - (m : ℂ) * (T u : C(Circle, ℂ)) ζ‖ = 1
      rw [hz, hdiff, hu z]
    let ξ : ℂ := a * star w
    have hξ_norm : ‖ξ‖ = (m : ℝ) + 1 := by
      change ‖a * star w‖ = (m : ℝ) + 1
      rw [norm_mul, norm_star, ha_norm, hw_norm, mul_one]
    have hξ_sub_norm : ‖ξ - (m : ℂ)‖ = 1 := by
      have hξ_sub_eq : (a - (m : ℂ) * w) * star w = ξ - (m : ℂ) := by
        change (a - (m : ℂ) * w) * star w = a * star w - (m : ℂ)
        rw [sub_mul, mul_assoc, mul_star_of_norm_eq_one hw_norm, mul_one]
      rw [← hξ_sub_eq, norm_mul, norm_star, hsub_norm, hw_norm, mul_one]
    have hsq1 : ξ.re * ξ.re + ξ.im * ξ.im = ((m : ℝ) + 1) ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hξ_norm]
    have hsq2 : (ξ.re - (m : ℝ)) * (ξ.re - (m : ℝ)) + ξ.im * ξ.im = 1 := by
      have hnsq : Complex.normSq (ξ - (m : ℂ)) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hξ_sub_norm, one_pow]
      simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
        Complex.natCast_im, sub_zero] using hnsq
    have hξ_re : ξ.re = (m : ℝ) + 1 := by nlinarith
    have hξ_eq : ξ = ((m + 1 : ℕ) : ℂ) := by
      apply Complex.ext
      · rw [hξ_re, Complex.natCast_re]; push_cast; ring
      · rw [show ξ.im = 0 by nlinarith, Complex.natCast_im]
    calc
      a = a * (star w * w) := by rw [star_mul_of_norm_eq_one hw_norm, mul_one]
      _ = ξ * w := by rw [← mul_assoc]
      _ = ((m + 1 : ℕ) : ℂ) * w := by rw [hξ_eq]

/-! ### Conjugate pairing of rotated coordinate monomials -/

private def rotMonomialPos (α : Circle) : wienerCircleSubalgebra := (α : ℂ) • circleMonomial 1

private def rotMonomialNeg (α : Circle) : wienerCircleSubalgebra :=
  ((α⁻¹ : Circle) : ℂ) • circleMonomial (-1)

private lemma coe_rotMonomialPos_apply (α z : Circle) :
    ((rotMonomialPos α : wienerCircleSubalgebra) : C(Circle, ℂ)) z = ((α * z : Circle) : ℂ) := by
  change (((α : ℂ) • circleMonomial 1 : wienerCircleSubalgebra) : C(Circle, ℂ)) z = _
  rw [coe_smul_apply, coe_circleMonomial_apply, zpow_one, Circle.coe_mul]

private lemma coe_rotMonomialNeg_apply (α z : Circle) :
    ((rotMonomialNeg α : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      star ((α * z : Circle) : ℂ) := by
  change ((((α⁻¹ : Circle) : ℂ) • circleMonomial (-1) : wienerCircleSubalgebra) :
    C(Circle, ℂ)) z = _
  rw [coe_smul_apply, coe_circleMonomial_apply, zpow_neg_one, ← Circle.coe_inv, ← Circle.coe_mul,
    ← mul_inv, Circle.coe_inv_eq_conj, Complex.star_def]

private lemma norm_rotMonomialPos (α z : Circle) :
    ‖((rotMonomialPos α : wienerCircleSubalgebra) : C(Circle, ℂ)) z‖ = 1 := by
  rw [coe_rotMonomialPos_apply, Circle.norm_coe]

private lemma norm_rotMonomialNeg (α z : Circle) :
    ‖((rotMonomialNeg α : wienerCircleSubalgebra) : C(Circle, ℂ)) z‖ = 1 := by
  rw [coe_rotMonomialNeg_apply, norm_star, Circle.norm_coe]

private lemma apply_rotMonomialNeg_eq_star {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (α ζ : Circle) :
    (T (rotMonomialNeg α) : C(Circle, ℂ)) ζ = star ((T (rotMonomialPos α) : C(Circle, ℂ)) ζ) := by
  let z₀ : ℂ := (T (rotMonomialPos α) : C(Circle, ℂ)) ζ
  let w₀ : ℂ := (T (rotMonomialNeg α) : C(Circle, ℂ)) ζ
  have hz₀_sq : z₀.re * z₀.re + z₀.im * z₀.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      norm_apply_unimodular hT_spec (norm_rotMonomialPos α) ζ, one_pow]
  have hw₀_sq : w₀.re * w₀.re + w₀.im * w₀.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      norm_apply_unimodular hT_spec (norm_rotMonomialNeg α) ζ, one_pow]
  obtain ⟨z₁, hz₁⟩ := exists_eval_add_eq hT_spec (rotMonomialPos α) (rotMonomialNeg α) ζ
  rw [coe_rotMonomialPos_apply, coe_rotMonomialNeg_apply] at hz₁
  have him : w₀.im = -z₀.im := by
    have him_eq := congrArg Complex.im hz₁
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im] at him_eq
    linarith
  have hT2 : T ((2 : ℂ) • rotMonomialPos α) = (2 : ℂ) • T (rotMonomialPos α) := by
    simpa using map_natCast_smul_unimodular hT_spec (norm_rotMonomialPos α) 2
  obtain ⟨z₂, hz₂⟩ := exists_eval_add_eq hT_spec ((2 : ℂ) • rotMonomialPos α) (rotMonomialNeg α) ζ
  rw [hT2, coe_smul_apply, coe_smul_apply, coe_rotMonomialPos_apply,
    coe_rotMonomialNeg_apply] at hz₂
  let η : ℂ := ((α * z₂ : Circle) : ℂ)
  have hη_sq : η.re * η.re + η.im * η.im = 1 := by
    simpa only [Complex.normSq_apply] using Circle.normSq_coe (α * z₂)
  have hre2 : 2 * z₀.re + w₀.re = 3 * η.re := by
    have h := congrArg Complex.re hz₂
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.star_def, Complex.conj_re] at h
    linarith
  have him2 : 2 * z₀.im + w₀.im = η.im := by
    have h := congrArg Complex.im hz₂
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.star_def, Complex.conj_im] at h
    linarith
  have nell : (2 * z₀.re + w₀.re) ^ 2 + 9 * z₀.im ^ 2 = 9 := by
    rw [hre2, ← show η.im = z₀.im by linarith]
    linear_combination 9 * hη_sq
  have hre_sq : w₀.re ^ 2 = z₀.re ^ 2 := by
    rw [him] at hw₀_sq
    linear_combination hw₀_sq - hz₀_sq
  have hre : w₀.re = z₀.re := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with hpos | hneg
    · exact hpos
    · nlinarith
  exact Complex.ext (by simpa [Complex.star_def] using hre) (by simpa [Complex.star_def] using him)

/-! ### Pointwise composition via asymptotic range perturbation -/

private def rotEvalPoint {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (α ζ : Circle) : Circle :=
  ⟨(T (rotMonomialPos α) : C(Circle, ℂ)) ζ,
    mem_sphere_zero_iff_norm.mpr (norm_apply_unimodular hT_spec (norm_rotMonomialPos α) ζ)⟩

private lemma coe_rotEvalPoint {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (α ζ : Circle) :
    ((rotEvalPoint hT_spec α ζ : Circle) : ℂ) = (T (rotMonomialPos α) : C(Circle, ℂ)) ζ := rfl

private def mulLeftHomeomorph (α : Circle) : Circle ≃ₜ Circle where
  toFun z := α * z
  invFun z := α⁻¹ * z
  left_inv z := inv_mul_cancel_left α z
  right_inv z := mul_inv_cancel_left α z
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private def mulLeftInvHomeomorph (α : Circle) : Circle ≃ₜ Circle where
  toFun z := (α * z)⁻¹
  invFun z := α⁻¹ * z⁻¹
  left_inv z := by change α⁻¹ * ((α * z)⁻¹)⁻¹ = z; rw [inv_inv, inv_mul_cancel_left]
  right_inv z := by change (α * (α⁻¹ * z⁻¹))⁻¹ = z; rw [mul_inv_cancel_left, inv_inv]
  continuous_toFun := (continuous_const.mul continuous_id).inv
  continuous_invFun := continuous_const.mul continuous_inv

private lemma re_sub_mul_conj_rotEvalPoint {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f : wienerCircleSubalgebra) (α ζ : Circle) :
    (((T f : C(Circle, ℂ)) ζ - (f : C(Circle, ℂ)) (α⁻¹ * rotEvalPoint hT_spec α ζ)) *
      star ((rotEvalPoint hT_spec α ζ : Circle) : ℂ)).re = 0 := by
  let p : Circle := rotEvalPoint hT_spec α ζ
  have hu_z₀ : mulLeftHomeomorph α (α⁻¹ * p) = p := mul_inv_cancel_left α p
  have hpert := re_sub_mul_conj_eq_zero_of_pt_perturbation
    (w₀ := (T f : C(Circle, ℂ)) ζ) (g := (f : C(Circle, ℂ))) (mulLeftHomeomorph α) (α⁻¹ * p) ?_
  · rwa [hu_z₀] at hpert
  · intro k
    obtain ⟨w, hw⟩ := exists_eval_add_eq hT_spec f (((k + 1 : ℕ) : ℂ) • rotMonomialPos α) ζ
    rw [map_natCast_smul_unimodular hT_spec (norm_rotMonomialPos α) (k + 1),
      coe_smul_apply, coe_smul_apply, coe_rotMonomialPos_apply] at hw
    exact ⟨w, by rwa [hu_z₀]⟩

private lemma re_sub_mul_rotEvalPoint {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f : wienerCircleSubalgebra) (α ζ : Circle) :
    (((T f : C(Circle, ℂ)) ζ - (f : C(Circle, ℂ)) (α⁻¹ * rotEvalPoint hT_spec α ζ)) *
      ((rotEvalPoint hT_spec α ζ : Circle) : ℂ)).re = 0 := by
  let p : Circle := rotEvalPoint hT_spec α ζ
  have hu_z₀ : mulLeftInvHomeomorph α (α⁻¹ * p) = p⁻¹ := by
    change (α * (α⁻¹ * p))⁻¹ = p⁻¹; rw [mul_inv_cancel_left]
  have hstar_z₀ : star ((mulLeftInvHomeomorph α (α⁻¹ * p) : Circle) : ℂ) = (p : ℂ) := by
    rw [hu_z₀, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
  have hpert := re_sub_mul_conj_eq_zero_of_pt_perturbation
    (w₀ := (T f : C(Circle, ℂ)) ζ) (g := (f : C(Circle, ℂ))) (mulLeftInvHomeomorph α) (α⁻¹ * p) ?_
  · rwa [hstar_z₀] at hpert
  · intro k
    obtain ⟨w, hw⟩ := exists_eval_add_eq hT_spec f (((k + 1 : ℕ) : ℂ) • rotMonomialNeg α) ζ
    rw [map_natCast_smul_unimodular hT_spec (norm_rotMonomialNeg α) (k + 1),
      coe_smul_apply, coe_smul_apply, coe_rotMonomialNeg_apply] at hw
    refine ⟨w, ?_⟩
    have hw_coe : ((mulLeftInvHomeomorph α w : Circle) : ℂ) = star ((α * w : Circle) : ℂ) := by
      change (((α * w)⁻¹ : Circle) : ℂ) = star ((α * w : Circle) : ℂ)
      rw [Circle.coe_inv_eq_conj, Complex.star_def]
    have hz₀_coe : ((mulLeftInvHomeomorph α (α⁻¹ * p) : Circle) : ℂ) =
        (T (rotMonomialNeg α) : C(Circle, ℂ)) ζ := by
      rw [hu_z₀, Circle.coe_inv_eq_conj, ← Complex.star_def, coe_rotEvalPoint,
        apply_rotMonomialNeg_eq_star hT_spec α ζ]
    rwa [hw_coe, hz₀_coe]

private lemma apply_eq_eval_of_re_im_ne_zero {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f : wienerCircleSubalgebra) {α ζ : Circle}
    (hre : ((rotEvalPoint hT_spec α ζ : Circle) : ℂ).re ≠ 0)
    (him : ((rotEvalPoint hT_spec α ζ : Circle) : ℂ).im ≠ 0) :
    (T f : C(Circle, ℂ)) ζ = (f : C(Circle, ℂ)) (α⁻¹ * rotEvalPoint hT_spec α ζ) := by
  let d : ℂ := (T f : C(Circle, ℂ)) ζ - (f : C(Circle, ℂ)) (α⁻¹ * rotEvalPoint hT_spec α ζ)
  let q : ℂ := ((rotEvalPoint hT_spec α ζ : Circle) : ℂ)
  have eq1 : d.re * q.re + d.im * q.im = 0 := by
    simpa only [d, q, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add] using re_sub_mul_conj_rotEvalPoint hT_spec f α ζ
  have eq2 : d.re * q.re - d.im * q.im = 0 := by
    simpa only [d, q, Complex.mul_re] using re_sub_mul_rotEvalPoint hT_spec f α ζ
  have hd_re : d.re = 0 := (mul_eq_zero.mp (by linarith : d.re * q.re = 0)).resolve_right hre
  have hd_im : d.im = 0 := (mul_eq_zero.mp (by linarith : d.im * q.im = 0)).resolve_right him
  exact sub_eq_zero.mp (Complex.ext hd_re hd_im)

private lemma axis_cases_of_circle {q : Circle} (h : (q : ℂ).re = 0 ∨ (q : ℂ).im = 0) :
    (q : ℂ) = 1 ∨ (q : ℂ) = -1 ∨ (q : ℂ) = Complex.I ∨ (q : ℂ) = -Complex.I := by
  have hsq : (q : ℂ).re * (q : ℂ).re + (q : ℂ).im * (q : ℂ).im = 1 := by
    simpa only [Complex.normSq_apply] using Circle.normSq_coe q
  rcases h with hre0 | him0
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (q : ℂ).im ^ 2 = 1 ^ 2) with h1 | hm1
    · exact Or.inr (Or.inr (Or.inl (Complex.ext (by simp [hre0]) (by simp [h1]))))
    · exact Or.inr (Or.inr (Or.inr (Complex.ext (by simp [hre0]) (by simp [hm1]))))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (q : ℂ).re ^ 2 = 1 ^ 2) with h1 | hm1
    · exact Or.inl (Complex.ext (by simp [h1]) (by simp [him0]))
    · exact Or.inr (Or.inl (Complex.ext (by simp [hm1]) (by simp [him0])))

private lemma rotEvalPoint_shift_of_axis {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    {ζ : Circle}
    (haxis : ((rotEvalPoint hT_spec 1 ζ : Circle) : ℂ).re = 0 ∨
      ((rotEvalPoint hT_spec 1 ζ : Circle) : ℂ).im = 0) :
    rotEvalPoint hT_spec (Circle.exp (1 / 2)) ζ =
        Circle.exp (1 / 2) * rotEvalPoint hT_spec 1 ζ ∧
      ((rotEvalPoint hT_spec (Circle.exp (1 / 2)) ζ : Circle) : ℂ).re ≠ 0 ∧
      ((rotEvalPoint hT_spec (Circle.exp (1 / 2)) ζ : Circle) : ℂ).im ≠ 0 := by
  let α : Circle := Circle.exp (1 / 2)
  let β : Circle := Circle.exp (1 / 4)
  have hβ_sq : β * β = α := by
    rw [← Circle.exp_add, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  let c : ℝ := Real.cos (1 / 4)
  let s : ℝ := Real.sin (1 / 4)
  have hc_pos : 0 < c := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.two_le_pi]
  have hs_pos : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
  have hc2s2 : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (1 / 4)
  have hα_re_pos : 0 < (α : ℂ).re := by
    have hre : (α : ℂ).re = Real.cos (1 / 2) := by
      change (Circle.exp (1 / 2) : ℂ).re = Real.cos (1 / 2)
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.two_le_pi]
  have hα_im_pos : 0 < (α : ℂ).im := by
    have him : (α : ℂ).im = Real.sin (1 / 2) := by
      change (Circle.exp (1 / 2) : ℂ).im = Real.sin (1 / 2)
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
  let q₁ : ℂ := ((rotEvalPoint hT_spec 1 ζ : Circle) : ℂ)
  let qα : ℂ := ((rotEvalPoint hT_spec α ζ : Circle) : ℂ)
  have hq₁_norm : ‖q₁‖ = 1 := Circle.norm_coe _
  have hqα_norm : ‖qα‖ = 1 := Circle.norm_coe _
  obtain ⟨z₁, hz₁⟩ := exists_eval_sub_eq hT_spec (rotMonomialPos α) (rotMonomialPos 1) ζ
  rw [coe_rotMonomialPos_apply, coe_rotMonomialPos_apply, one_mul, Circle.coe_mul] at hz₁
  let u : ℂ := qα * star q₁
  have hu_sq : u.re * u.re + u.im * u.im = 1 := by
    have hnsq : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, norm_star, hqα_norm, hq₁_norm, mul_one, one_pow]
    simpa only [Complex.normSq_apply] using hnsq
  have hα_sq : (α : ℂ).re * (α : ℂ).re + (α : ℂ).im * (α : ℂ).im = 1 := by
    simpa only [Complex.normSq_apply] using Circle.normSq_coe α
  have hu_sub : Complex.normSq (u - 1) = Complex.normSq ((α : ℂ) - 1) := by
    have hu1 : (qα - q₁) * star q₁ = u - 1 := by
      change (qα - q₁) * star q₁ = qα * star q₁ - 1
      rw [sub_mul, mul_star_of_norm_eq_one hq₁_norm]
    have hq_diff : qα - q₁ = ((α : ℂ) - 1) * (z₁ : ℂ) := by
      change (T (rotMonomialPos α) : C(Circle, ℂ)) ζ - (T (rotMonomialPos 1) : C(Circle, ℂ)) ζ = _
      linear_combination hz₁
    have hnsq1 : Complex.normSq (star q₁) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_star, hq₁_norm, one_pow]
    rw [← hu1, map_mul, hnsq1, mul_one, hq_diff, map_mul, Circle.normSq_coe, mul_one]
  have hu_re : u.re = (α : ℂ).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hu_sub
    linarith
  have hu_cases : u = (α : ℂ) ∨ u = star (α : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : u.im ^ 2 = (α : ℂ).im ^ 2) with hp | hn
    · exact Or.inl (Complex.ext hu_re hp)
    · exact Or.inr (Complex.ext (by simpa [Complex.star_def] using hu_re)
        (by simpa [Complex.star_def] using hn))
  obtain ⟨z₂, hz₂⟩ := exists_eval_add_eq hT_spec (rotMonomialPos α) (rotMonomialNeg 1) ζ
  rw [coe_rotMonomialPos_apply, coe_rotMonomialNeg_apply, one_mul,
    apply_rotMonomialNeg_eq_star hT_spec 1 ζ] at hz₂
  have him_zero : ((qα + star q₁) * star (β : ℂ)).im = 0 := by
    have hprod :
        ((((α * z₂ : Circle) : ℂ) + star (z₂ : ℂ)) * star (β : ℂ)) =
          ((β * z₂ : Circle) : ℂ) + star ((β * z₂ : Circle) : ℂ) := by
      have hβ_norm : ‖(β : ℂ)‖ = 1 := Circle.norm_coe β
      rw [← hβ_sq, Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, add_mul, star_mul']
      have h1 : (β : ℂ) * (β : ℂ) * (z₂ : ℂ) * star (β : ℂ) = (β : ℂ) * (z₂ : ℂ) := by
        calc
          (β : ℂ) * (β : ℂ) * (z₂ : ℂ) * star (β : ℂ) =
              ((β : ℂ) * (z₂ : ℂ)) * ((β : ℂ) * star (β : ℂ)) := by ring
          _ = (β : ℂ) * (z₂ : ℂ) := by rw [mul_star_of_norm_eq_one hβ_norm, mul_one]
      rw [h1]; ring
    have hz₂_eq : qα + star q₁ = ((α * z₂ : Circle) : ℂ) + star (z₂ : ℂ) := hz₂
    rw [hz₂_eq, hprod, Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]
  have hβ_coe : (β : ℂ) = (c : ℂ) + (s : ℂ) * Complex.I := by
    change (Circle.exp (1 / 4) : ℂ) = (c : ℂ) + (s : ℂ) * Complex.I
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hα_coe : (α : ℂ) = (β : ℂ) * (β : ℂ) := by rw [← hβ_sq, Circle.coe_mul]
  have hqα_u : qα = u * q₁ := by
    calc
      qα = qα * (star q₁ * q₁) := by rw [star_mul_of_norm_eq_one hq₁_norm, mul_one]
      _ = u * q₁ := by rw [← mul_assoc]
  have hu_eq_α : u = (α : ℂ) := by
    rcases hu_cases with hok | hbad
    · exact hok
    · exfalso
      rw [hqα_u, hbad, hα_coe, hβ_coe] at him_zero
      have hc2s_pos : 0 < c ^ 2 * s := by positivity
      have hcs2_pos : 0 < c * s ^ 2 := by positivity
      rcases axis_cases_of_circle haxis with h1 | hm1 | hI | hmI
      · change q₁ = 1 at h1; rw [h1] at him_zero; simp at him_zero
        linarith [show 4 * (c ^ 2 * s) = 0 by linear_combination s * hc2s2 - him_zero]
      · change q₁ = -1 at hm1; rw [hm1] at him_zero; simp at him_zero
        linarith [show 4 * (c ^ 2 * s) = 0 by linear_combination s * hc2s2 + him_zero]
      · change q₁ = Complex.I at hI; rw [hI] at him_zero; simp at him_zero
        linarith [show 4 * (c * s ^ 2) = 0 by linear_combination c * hc2s2 - him_zero]
      · change q₁ = -Complex.I at hmI; rw [hmI] at him_zero; simp at him_zero
        linarith [show 4 * (c * s ^ 2) = 0 by linear_combination c * hc2s2 + him_zero]
  have hp_eq : rotEvalPoint hT_spec α ζ = α * rotEvalPoint hT_spec 1 ζ :=
    Circle.coe_injective (by rw [Circle.coe_mul]; exact hqα_u.trans (by rw [hu_eq_α]))
  refine ⟨hp_eq, ?_, ?_⟩ <;> rw [hp_eq, Circle.coe_mul]
  · rcases axis_cases_of_circle haxis with h1 | hm1 | hI | hmI
    · rw [h1, mul_one]; exact hα_re_pos.ne'
    · rw [hm1, mul_neg_one, Complex.neg_re, neg_ne_zero]; exact hα_re_pos.ne'
    · rw [hI]; simp [hα_im_pos.ne']
    · rw [hmI]; simp [hα_im_pos.ne']
  · rcases axis_cases_of_circle haxis with h1 | hm1 | hI | hmI
    · rw [h1, mul_one]; exact hα_im_pos.ne'
    · rw [hm1, mul_neg_one, Complex.neg_im, neg_ne_zero]; exact hα_im_pos.ne'
    · rw [hI]; simp [hα_re_pos.ne']
    · rw [hmI]; simp [hα_re_pos.ne']

private lemma eval_eq_rotEvalPoint_one {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g))
    (f : wienerCircleSubalgebra) (ζ : Circle) :
    (T f : C(Circle, ℂ)) ζ = (f : C(Circle, ℂ)) (rotEvalPoint hT_spec 1 ζ) := by
  by_cases hcs :
      ((rotEvalPoint hT_spec 1 ζ : Circle) : ℂ).re ≠ 0 ∧
        ((rotEvalPoint hT_spec 1 ζ : Circle) : ℂ).im ≠ 0
  · have h := apply_eq_eval_of_re_im_ne_zero hT_spec f hcs.1 hcs.2
    rwa [inv_one, one_mul] at h
  · obtain ⟨hp_eq, hre_ne, him_ne⟩ := rotEvalPoint_shift_of_axis (ζ := ζ) hT_spec (by tauto)
    have h := apply_eq_eval_of_re_im_ne_zero hT_spec f hre_ne him_ne
    rwa [hp_eq, inv_mul_cancel_left] at h

/-- Every map `T : wienerCircleSubalgebra → wienerCircleSubalgebra` satisfying
`spectrum ℂ (T f + T g) = spectrum ℂ (f + g)` for all `f, g` acts by pointwise composition
`(T f) ζ = f (φ ζ)` along a map `φ : Circle → Circle`. -/
theorem exists_eval_eq_comp_of_spectrum_add {T : wienerCircleSubalgebra → wienerCircleSubalgebra}
    (hT_spec : ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g)) :
    ∃ φ : Circle → Circle, ∀ (f : wienerCircleSubalgebra) (ζ : Circle),
      (T f : C(Circle, ℂ)) ζ = (f : C(Circle, ℂ)) (φ ζ) :=
  ⟨rotEvalPoint hT_spec 1, eval_eq_rotEvalPoint_one hT_spec⟩

/-! ### Full-algebra spectral-additivity characterization and homeomorphism representation -/

/-- A map `T : wienerCircleSubalgebra → wienerCircleSubalgebra` is surjective and preserves the
spectrum of sums if and only if `T` coincides with a unital `ℂ`-algebra automorphism of
`wienerCircleSubalgebra`. -/
theorem surjective_spectrum_add_iff_algEquiv
    (T : wienerCircleSubalgebra → wienerCircleSubalgebra) :
    (Function.Surjective T ∧
      ∀ f g : wienerCircleSubalgebra, spectrum ℂ (T f + T g) = spectrum ℂ (f + g)) ↔
      ∃ e : wienerCircleSubalgebra ≃ₐ[ℂ] wienerCircleSubalgebra,
        ∀ f : wienerCircleSubalgebra, T f = e f := by
  constructor
  · rintro ⟨hT_surj, hT_spec⟩
    have hcomp := eval_eq_rotEvalPoint_one hT_spec
    have hφ_surj : Function.Surjective (rotEvalPoint hT_spec 1) := fun z ↦ by
      have hmem : (z : ℂ) ∈
          Set.range (fun ζ : Circle ↦ (T (rotMonomialPos 1) : C(Circle, ℂ)) ζ) := by
        rw [range_apply_eq hT_spec (rotMonomialPos 1)]
        exact ⟨z, (coe_rotMonomialPos_apply 1 z).trans (by rw [one_mul])⟩
      obtain ⟨ζ, hζ⟩ := hmem
      exact ⟨ζ, Circle.coe_injective hζ⟩
    let T_hom : wienerCircleSubalgebra →ₐ[ℂ] wienerCircleSubalgebra :=
      { toFun := T
        map_one' := by ext ζ; rw [hcomp 1 ζ, coe_one_apply, coe_one_apply]
        map_mul' := fun f g ↦ by
          ext ζ; rw [hcomp (f * g) ζ, coe_mul_apply, coe_mul_apply, hcomp f ζ, hcomp g ζ]
        map_zero' := map_zero_of_spectrum_add hT_spec
        map_add' := fun f g ↦ by
          ext ζ; rw [hcomp (f + g) ζ, coe_add_apply, coe_add_apply, hcomp f ζ, hcomp g ζ]
        commutes' := fun c ↦ by
          ext ζ
          rw [hcomp (algebraMap ℂ wienerCircleSubalgebra c) ζ, coe_algebraMap_apply,
            coe_algebraMap_apply] }
    have hT_inj : Function.Injective T_hom := fun f₁ f₂ hf ↦ by
      ext z
      obtain ⟨ζ, rfl⟩ := hφ_surj z
      have hζ := congrArg (fun g : wienerCircleSubalgebra ↦ (g : C(Circle, ℂ)) ζ) hf
      change (T f₁ : C(Circle, ℂ)) ζ = (T f₂ : C(Circle, ℂ)) ζ at hζ
      rwa [hcomp f₁ ζ, hcomp f₂ ζ] at hζ
    exact ⟨AlgEquiv.ofBijective T_hom ⟨hT_inj, hT_surj⟩, fun _ ↦ rfl⟩
  · rintro ⟨e, he⟩
    refine ⟨fun g ↦ ⟨e.symm g, (he _).trans (e.apply_symm_apply g)⟩, fun f g ↦ ?_⟩
    rw [he f, he g, ← map_add, AlgEquiv.spectrum_eq e (f + g)]

private def wienerCircleEvalAlgHom (z : Circle) : wienerCircleSubalgebra →ₐ[ℂ] ℂ where
  toFun f := (f : C(Circle, ℂ)) z
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def algHomCircleMap (σ : wienerCircleSubalgebra →ₐ[ℂ] wienerCircleSubalgebra)
    (z : Circle) : Circle :=
  AddLpOneAlgebra.algHomEquivCircle
    (((wienerCircleEvalAlgHom z).comp σ).comp wienerCircleFourierEquiv.symm.toAlgEquiv.toAlgHom)

private lemma eval_algHom_eq_algHomCircleMap
    (σ : wienerCircleSubalgebra →ₐ[ℂ] wienerCircleSubalgebra)
    (f : wienerCircleSubalgebra) (z : Circle) :
    ((σ f : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      (f : C(Circle, ℂ)) (algHomCircleMap σ z) := by
  let χ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ :=
    (((wienerCircleEvalAlgHom z).comp σ).comp wienerCircleFourierEquiv.symm.toAlgEquiv.toAlgHom)
  have hχ : χ = AddLpOneAlgebra.circleCharAlgHom (algHomCircleMap σ z) := by
    rw [← AddLpOneAlgebra.algHomEquivCircle_symm_apply]
    exact (AddLpOneAlgebra.algHomEquivCircle.symm_apply_apply χ).symm
  have ha := DFunLike.congr_fun hχ (wienerCircleFourierEquiv f)
  change ((σ (wienerCircleFourierEquiv.symm (wienerCircleFourierEquiv f)) :
      wienerCircleSubalgebra) : C(Circle, ℂ)) z =
    AddLpOneAlgebra.circleCharAlgHom (algHomCircleMap σ z) (wienerCircleFourierEquiv f) at ha
  rwa [wienerCircleFourierEquiv.symm_apply_apply f,
    ← coe_wienerCircleFourierEquiv_symm_apply,
    wienerCircleFourierEquiv.symm_apply_apply f] at ha

private lemma coe_algHomCircleMap (σ : wienerCircleSubalgebra →ₐ[ℂ] wienerCircleSubalgebra)
    (z : Circle) :
    ((algHomCircleMap σ z : Circle) : ℂ) =
      ((σ (circleMonomial 1) : wienerCircleSubalgebra) : C(Circle, ℂ)) z := by
  have h := eval_algHom_eq_algHomCircleMap σ (circleMonomial 1) z
  rw [coe_circleMonomial_apply, zpow_one] at h
  exact h.symm

private lemma continuous_algHomCircleMap
    (σ : wienerCircleSubalgebra →ₐ[ℂ] wienerCircleSubalgebra) :
    Continuous (algHomCircleMap σ) := by
  have hcont : Continuous fun z : Circle ↦ ((algHomCircleMap σ z : Circle) : ℂ) := by
    rw [funext (coe_algHomCircleMap σ)]
    exact ((σ (circleMonomial 1) : wienerCircleSubalgebra) : C(Circle, ℂ)).continuous
  exact Continuous.subtype_mk hcont fun z ↦ (algHomCircleMap σ z).2

private lemma algHomCircleMap_comp (σ τ : wienerCircleSubalgebra →ₐ[ℂ] wienerCircleSubalgebra)
    (z : Circle) :
    algHomCircleMap τ (algHomCircleMap σ z) = algHomCircleMap (σ.comp τ) z :=
  Circle.coe_injective <| (coe_algHomCircleMap τ _).trans <|
    (eval_algHom_eq_algHomCircleMap σ (τ (circleMonomial 1)) z).symm.trans
      (coe_algHomCircleMap (σ.comp τ) z).symm

/-- Every unital `ℂ`-algebra automorphism `e` of `wienerCircleSubalgebra` is induced by a unique
homeomorphism `φ : Circle ≃ₜ Circle` via `(e f) z = f (φ z)`. -/
theorem existsUnique_homeomorph_of_algEquiv
    (e : wienerCircleSubalgebra ≃ₐ[ℂ] wienerCircleSubalgebra) :
    ∃! φ : Circle ≃ₜ Circle,
      ∀ (f : wienerCircleSubalgebra) (z : Circle),
        ((e f : wienerCircleSubalgebra) : C(Circle, ℂ)) z = (f : C(Circle, ℂ)) (φ z) := by
  have hid : ∀ z : Circle, algHomCircleMap (AlgHom.id ℂ wienerCircleSubalgebra) z = z := fun z ↦
    Circle.coe_injective ((coe_algHomCircleMap _ z).trans (by simp))
  let φ : Circle ≃ₜ Circle :=
    { toFun := algHomCircleMap e.toAlgHom
      invFun := algHomCircleMap e.symm.toAlgHom
      left_inv := fun z ↦ by
        rw [algHomCircleMap_comp,
          show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℂ _ by ext; simp, hid]
      right_inv := fun z ↦ by
        rw [algHomCircleMap_comp,
          show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℂ _ by ext; simp, hid]
      continuous_toFun := continuous_algHomCircleMap e.toAlgHom
      continuous_invFun := continuous_algHomCircleMap e.symm.toAlgHom }
  refine ⟨φ, fun f z ↦ eval_algHom_eq_algHomCircleMap e.toAlgHom f z, fun ψ hψ ↦ ?_⟩
  ext z
  have h1 := hψ (circleMonomial 1) z
  have h2 := eval_algHom_eq_algHomCircleMap e.toAlgHom (circleMonomial 1) z
  rw [coe_circleMonomial_apply, zpow_one] at h1 h2
  exact h1.symm.trans h2

/-- Transport of the full-algebra spectral-additivity characterization to the discrete convolution
Banach algebra `DiscreteConvolution.AddLpOneAlgebra ℤ` (`ℓ₁(ℤ)`). -/
theorem lpOne_surjective_spectrum_add_iff_algEquiv
    (T : AddLpOneAlgebra ℤ → AddLpOneAlgebra ℤ) :
    (Function.Surjective T ∧
      ∀ a b : AddLpOneAlgebra ℤ, spectrum ℂ (T a + T b) = spectrum ℂ (a + b)) ↔
      ∃ e : AddLpOneAlgebra ℤ ≃ₐ[ℂ] AddLpOneAlgebra ℤ,
        ∀ a : AddLpOneAlgebra ℤ, T a = e a := by
  let F : wienerCircleSubalgebra ≃ₐ[ℂ] AddLpOneAlgebra ℤ := wienerCircleFourierEquiv.toAlgEquiv
  constructor
  · rintro ⟨hsurj, hspec⟩
    let T' : wienerCircleSubalgebra → wienerCircleSubalgebra := fun f ↦ F.symm (T (F f))
    have hT'_surj : Function.Surjective T' :=
      F.symm.surjective.comp (hsurj.comp F.surjective)
    have hT'_spec : ∀ f g : wienerCircleSubalgebra,
        spectrum ℂ (T' f + T' g) = spectrum ℂ (f + g) := fun f g ↦ by
      change spectrum ℂ (F.symm (T (F f)) + F.symm (T (F g))) = spectrum ℂ (f + g)
      rw [← map_add, AlgEquiv.spectrum_eq F.symm, hspec, ← map_add, AlgEquiv.spectrum_eq F]
    obtain ⟨e', he'⟩ := (surjective_spectrum_add_iff_algEquiv T').mp ⟨hT'_surj, hT'_spec⟩
    refine ⟨F.symm.trans (e'.trans F), fun a ↦ ?_⟩
    simpa [T'] using congrArg F (he' (F.symm a))
  · rintro ⟨e, he⟩
    refine ⟨fun b ↦ ⟨e.symm b, (he _).trans (e.apply_symm_apply b)⟩, fun a b ↦ ?_⟩
    rw [he a, he b, ← map_add, AlgEquiv.spectrum_eq e (a + b)]

/-! ### Non-group-isomorphism homeomorphism witness on the full Wiener algebra -/

private def lpOneRotateFun (α : Circle) (a : AddLpOneAlgebra ℤ) : AddLpOneAlgebra ℤ :=
  AddLpOneAlgebra.toConv ⟨fun n : ℤ ↦ a.ofConv n * (α : ℂ) ^ n, by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_mul, norm_zpow, Circle.norm_coe, one_zpow,
      mul_one]
    exact a.summable_norm_ofConv⟩

private def lpOneRotateStarAlgEquiv (α : Circle) : AddLpOneAlgebra ℤ ≃⋆ₐ[ℂ] AddLpOneAlgebra ℤ where
  toFun := lpOneRotateFun α
  invFun := lpOneRotateFun α⁻¹
  left_inv a := by
    ext n; simp only [lpOneRotateFun, mul_assoc, ← mul_zpow, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one, one_zpow, mul_one]
  right_inv a := by
    ext n; simp only [lpOneRotateFun, mul_assoc, ← mul_zpow, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one, one_zpow, mul_one]
  map_mul' a b := by
    ext n
    simp only [lpOneRotateFun, AddLpOneAlgebra.ofConv_mul_apply]
    rw [← tsum_mul_right]
    refine tsum_congr fun h ↦ ?_
    rw [show (α : ℂ) ^ n = (α : ℂ) ^ h * (α : ℂ) ^ (n - h) by
      rw [← zpow_add₀ (Circle.coe_ne_zero α), add_sub_cancel]]
    ring
  map_add' a b := by ext n; simp [lpOneRotateFun, AddLpOneAlgebra.ofConv_add_apply, add_mul]
  map_smul' c a := by ext n; simp [lpOneRotateFun, AddLpOneAlgebra.ofConv_smul_apply, mul_assoc]
  map_star' a := by
    ext n; simp only [lpOneRotateFun, AddLpOneAlgebra.ofConv_star_apply, star_mul']
    congr 1
    rw [Complex.star_def, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg,
      inv_inv]

private def wienerCircleRotateEquiv (α : Circle) :
    wienerCircleSubalgebra ≃⋆ₐ[ℂ] wienerCircleSubalgebra :=
  wienerCircleFourierEquiv.trans (lpOneRotateStarAlgEquiv α |>.trans wienerCircleFourierEquiv.symm)

private lemma coe_wienerCircleRotateEquiv_apply (α : Circle)
    (f : wienerCircleSubalgebra) (z : Circle) :
    ((wienerCircleRotateEquiv α f : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      (f : C(Circle, ℂ)) (α * z) := by
  have hdef : ((wienerCircleRotateEquiv α f : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      ((wienerCircleFourierEquiv.symm
        (lpOneRotateStarAlgEquiv α (wienerCircleFourierEquiv f)) : wienerCircleSubalgebra) :
          C(Circle, ℂ)) z := rfl
  rw [hdef, coe_wienerCircleFourierEquiv_symm_apply, AddLpOneAlgebra.circleCharAlgHom_apply,
    wienerCircleSubalgebra_eval_eq_tsum f (α * z)]
  refine tsum_congr fun n ↦ ?_
  have hof : (lpOneRotateStarAlgEquiv α (wienerCircleFourierEquiv f)).ofConv n =
      (wienerCircleFourierEquiv f).ofConv n * (α : ℂ) ^ n := rfl
  rw [hof, ofConv_wienerCircleFourierEquiv_apply, Circle.coe_mul, mul_zpow, mul_assoc]

/-- Concrete witness that a surjective spectrally additive map on the full Wiener algebra
`wienerCircleSubalgebra` need not induce a group isomorphism of `Circle`: antipodal rotation
`f(z) ↦ f(-z)` is a surjective spectrally additive `ℂ`-algebra automorphism whose unique
representing homeomorphism `φ : Circle ≃ₜ Circle` fails to preserve the group identity `1`. -/
theorem exists_surjective_spectrum_add_homeomorph_not_mulEquiv :
    ∃ (e : wienerCircleSubalgebra ≃ₐ[ℂ] wienerCircleSubalgebra) (φ : Circle ≃ₜ Circle),
      (Function.Surjective (e : wienerCircleSubalgebra → wienerCircleSubalgebra) ∧
        ∀ f g : wienerCircleSubalgebra, spectrum ℂ (e f + e g) = spectrum ℂ (f + g)) ∧
      (∀ (f : wienerCircleSubalgebra) (z : Circle),
        ((e f : wienerCircleSubalgebra) : C(Circle, ℂ)) z = (f : C(Circle, ℂ)) (φ z)) ∧
      ¬ ∃ ψ : Circle ≃* Circle, ∀ z : Circle, φ z = ψ z := by
  let α : Circle := Circle.exp Real.pi
  let e : wienerCircleSubalgebra ≃ₐ[ℂ] wienerCircleSubalgebra :=
    (wienerCircleRotateEquiv α).toAlgEquiv
  refine ⟨e, mulLeftHomeomorph α, (surjective_spectrum_add_iff_algEquiv e).mpr ⟨e, fun _ ↦ rfl⟩,
    coe_wienerCircleRotateEquiv_apply α, ?_⟩
  rintro ⟨ψ, hψ⟩
  have h1 : mulLeftHomeomorph α 1 = 1 := by rw [hψ 1, map_one]
  have hα_re : (Circle.exp Real.pi : ℂ).re = (1 : ℂ).re := by
    have h : (α : ℂ) = 1 := by
      simpa [mulLeftHomeomorph] using congrArg (fun z : Circle ↦ (z : ℂ)) h1
    exact congrArg Complex.re h
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi, Complex.one_re] at hα_re
  norm_num at hα_re

end Papers.arxiv_2512_01173
