module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Khan and Choonkil Park,
   "Hyers-Ulam stability of homomorphisms and *-homomorphisms on Hilbert C*-modules",
   arXiv:2503.18209, https://arxiv.org/abs/2503.18209v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18209.HomStability

/-!
# Hyers–Ulam Stability of Hilbert C*-Module *-Homomorphisms

This module formalizes Section 3 of Sajjad Khan and Choonkil Park, *Hyers-Ulam stability of
homomorphisms and $\ast$-homomorphisms on Hilbert $C^*$-modules* (`arXiv:2503.18209v1`),
establishing generalized Hyers–Ulam and Hyers–Ulam–Rassias stability of `*-homomorphisms` between
left Hilbert `C*`-modules, together with concrete non-commutative matrix stability witnesses.

Given a mapping `f : Ξ → F` from a left pre-Hilbert `A`-module `Ξ` into a complete left Hilbert
`B`-module `F` whose circle-linear defect `‖f (μ • x + y) - μ • f x - f y‖` (for `‖μ‖ = 1`) is
bounded by `φ x y 0`, whose trilinear inner-product defect
`‖f (⟨x, y⟩ • z) - ⟨f x, f y⟩ • f z‖` is bounded by `φ x y z`, and whose adjoint inner-product
defect `‖f (⟨x, y⟩* • z) - ⟨f x, f y⟩* • f z‖` is bounded by `φ x y z`:

- Under the half-scale contraction hypothesis `φ x y z ≤ 2 * L * φ (2⁻¹ • x) (2⁻¹ • y) (2⁻¹ • z)`
  with `0 ≤ L < 1`, the dyadic limit `H x = lim_{n → ∞} 2⁻ⁿ • f (2ⁿ • x)` converges to the unique
  Hilbert `C*`-module `*-homomorphism` within `1 / (2 - 2 * L) * φ x x 0` of `f` (and more
  generally within any nonnegative scalar multiple `c * φ x x 0`), with preservation of
  `⟨x, y⟩* • z` derived directly by passing the adjoint defect bound to the dyadic limit.
- Specializing to norm-power defects `θ * (‖x‖ ^ p + ‖y‖ ^ p)` and
  `θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)` for `0 ≤ p < 1` yields Hyers–Ulam–Rassias stability for
  Hilbert `C*`-module `*-homomorphisms` with bound `2 * θ / (2 - 2 ^ p) * ‖x‖ ^ p`, including the
  `p = 0` endpoint under `(0 : ℝ) ^ 0 = 1`.
- Under the double-scale contraction hypothesis `φ x y z ≤ (L / 8) * φ (2 • x) (2 • y) (2 • z)`
  with `0 ≤ L < 1`, the inverse dyadic limit `H x = lim_{n → ∞} 2ⁿ • f (2⁻ⁿ • x)` converges to the
  unique Hilbert `C*`-module `*-homomorphism` within `L / (8 - 8 * L) * φ x x 0` of `f`.
- Specializing to norm-power defects for `3 < p` yields Hyers–Ulam–Rassias stability for Hilbert
  `C*`-module `*-homomorphisms` with bound `2 * θ / (2 ^ p - 2 ^ 3) * ‖x‖ ^ p`.
- On the non-commutative `2 × 2` matrix `C*`-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`, the
  bounded non-linear perturbation `M ↦ (M, 1)` of `CStarModule.inlMatrixTwoStarHom` satisfies the
  hypotheses of both the half-scale stability theorem and the `0 ≤ p < 1` Rassias corollary while
  failing `CStarModule.IsHom`, and its canonical `*-homomorphism` approximation recovers
  `CStarModule.inlMatrixTwoStarHom`.

## Main declarations

- `Papers.arxiv_2503_18209.CStarModule.map_star_leftInner_smul_halfScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.halfScaleStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.coe_halfScaleStarHom_toHom`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_halfScaleStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_halfScaleStarHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_halfScaleStarHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_starHom_of_half_scale`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isStarHom_of_half_scale`: half-scale
  generalized Hyers–Ulam stability of Hilbert `C*`-module `*-homomorphisms`.
- `Papers.arxiv_2503_18209.CStarModule.map_star_leftInner_smul_rassiasLtOneHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasLtOneStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.coe_rassiasLtOneStarHom_toHom`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_rassiasLtOneStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_rassiasLtOneStarHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_rassiasLtOneStarHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_starHom_rassias_lt_one`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isStarHom_rassias_lt_one`:
  Hyers–Ulam–Rassias stability of Hilbert `C*`-module `*-homomorphisms` for `0 ≤ p < 1`.
- `Papers.arxiv_2503_18209.CStarModule.map_star_leftInner_smul_doubleScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.doubleScaleStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.coe_doubleScaleStarHom_toHom`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_doubleScaleStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_doubleScaleStarHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_doubleScaleStarHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_starHom_of_double_scale`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isStarHom_of_double_scale`: double-scale
  generalized Hyers–Ulam stability of Hilbert `C*`-module `*-homomorphisms`.
- `Papers.arxiv_2503_18209.CStarModule.map_star_leftInner_smul_rassiasGtThreeHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasGtThreeStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.coe_rassiasGtThreeStarHom_toHom`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_rassiasGtThreeStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_rassiasGtThreeStarHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_rassiasGtThreeStarHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_starHom_rassias_gt_three`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isStarHom_rassias_gt_three`:
  Hyers–Ulam–Rassias stability of Hilbert `C*`-module `*-homomorphisms` for `3 < p`.
- `Papers.arxiv_2503_18209.CStarModule.perturbedInlMatrixTwo`,
  `Papers.arxiv_2503_18209.CStarModule.not_isHom_perturbedInlMatrixTwo`,
  `Papers.arxiv_2503_18209.CStarModule.not_isStarHom_perturbedInlMatrixTwo`,
  `Papers.arxiv_2503_18209.CStarModule.norm_perturbedInlMatrixTwo_circle_defect_le`,
  `Papers.arxiv_2503_18209.CStarModule.perturbedInlMatrixTwo_leftInner_smul_sub_eq_zero`,
  `Papers.arxiv_2503_18209.CStarModule.perturbedInlMatrixTwo_star_leftInner_smul_sub_eq_zero`,
  `Papers.arxiv_2503_18209.CStarModule.halfScaleStarHom_perturbedInlMatrixTwo_eq`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasLtOneStarHom_perturbedInlMatrixTwo_eq`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasGtThreeStarHom_inlMatrixTwo_eq`: concrete
  non-commutative matrix witnesses for all stability regimes.

## Source correspondence

- Source file: `main.tex` (Section 3, lines 383–476).
- `\label{theorem 3}` (Theorem 3.1, eqs. `\label{3.1}`):
  `Papers.arxiv_2503_18209.CStarModule.map_star_leftInner_smul_halfScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.halfScaleStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.halfScaleStarHom_def`,
  `Papers.arxiv_2503_18209.CStarModule.coe_halfScaleStarHom_toHom`,
  `Papers.arxiv_2503_18209.CStarModule.halfScaleStarHom_apply`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_halfScaleStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_halfScaleStarHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_halfScaleStarHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_starHom_of_half_scale`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isStarHom_of_half_scale`.
- Corollary 3.2 (eq. `\label{3.4}`):
  `Papers.arxiv_2503_18209.CStarModule.map_star_leftInner_smul_rassiasLtOneHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasLtOneStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasLtOneStarHom_def`,
  `Papers.arxiv_2503_18209.CStarModule.coe_rassiasLtOneStarHom_toHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasLtOneStarHom_apply`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_rassiasLtOneStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_rassiasLtOneStarHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_rassiasLtOneStarHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_starHom_rassias_lt_one`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isStarHom_rassias_lt_one`.
- `\label{theorem 4}` (Theorem 3.3, eqs. `\label{3.5}`):
  `Papers.arxiv_2503_18209.CStarModule.map_star_leftInner_smul_doubleScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.doubleScaleStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.doubleScaleStarHom_def`,
  `Papers.arxiv_2503_18209.CStarModule.coe_doubleScaleStarHom_toHom`,
  `Papers.arxiv_2503_18209.CStarModule.doubleScaleStarHom_apply`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_doubleScaleStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_doubleScaleStarHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_doubleScaleStarHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_starHom_of_double_scale`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isStarHom_of_double_scale`.
- Corollary 3.4: `Papers.arxiv_2503_18209.CStarModule.map_star_leftInner_smul_rassiasGtThreeHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasGtThreeStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasGtThreeStarHom_def`,
  `Papers.arxiv_2503_18209.CStarModule.coe_rassiasGtThreeStarHom_toHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasGtThreeStarHom_apply`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_rassiasGtThreeStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_rassiasGtThreeStarHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_rassiasGtThreeStarHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_starHom_rassias_gt_three`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isStarHom_rassias_gt_three`.

## Formalization Notes

- None affecting theorem statements. (Note: in Corollary 3.2 at the endpoint `p = 0`, under the
  convention `0 ^ 0 = 1`, setting `φ(x, y, z) = θ (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)` gives
  `φ(x, y, 0) = 3 θ`, whereas the stated bound `2 θ / (2 - 2 ^ p) ‖x‖ ^ p = 2 θ` holds
  unaltered for all `0 ≤ p < 1`; and in the proof prose of `\label{theorem 3}`, `2^z` is a
  typographical slip for `2^n z`, while `(2.15)` and `(2.17)` are citation slips for `(3.3)` and
  `(2.8)`.)
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace Papers.arxiv_2503_18209

namespace CStarModule

/-! ### Private dyadic-limit and uniqueness helpers -/

section Helpers

private lemma starHom_eq_of_toHom_eq {A B Ξ F : Type*}
    [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ] [Star A]
    [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B]
    {H₁ H₂ : StarHom A B Ξ F} (h : H₁.toHom = H₂.toHom) :
    H₁ = H₂ :=
  StarHom.ext fun x ↦ DFunLike.congr_fun h x

private lemma existsUnique_starHom_of_witness {A B Ξ F : Type*}
    [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ] [Star A]
    [NormedAddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B]
    {f : Ξ → F} {bound : Ξ → ℝ} (H₀ : StarHom A B Ξ F)
    (hbd : ∀ x : Ξ, ‖f x - H₀ x‖ ≤ bound x)
    (huniq : ∀ H' : StarHom A B Ξ F, (∀ x : Ξ, ‖f x - H' x‖ ≤ bound x) → H' = H₀) :
    ∃! H : StarHom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ bound x :=
  ⟨H₀, hbd, huniq⟩

private lemma existsUnique_isStarHom_of_witness {A B Ξ F : Type*}
    [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ] [Star A]
    [NormedAddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B]
    {f : Ξ → F} {bound : Ξ → ℝ} (H₀ : StarHom A B Ξ F)
    (hbd : ∀ x : Ξ, ‖f x - H₀ x‖ ≤ bound x)
    (huniq : ∀ H' : StarHom A B Ξ F, (∀ x : Ξ, ‖f x - H' x‖ ≤ bound x) → H' = H₀) :
    ∃! H : Ξ → F, IsStarHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ bound x := by
  refine ⟨H₀, ⟨H₀.isStarHom_coe, hbd⟩, fun H' ⟨hH'_star, hH'_bd⟩ ↦ ?_⟩
  have heq := huniq (StarHom.ofIsStarHom H' hH'_star)
    (fun x ↦ by simpa only [StarHom.ofIsStarHom_apply] using hH'_bd x)
  exact funext fun x ↦ by simpa only [StarHom.ofIsStarHom_apply] using DFunLike.congr_fun heq x

private lemma map_star_leftInner_smul_of_tendsto_real_pow_smul {A B Ξ F : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]
    {f T : Ξ → F} {r : ℝ}
    (hlim : ∀ x : Ξ, Tendsto (fun n : ℕ ↦ ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x)) atTop (𝓝 (T x)))
    {ψ_star : Ξ → Ξ → Ξ → ℕ → ℝ}
    (hf_star : ∀ (x y z : Ξ) (n : ℕ),
      ‖f (star (CStarAlgebra.leftInner A ((r : ℂ) ^ n • x) ((r : ℂ) ^ n • y)) • ((r : ℂ) ^ n • z)) -
        star (CStarAlgebra.leftInner B (f ((r : ℂ) ^ n • x)) (f ((r : ℂ) ^ n • y))) •
          f ((r : ℂ) ^ n • z)‖ ≤ ψ_star x y z n)
    (hψ_star : ∀ x y z : Ξ,
      Tendsto (fun n : ℕ ↦ ‖(r : ℂ) ^ (3 * n)‖⁻¹ * ψ_star x y z n) atTop (𝓝 0))
    (x y z : Ξ) :
    T (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B (T x) (T y)) • T z := by
  have h3n : Tendsto (fun n : ℕ ↦ 3 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (by positivity)) tendsto_id
  have hlhs : Tendsto (fun n : ℕ ↦
      ((r : ℂ) ^ (3 * n))⁻¹ • f ((r : ℂ) ^ (3 * n) • (star (CStarAlgebra.leftInner A x y) • z)))
      atTop (𝓝 (T (star (CStarAlgebra.leftInner A x y) • z))) :=
    (hlim (star (CStarAlgebra.leftInner A x y) • z)).comp h3n
  have hrhs : Tendsto (fun n : ℕ ↦
      star (CStarAlgebra.leftInner B (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))
        (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y))) • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z)))
      atTop (𝓝 (star (CStarAlgebra.leftInner B (T x) (T y)) • T z)) := by
    have hprod : Tendsto (fun n : ℕ ↦
        (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x),
          (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y),
            ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z))))
        atTop (𝓝 (T x, (T y, T z))) :=
      (hlim x).prodMk_nhds ((hlim y).prodMk_nhds (hlim z))
    exact ((continuous_star_leftInner_smul (A := B) (Ξ := F)).continuousAt.tendsto).comp hprod
  have hbound : ∀ n : ℕ,
      ‖((r : ℂ) ^ (3 * n))⁻¹ •
          f ((r : ℂ) ^ (3 * n) • (star (CStarAlgebra.leftInner A x y) • z)) -
        star (CStarAlgebra.leftInner B (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))
          (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y))) • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z))‖ ≤
        ‖(r : ℂ) ^ (3 * n)‖⁻¹ * ψ_star x y z n := by
    intro n
    have hpow3 : star ((r : ℂ) ^ n) * (r : ℂ) ^ n * (r : ℂ) ^ n = (r : ℂ) ^ (3 * n) := by
      rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← pow_add, ← pow_add]
      congr 1; omega
    have hinv3 : star (((r : ℂ) ^ n)⁻¹) * ((r : ℂ) ^ n)⁻¹ * ((r : ℂ) ^ n)⁻¹ =
        ((r : ℂ) ^ (3 * n))⁻¹ := by
      rw [star_inv₀, ← mul_inv, ← mul_inv, hpow3]
    have halg :
        ((r : ℂ) ^ (3 * n))⁻¹ •
            f ((r : ℂ) ^ (3 * n) • (star (CStarAlgebra.leftInner A x y) • z)) -
          star (CStarAlgebra.leftInner B (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))
            (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y))) •
              (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z)) =
        ((r : ℂ) ^ (3 * n))⁻¹ •
          (f (star (CStarAlgebra.leftInner A ((r : ℂ) ^ n • x) ((r : ℂ) ^ n • y)) •
              ((r : ℂ) ^ n • z)) -
            star (CStarAlgebra.leftInner B (f ((r : ℂ) ^ n • x)) (f ((r : ℂ) ^ n • y))) •
              f ((r : ℂ) ^ n • z)) := by
      rw [star_leftInner_smul_complex_smul, star_leftInner_smul_complex_smul, hpow3, hinv3,
        smul_sub]
    rw [halg, norm_smul, norm_inv]
    exact mul_le_mul_of_nonneg_left (hf_star x y z n) (by positivity)
  have hzero : Tendsto (fun n : ℕ ↦
      ((r : ℂ) ^ (3 * n))⁻¹ •
          f ((r : ℂ) ^ (3 * n) • (star (CStarAlgebra.leftInner A x y) • z)) -
        star (CStarAlgebra.leftInner B (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))
          (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y))) • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z)))
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ by positivity)
        (fun n ↦ by simpa only [sub_zero] using hbound n) (hψ_star x y z)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hlhs.sub hrhs) hzero)

private lemma half_scale_star_tendsto_zero {Ξ : Type*} [AddCommGroup Ξ] [Module ℂ Ξ]
    {φ : Ξ → Ξ → Ξ → ℝ} (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z))
    (x y z : Ξ) :
    Tendsto (fun n : ℕ ↦ ‖((2 : ℝ) : ℂ) ^ (3 * n)‖⁻¹ * φ (((2 : ℝ) : ℂ) ^ n • x)
      (((2 : ℝ) : ℂ) ^ n • y) (((2 : ℝ) : ℂ) ^ n • z)) atTop (𝓝 0) := by
  have hstep : ∀ u v w : Ξ, φ ((2 : ℂ) • u) ((2 : ℂ) • v) ((2 : ℂ) • w) ≤ 2 * L * φ u v w := by
    intro u v w
    simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      hφ_scale ((2 : ℂ) • u) ((2 : ℂ) • v) ((2 : ℂ) • w)
  have hpow : ∀ n : ℕ,
      φ ((2 : ℂ) ^ n • x) ((2 : ℂ) ^ n • y) ((2 : ℂ) ^ n • z) ≤ (2 * L) ^ n * φ x y z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, mul_smul, mul_smul, pow_succ', mul_assoc]
      exact (hstep _ _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  have hL4_lt : L / 4 < 1 := by linarith
  have hg : Tendsto (fun n : ℕ ↦ (L / 4) ^ n * φ x y z) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hL4_lt).mul_const (φ x y z)
  refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (hφ_nonneg _ _ _)) (fun n ↦ ?_) hg
  have hn := hpow n
  simp only [Complex.ofReal_ofNat, norm_pow, Complex.norm_ofNat]
  calc ((2 : ℝ) ^ (3 * n))⁻¹ * φ ((2 : ℂ) ^ n • x) ((2 : ℂ) ^ n • y) ((2 : ℂ) ^ n • z)
      ≤ ((2 : ℝ) ^ (3 * n))⁻¹ * ((2 * L) ^ n * φ x y z) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = (L / 4) ^ n * φ x y z := by
        rw [pow_mul, ← inv_pow, ← mul_assoc, ← mul_pow,
          show ((2 : ℝ) ^ 3)⁻¹ * (2 * L) = L / 4 by ring]

private lemma double_scale_star_tendsto_zero {Ξ : Type*} [AddCommGroup Ξ] [Module ℂ Ξ]
    {φ : Ξ → Ξ → Ξ → ℝ} (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z))
    (x y z : Ξ) :
    Tendsto (fun n : ℕ ↦ ‖((2⁻¹ : ℝ) : ℂ) ^ (3 * n)‖⁻¹ * φ (((2⁻¹ : ℝ) : ℂ) ^ n • x)
      (((2⁻¹ : ℝ) : ℂ) ^ n • y) (((2⁻¹ : ℝ) : ℂ) ^ n • z)) atTop (𝓝 0) := by
  have hstep : ∀ u v w : Ξ,
      φ ((2 : ℂ)⁻¹ • u) ((2 : ℂ)⁻¹ • v) ((2 : ℂ)⁻¹ • w) ≤ L / 8 * φ u v w := by
    intro u v w
    simpa only [smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      hφ_scale ((2 : ℂ)⁻¹ • u) ((2 : ℂ)⁻¹ • v) ((2 : ℂ)⁻¹ • w)
  have hpow : ∀ n : ℕ,
      φ (((2 : ℂ) ^ n)⁻¹ • x) (((2 : ℂ) ^ n)⁻¹ • y) (((2 : ℂ) ^ n)⁻¹ • z) ≤
        (L / 8) ^ n * φ x y z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_inv_rev, mul_comm ((2 : ℂ) ^ n)⁻¹, mul_smul, mul_smul, mul_smul,
        pow_succ', mul_assoc]
      exact (hstep _ _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  have hcast_half : ((2⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  have hg : Tendsto (fun n : ℕ ↦ L ^ n * φ x y z) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).mul_const (φ x y z)
  refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (hφ_nonneg _ _ _)) (fun n ↦ ?_) hg
  rw [hcast_half, inv_pow, inv_pow]
  have hn := hpow n
  simp only [norm_inv, norm_pow, Complex.norm_ofNat, inv_inv]
  calc (2 : ℝ) ^ (3 * n) *
        φ (((2 : ℂ) ^ n)⁻¹ • x) (((2 : ℂ) ^ n)⁻¹ • y) (((2 : ℂ) ^ n)⁻¹ • z)
      ≤ (2 : ℝ) ^ (3 * n) * ((L / 8) ^ n * φ x y z) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = L ^ n * φ x y z := by
        rw [pow_mul, ← mul_assoc, ← mul_pow, show (2 : ℝ) ^ 3 * (L / 8) = L by ring]

end Helpers

/-! ### Generalized Hyers–Ulam stability under half-scaling -/

section HalfScale
variable {A B Ξ F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul B F] [CStarModule B F]

/-- Dyadic-limit derivation of `H (⟨x, y⟩* • z) = ⟨H x, H y⟩* • H z` for
`H = CStarModule.halfScaleHom ...` directly from the adjoint inner-product defect bound `hf_star`
and half-scale gauge contraction. -/
theorem map_star_leftInner_smul_halfScaleHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z))
    (x y z : Ξ) :
    halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale
        (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B
        (halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x)
        (halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale y)) •
        halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale z :=
  map_star_leftInner_smul_of_tendsto_real_pow_smul (r := 2)
    (fun w ↦ by
      simpa only [Complex.ofReal_ofNat] using
        tendsto_halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale w)
    (fun u v w n ↦ hf_star _ _ _)
    (half_scale_star_tendsto_zero hφ_nonneg hL₀ hL₁ hφ_scale) x y z

/-- Canonical bundled Hilbert `C*`-module `*-homomorphism` approximating `f : Ξ → F` under the
half-scale contraction hypothesis `φ x y z ≤ 2 * L * φ (2⁻¹ • x) (2⁻¹ • y) (2⁻¹ • z)`. -/
noncomputable def halfScaleStarHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) : StarHom A B Ξ F where
  toHom := halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale
  map_star_leftInner_smul' :=
    map_star_leftInner_smul_halfScaleHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale

/-- Definitional equation for `CStarModule.halfScaleStarHom`. -/
lemma halfScaleStarHom_def {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) :
    halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale =
      ⟨halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale,
        (halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁
          hφ_scale).map_star_leftInner_smul'⟩ :=
  rfl

/-- The underlying `CStarModule.Hom` of `CStarModule.halfScaleStarHom` is
`CStarModule.halfScaleHom`. -/
@[simp]
lemma coe_halfScaleStarHom_toHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) :
    (halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale).toHom =
      halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale :=
  rfl

@[simp, grind =]
lemma halfScaleStarHom_apply {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) (x : Ξ) :
    halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale x =
      halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x :=
  rfl

/-- Pointwise dyadic limit representation
`lim_{n → ∞} 2⁻ⁿ • f (2ⁿ • x) = halfScaleStarHom ... x`. -/
theorem tendsto_halfScaleStarHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) (x : Ξ) :
    Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ n)⁻¹ • f ((2 : ℂ) ^ n • x)) atTop
      (𝓝 (halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale x)) :=
  tendsto_halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x

/-- Pointwise stability estimate
`‖f x - halfScaleStarHom ... x‖ ≤ 1 / (2 - 2 * L) * φ x x 0`. -/
theorem norm_sub_halfScaleStarHom_le {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) (x : Ξ) :
    ‖f x - halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale x‖ ≤
      1 / (2 - 2 * L) * φ x x 0 :=
  norm_sub_halfScaleHom_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x

/-- Uniqueness of `CStarModule.halfScaleStarHom` among all Hilbert `C*`-module `*-homomorphisms`
within any nonnegative scalar multiple `c * φ x x 0` of `f`. -/
theorem eq_halfScaleStarHom_of_norm_sub_le {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z))
    {H' : StarHom A B Ξ F} {c : ℝ} (hc : 0 ≤ c) (hH' : ∀ x : Ξ, ‖f x - H' x‖ ≤ c * φ x x 0) :
    H' = halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale :=
  starHom_eq_of_toHom_eq
    (eq_halfScaleHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale hc hH')

/-- Generalized Hyers–Ulam stability of bundled Hilbert `C*`-module `*-homomorphisms` under
half-scale gauge contraction: there exists a unique `H : StarHom A B Ξ F` satisfying
`‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0` for all `x : Ξ`. -/
theorem existsUnique_starHom_of_half_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) :
    ∃! H : StarHom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0 :=
  existsUnique_starHom_of_witness
    (halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale)
    (norm_sub_halfScaleStarHom_le hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale)
    (fun _ hH' ↦ eq_halfScaleStarHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁
      hφ_scale (div_nonneg zero_le_one (by linarith)) hH')

/-- Generalized Hyers–Ulam stability of unbundled Hilbert `C*`-module `*-homomorphisms`
(`IsStarHom`) under half-scale gauge contraction: there exists a unique `H : Ξ → F` satisfying
`IsStarHom A B H` and `‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0` for all `x : Ξ`. -/
theorem existsUnique_isStarHom_of_half_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) :
    ∃! H : Ξ → F, IsStarHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0 :=
  existsUnique_isStarHom_of_witness
    (halfScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale)
    (norm_sub_halfScaleStarHom_le hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale)
    (fun _ hH' ↦ eq_halfScaleStarHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁
      hφ_scale (div_nonneg zero_le_one (by linarith)) hH')

end HalfScale

/-! ### Hyers–Ulam–Rassias stability for `0 ≤ p < 1` -/

section RassiasLtOne
variable {A B Ξ F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup Ξ] [NormedSpace ℂ Ξ] [SMul A Ξ] [CStarModule A Ξ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul B F] [CStarModule B F]

/-- Dyadic-limit derivation of `H (⟨x, y⟩* • z) = ⟨H x, H y⟩* • H z` for
`H = CStarModule.rassiasLtOneHom ...` directly from the norm-power adjoint inner-product defect
bound `hf_star` for `0 ≤ p < 1`. -/
theorem map_star_leftInner_smul_rassiasLtOneHom {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (x y z : Ξ) :
    rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B
        (rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner x)
        (rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner y)) •
        rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner z := by
  refine map_star_leftInner_smul_of_tendsto_real_pow_smul (r := 2)
    (fun w ↦ by
      simpa only [Complex.ofReal_ofNat] using
        tendsto_rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner w)
    (fun u v w n ↦ hf_star _ _ _) (fun u v w ↦ ?_) x y z
  have h2p_lt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp₁
  have hq_lt : (2 : ℝ) ^ p / 8 < 1 := by linarith
  have hrewrite : (fun n : ℕ ↦ ‖((2 : ℝ) : ℂ) ^ (3 * n)‖⁻¹ *
      (θ * (‖((2 : ℝ) : ℂ) ^ n • u‖ ^ p + ‖((2 : ℝ) : ℂ) ^ n • v‖ ^ p +
        ‖((2 : ℝ) : ℂ) ^ n • w‖ ^ p))) =
      fun n : ℕ ↦ ((2 : ℝ) ^ p / 8) ^ n * (θ * (‖u‖ ^ p + ‖v‖ ^ p + ‖w‖ ^ p)) := by
    ext n
    have hnorm_2n : ∀ s : Ξ,
        ‖((2 : ℝ) : ℂ) ^ n • s‖ ^ p = ((2 : ℝ) ^ p) ^ n * ‖s‖ ^ p := fun s ↦ by
      rw [norm_smul, norm_pow, Complex.ofReal_ofNat, Complex.norm_ofNat,
        Real.mul_rpow (by positivity) (norm_nonneg s), ← Real.rpow_natCast 2 n,
        ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ) p, Real.rpow_mul zero_le_two,
        Real.rpow_natCast]
    rw [hnorm_2n u, hnorm_2n v, hnorm_2n w, Complex.ofReal_ofNat, norm_pow, Complex.norm_ofNat,
      pow_mul, ← inv_pow, div_eq_mul_inv, mul_pow, mul_comm (((2 : ℝ) ^ p) ^ n)]
    norm_num
    ring
  rw [hrewrite]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).mul_const
    (θ * (‖u‖ ^ p + ‖v‖ ^ p + ‖w‖ ^ p))

/-- Canonical bundled Hilbert `C*`-module `*-homomorphism` approximating `f : Ξ → F` under the
Hyers–Ulam–Rassias norm-power bounds for `0 ≤ p < 1`. -/
noncomputable def rassiasLtOneStarHom {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    StarHom A B Ξ F where
  toHom := rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner
  map_star_leftInner_smul' :=
    map_star_leftInner_smul_rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner hf_star

/-- Definitional equation for `CStarModule.rassiasLtOneStarHom`. -/
lemma rassiasLtOneStarHom_def {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star =
      ⟨rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner,
        (rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star).map_star_leftInner_smul'⟩ :=
  rfl

/-- The underlying `CStarModule.Hom` of `CStarModule.rassiasLtOneStarHom` is
`CStarModule.rassiasLtOneHom`. -/
@[simp]
lemma coe_rassiasLtOneStarHom_toHom {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    (rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star).toHom =
      rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner :=
  rfl

@[simp, grind =]
lemma rassiasLtOneStarHom_apply {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (x : Ξ) :
    rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star x =
      rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner x :=
  rfl

/-- Pointwise dyadic limit representation
`lim_{n → ∞} 2⁻ⁿ • f (2ⁿ • x) = rassiasLtOneStarHom ... x` for all `0 ≤ p < 1` (including
`p = 0`). -/
theorem tendsto_rassiasLtOneStarHom {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (x : Ξ) :
    Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ n)⁻¹ • f ((2 : ℂ) ^ n • x)) atTop
      (𝓝 (rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star x)) :=
  tendsto_rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner x

/-- Hyers–Ulam–Rassias error bound
`‖f x - rassiasLtOneStarHom ... x‖ ≤ 2 * θ / (2 - 2 ^ p) * ‖x‖ ^ p` for `0 ≤ p < 1`. -/
theorem norm_sub_rassiasLtOneStarHom_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (x : Ξ) :
    ‖f x - rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star x‖ ≤
      2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p :=
  norm_sub_rassiasLtOneHom_le hp₀ hp₁ hθ hf_add hf_inner x

/-- Uniqueness of `CStarModule.rassiasLtOneStarHom` among all Hilbert `C*`-module
`*-homomorphisms` within any nonnegative scalar multiple `c * ‖x‖ ^ p` of `f` for `0 ≤ p < 1`. -/
theorem eq_rassiasLtOneStarHom_of_norm_sub_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ}
    (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    {H' : StarHom A B Ξ F} {c : ℝ} (hc : 0 ≤ c) (hH' : ∀ x : Ξ, ‖f x - H' x‖ ≤ c * ‖x‖ ^ p) :
    H' = rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star :=
  starHom_eq_of_toHom_eq
    (eq_rassiasLtOneHom_of_norm_sub_le hp₀ hp₁ hθ hf_add hf_inner hc hH')

/-- Hyers–Ulam–Rassias stability of bundled Hilbert `C*`-module `*-homomorphisms` for
`0 ≤ p < 1`: there exists a unique `H : StarHom A B Ξ F` satisfying
`‖f x - H x‖ ≤ 2 * θ / (2 - 2 ^ p) * ‖x‖ ^ p` for all `x : Ξ`. -/
theorem existsUnique_starHom_rassias_lt_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ}
    (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! H : StarHom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p := by
  have h2p_lt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp₁
  exact existsUnique_starHom_of_witness
    (rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star)
    (norm_sub_rassiasLtOneStarHom_le hp₀ hp₁ hθ hf_add hf_inner hf_star)
    (fun _ hH' ↦ eq_rassiasLtOneStarHom_of_norm_sub_le hp₀ hp₁ hθ hf_add hf_inner hf_star
      (div_nonneg (by positivity) (by linarith)) hH')

/-- Hyers–Ulam–Rassias stability of unbundled Hilbert `C*`-module `*-homomorphisms` (`IsStarHom`)
for `0 ≤ p < 1`: there exists a unique `H : Ξ → F` satisfying `IsStarHom A B H` and
`‖f x - H x‖ ≤ 2 * θ / (2 - 2 ^ p) * ‖x‖ ^ p` for all `x : Ξ`. -/
theorem existsUnique_isStarHom_rassias_lt_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ}
    (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! H : Ξ → F, IsStarHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p := by
  have h2p_lt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp₁
  exact existsUnique_isStarHom_of_witness
    (rassiasLtOneStarHom hp₀ hp₁ hθ hf_add hf_inner hf_star)
    (norm_sub_rassiasLtOneStarHom_le hp₀ hp₁ hθ hf_add hf_inner hf_star)
    (fun _ hH' ↦ eq_rassiasLtOneStarHom_of_norm_sub_le hp₀ hp₁ hθ hf_add hf_inner hf_star
      (div_nonneg (by positivity) (by linarith)) hH')

end RassiasLtOne

/-! ### Generalized Hyers–Ulam stability under double-scaling -/

section DoubleScale
variable {A B Ξ F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul B F] [CStarModule B F]

/-- Inverse dyadic-limit derivation of `H (⟨x, y⟩* • z) = ⟨H x, H y⟩* • H z` for
`H = CStarModule.doubleScaleHom ...` directly from the adjoint inner-product defect bound `hf_star`
and double-scale gauge contraction. -/
theorem map_star_leftInner_smul_doubleScaleHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z))
    (x y z : Ξ) :
    doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale
        (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B
        (doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x)
        (doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale y)) •
        doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale z := by
  have hcast_half : ((2⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  exact map_star_leftInner_smul_of_tendsto_real_pow_smul (r := 2⁻¹)
    (fun w ↦ (tendsto_doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale w).congr
      fun n ↦ by rw [hcast_half, inv_pow, inv_inv])
    (fun u v w n ↦ hf_star _ _ _)
    (double_scale_star_tendsto_zero hφ_nonneg hL₀ hL₁ hφ_scale) x y z

/-- Canonical bundled Hilbert `C*`-module `*-homomorphism` approximating `f : Ξ → F` under the
double-scale contraction hypothesis `φ x y z ≤ (L / 8) * φ (2 • x) (2 • y) (2 • z)`. -/
noncomputable def doubleScaleStarHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) : StarHom A B Ξ F where
  toHom := doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale
  map_star_leftInner_smul' :=
    map_star_leftInner_smul_doubleScaleHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale

/-- Definitional equation for `CStarModule.doubleScaleStarHom`. -/
lemma doubleScaleStarHom_def {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) :
    doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale =
      ⟨doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale,
        (doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁
          hφ_scale).map_star_leftInner_smul'⟩ :=
  rfl

/-- The underlying `CStarModule.Hom` of `CStarModule.doubleScaleStarHom` is
`CStarModule.doubleScaleHom`. -/
@[simp]
lemma coe_doubleScaleStarHom_toHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) :
    (doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale).toHom =
      doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale :=
  rfl

@[simp, grind =]
lemma doubleScaleStarHom_apply {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) (x : Ξ) :
    doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale x =
      doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x :=
  rfl

/-- Pointwise inverse dyadic limit representation
`lim_{n → ∞} 2ⁿ • f (2⁻ⁿ • x) = doubleScaleStarHom ... x`. -/
theorem tendsto_doubleScaleStarHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) (x : Ξ) :
    Tendsto (fun n : ℕ ↦ (2 : ℂ) ^ n • f (((2 : ℂ) ^ n)⁻¹ • x)) atTop
      (𝓝 (doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale x)) :=
  tendsto_doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x

/-- Pointwise stability estimate
`‖f x - doubleScaleStarHom ... x‖ ≤ L / (8 - 8 * L) * φ x x 0`. -/
theorem norm_sub_doubleScaleStarHom_le {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) (x : Ξ) :
    ‖f x - doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale x‖ ≤
      L / (8 - 8 * L) * φ x x 0 :=
  norm_sub_doubleScaleHom_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x

/-- Uniqueness of `CStarModule.doubleScaleStarHom` among all Hilbert `C*`-module `*-homomorphisms`
within any nonnegative scalar multiple `c * φ x x 0` of `f`. -/
theorem eq_doubleScaleStarHom_of_norm_sub_le {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z))
    {H' : StarHom A B Ξ F} {c : ℝ} (hc : 0 ≤ c) (hH' : ∀ x : Ξ, ‖f x - H' x‖ ≤ c * φ x x 0) :
    H' = doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale :=
  starHom_eq_of_toHom_eq
    (eq_doubleScaleHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale hc hH')

/-- Generalized Hyers–Ulam stability of bundled Hilbert `C*`-module `*-homomorphisms` under
double-scale gauge contraction: there exists a unique `H : StarHom A B Ξ F` satisfying
`‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0` for all `x : Ξ`. -/
theorem existsUnique_starHom_of_double_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) :
    ∃! H : StarHom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0 :=
  existsUnique_starHom_of_witness
    (doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale)
    (norm_sub_doubleScaleStarHom_le hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale)
    (fun _ hH' ↦ eq_doubleScaleStarHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁
      hφ_scale (div_nonneg hL₀ (by linarith)) hH')

/-- Generalized Hyers–Ulam stability of unbundled Hilbert `C*`-module `*-homomorphisms`
(`IsStarHom`) under double-scale gauge contraction: there exists a unique `H : Ξ → F` satisfying
`IsStarHom A B H` and `‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0` for all `x : Ξ`. -/
theorem existsUnique_isStarHom_of_double_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) :
    ∃! H : Ξ → F, IsStarHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0 :=
  existsUnique_isStarHom_of_witness
    (doubleScaleStarHom hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale)
    (norm_sub_doubleScaleStarHom_le hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁ hφ_scale)
    (fun _ hH' ↦ eq_doubleScaleStarHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hf_star hL₀ hL₁
      hφ_scale (div_nonneg hL₀ (by linarith)) hH')

end DoubleScale

/-! ### Hyers–Ulam–Rassias stability for `3 < p` -/

section RassiasGtThree
variable {A B Ξ F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup Ξ] [NormedSpace ℂ Ξ] [SMul A Ξ] [CStarModule A Ξ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul B F] [CStarModule B F]

/-- Inverse dyadic-limit derivation of `H (⟨x, y⟩* • z) = ⟨H x, H y⟩* • H z` for
`H = CStarModule.rassiasGtThreeHom ...` directly from the norm-power adjoint inner-product defect
bound `hf_star` for `3 < p`. -/
theorem map_star_leftInner_smul_rassiasGtThreeHom {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (x y z : Ξ) :
    rassiasGtThreeHom hp hθ hf_add hf_inner (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B
        (rassiasGtThreeHom hp hθ hf_add hf_inner x)
        (rassiasGtThreeHom hp hθ hf_add hf_inner y)) •
        rassiasGtThreeHom hp hθ hf_add hf_inner z := by
  have hcast_half : ((2⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  refine map_star_leftInner_smul_of_tendsto_real_pow_smul (r := 2⁻¹)
    (fun w ↦ (tendsto_rassiasGtThreeHom hp hθ hf_add hf_inner w).congr
      fun n ↦ by rw [hcast_half, inv_pow, inv_inv])
    (fun u v w n ↦ hf_star _ _ _) (fun u v w ↦ ?_) x y z
  have h2p_gt : (8 : ℝ) < (2 : ℝ) ^ p := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp; norm_num at h; exact h
  have hq_lt : 8 / (2 : ℝ) ^ p < 1 := (div_lt_one (by linarith)).mpr h2p_gt
  have hrewrite : (fun n : ℕ ↦ ‖((2⁻¹ : ℝ) : ℂ) ^ (3 * n)‖⁻¹ *
      (θ * (‖((2⁻¹ : ℝ) : ℂ) ^ n • u‖ ^ p + ‖((2⁻¹ : ℝ) : ℂ) ^ n • v‖ ^ p +
        ‖((2⁻¹ : ℝ) : ℂ) ^ n • w‖ ^ p))) =
      fun n : ℕ ↦ (8 / (2 : ℝ) ^ p) ^ n * (θ * (‖u‖ ^ p + ‖v‖ ^ p + ‖w‖ ^ p)) := by
    ext n
    have hnorm_halfn : ∀ s : Ξ,
        ‖((2⁻¹ : ℝ) : ℂ) ^ n • s‖ ^ p = (((2 : ℝ) ^ p)⁻¹) ^ n * ‖s‖ ^ p := fun s ↦ by
      rw [norm_smul, norm_pow, hcast_half, norm_inv, Complex.norm_ofNat,
        Real.mul_rpow (by positivity) (norm_nonneg s), inv_pow,
        Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 n,
        ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ) p, Real.rpow_mul zero_le_two,
        Real.rpow_natCast, inv_pow]
    rw [hnorm_halfn u, hnorm_halfn v, hnorm_halfn w, hcast_half, inv_pow, norm_inv, norm_pow,
      Complex.norm_ofNat, inv_inv, pow_mul, div_eq_mul_inv, mul_pow]
    norm_num
    ring
  rw [hrewrite]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).mul_const
    (θ * (‖u‖ ^ p + ‖v‖ ^ p + ‖w‖ ^ p))

/-- Canonical bundled Hilbert `C*`-module `*-homomorphism` approximating `f : Ξ → F` under the
Hyers–Ulam–Rassias norm-power bounds for `3 < p`. -/
noncomputable def rassiasGtThreeStarHom {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    StarHom A B Ξ F where
  toHom := rassiasGtThreeHom hp hθ hf_add hf_inner
  map_star_leftInner_smul' :=
    map_star_leftInner_smul_rassiasGtThreeHom hp hθ hf_add hf_inner hf_star

/-- Definitional equation for `CStarModule.rassiasGtThreeStarHom`. -/
lemma rassiasGtThreeStarHom_def {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star =
      ⟨rassiasGtThreeHom hp hθ hf_add hf_inner,
        (rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star).map_star_leftInner_smul'⟩ :=
  rfl

/-- The underlying `CStarModule.Hom` of `CStarModule.rassiasGtThreeStarHom` is
`CStarModule.rassiasGtThreeHom`. -/
@[simp]
lemma coe_rassiasGtThreeStarHom_toHom {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    (rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star).toHom =
      rassiasGtThreeHom hp hθ hf_add hf_inner :=
  rfl

@[simp, grind =]
lemma rassiasGtThreeStarHom_apply {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (x : Ξ) :
    rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star x =
      rassiasGtThreeHom hp hθ hf_add hf_inner x :=
  rfl

/-- Pointwise inverse dyadic limit representation
`lim_{n → ∞} 2ⁿ • f (2⁻ⁿ • x) = rassiasGtThreeStarHom ... x` for `3 < p`. -/
theorem tendsto_rassiasGtThreeStarHom {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (x : Ξ) :
    Tendsto (fun n : ℕ ↦ (2 : ℂ) ^ n • f (((2 : ℂ) ^ n)⁻¹ • x)) atTop
      (𝓝 (rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star x)) :=
  tendsto_rassiasGtThreeHom hp hθ hf_add hf_inner x

/-- Hyers–Ulam–Rassias error bound
`‖f x - rassiasGtThreeStarHom ... x‖ ≤ 2 * θ / (2 ^ p - 2 ^ 3) * ‖x‖ ^ p` for `3 < p`. -/
theorem norm_sub_rassiasGtThreeStarHom_le {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (x : Ξ) :
    ‖f x - rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star x‖ ≤
      2 * θ / ((2 : ℝ) ^ p - 2 ^ 3) * ‖x‖ ^ p :=
  norm_sub_rassiasGtThreeHom_le hp hθ hf_add hf_inner x

/-- Uniqueness of `CStarModule.rassiasGtThreeStarHom` among all Hilbert `C*`-module
`*-homomorphisms` within any nonnegative scalar multiple `c * ‖x‖ ^ p` of `f` for `3 < p`. -/
theorem eq_rassiasGtThreeStarHom_of_norm_sub_le {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    {H' : StarHom A B Ξ F} {c : ℝ} (hc : 0 ≤ c) (hH' : ∀ x : Ξ, ‖f x - H' x‖ ≤ c * ‖x‖ ^ p) :
    H' = rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star :=
  starHom_eq_of_toHom_eq
    (eq_rassiasGtThreeHom_of_norm_sub_le hp hθ hf_add hf_inner hc hH')

/-- Hyers–Ulam–Rassias stability of bundled Hilbert `C*`-module `*-homomorphisms` for `3 < p`:
there exists a unique `H : StarHom A B Ξ F` satisfying
`‖f x - H x‖ ≤ 2 * θ / (2 ^ p - 2 ^ 3) * ‖x‖ ^ p` for all `x : Ξ`. -/
theorem existsUnique_starHom_rassias_gt_three {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! H : StarHom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / ((2 : ℝ) ^ p - 2 ^ 3) * ‖x‖ ^ p := by
  have h2p_gt : (8 : ℝ) < (2 : ℝ) ^ p := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp; norm_num at h; exact h
  exact existsUnique_starHom_of_witness
    (rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star)
    (norm_sub_rassiasGtThreeStarHom_le hp hθ hf_add hf_inner hf_star)
    (fun _ hH' ↦ eq_rassiasGtThreeStarHom_of_norm_sub_le hp hθ hf_add hf_inner hf_star
      (div_nonneg (by positivity) (by norm_num; linarith)) hH')

/-- Hyers–Ulam–Rassias stability of unbundled Hilbert `C*`-module `*-homomorphisms` (`IsStarHom`)
for `3 < p`: there exists a unique `H : Ξ → F` satisfying `IsStarHom A B H` and
`‖f x - H x‖ ≤ 2 * θ / (2 ^ p - 2 ^ 3) * ‖x‖ ^ p` for all `x : Ξ`. -/
theorem existsUnique_isStarHom_rassias_gt_three {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (hf_star : ∀ x y z : Ξ,
      ‖f (star (CStarAlgebra.leftInner A x y) • z) -
        star (CStarAlgebra.leftInner B (f x) (f y)) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! H : Ξ → F,
      IsStarHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / ((2 : ℝ) ^ p - 2 ^ 3) * ‖x‖ ^ p := by
  have h2p_gt : (8 : ℝ) < (2 : ℝ) ^ p := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp; norm_num at h; exact h
  exact existsUnique_isStarHom_of_witness
    (rassiasGtThreeStarHom hp hθ hf_add hf_inner hf_star)
    (norm_sub_rassiasGtThreeStarHom_le hp hθ hf_add hf_inner hf_star)
    (fun _ hH' ↦ eq_rassiasGtThreeStarHom_of_norm_sub_le hp hθ hf_add hf_inner hf_star
      (div_nonneg (by positivity) (by norm_num; linarith)) hH')

end RassiasGtThree

/-! ### Concrete non-commutative matrix stability witnesses -/

section ConcreteWitness

private lemma cstarMatrix_fin_two_one_ne_zero : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  intro h
  exact inlMatrixTwoStarHom_one_ne_zero (by rw [inlMatrixTwoStarHom_apply, h, Prod.mk_zero_zero])

private lemma norm_one_cstarMatrix_fin_two : ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  have : Nontrivial (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    ⟨⟨1, 0, cstarMatrix_fin_two_one_ne_zero⟩⟩
  exact norm_one

/-- Bounded non-linear perturbation `M ↦ inlMatrixTwoStarHom M + (0, 1)` of
`CStarModule.inlMatrixTwoStarHom` from the non-commutative `2 × 2` matrix `C*`-algebra
`CStarMatrix (Fin 2) (Fin 2) ℂ` into its direct square. -/
noncomputable def perturbedInlMatrixTwo (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ :=
  inlMatrixTwoStarHom M + (0, 1)

/-- Definitional equation for `CStarModule.perturbedInlMatrixTwo`. -/
lemma perturbedInlMatrixTwo_def (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    perturbedInlMatrixTwo M = inlMatrixTwoStarHom M + (0, 1) :=
  rfl

@[simp, grind =]
lemma perturbedInlMatrixTwo_apply (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    perturbedInlMatrixTwo M = (M, 1) := by
  rw [perturbedInlMatrixTwo_def, inlMatrixTwoStarHom_apply, Prod.mk_add_mk, add_zero, zero_add]

/-- `CStarModule.perturbedInlMatrixTwo` is not a Hilbert `C*`-module homomorphism, since it sends
`0` to `(0, 1) ≠ 0`. -/
theorem not_isHom_perturbedInlMatrixTwo :
    ¬ IsHom (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ)
        perturbedInlMatrixTwo := by
  intro h
  have h0 := h.map_zero
  rw [perturbedInlMatrixTwo_apply] at h0
  exact cstarMatrix_fin_two_one_ne_zero (congrArg Prod.snd h0)

/-- `CStarModule.perturbedInlMatrixTwo` is not a Hilbert `C*`-module `*-homomorphism`. -/
theorem not_isStarHom_perturbedInlMatrixTwo :
    ¬ IsStarHom (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ)
        perturbedInlMatrixTwo :=
  fun h ↦ not_isHom_perturbedInlMatrixTwo h.isHom

/-- Circle-linear defect bound `‖perturbedInlMatrixTwo (μ • M + N) - ...‖ ≤ 2` (equivalently
`1 * (‖M‖ ^ 0 + ‖N‖ ^ 0)`) for all `M, N : CStarMatrix (Fin 2) (Fin 2) ℂ` and `‖μ‖ = 1`. -/
theorem norm_perturbedInlMatrixTwo_circle_defect_le
    (M N : CStarMatrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) (hμ : ‖μ‖ = 1) :
    ‖perturbedInlMatrixTwo (μ • M + N) - μ • perturbedInlMatrixTwo M -
        perturbedInlMatrixTwo N‖ ≤ 1 * (‖M‖ ^ (0 : ℝ) + ‖N‖ ^ (0 : ℝ)) := by
  have hsub :
      perturbedInlMatrixTwo (μ • M + N) - μ • perturbedInlMatrixTwo M - perturbedInlMatrixTwo N =
        ((0 : CStarMatrix (Fin 2) (Fin 2) ℂ), -(μ • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) := by
    simp only [perturbedInlMatrixTwo_apply, Prod.smul_mk, Prod.mk_sub_mk]
    refine Prod.ext ?_ ?_ <;> abel_nf
  rw [hsub, Prod.norm_mk, norm_zero, norm_neg, norm_smul, hμ, norm_one_cstarMatrix_fin_two,
    Real.rpow_zero, Real.rpow_zero]
  norm_num

/-- Exact vanishing of the trilinear left inner-product defect of
`CStarModule.perturbedInlMatrixTwo` on `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem perturbedInlMatrixTwo_leftInner_smul_sub_eq_zero
    (M N P : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    perturbedInlMatrixTwo
        (CStarAlgebra.leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) M N • P) -
      CStarAlgebra.leftInner
        (CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ)
        (perturbedInlMatrixTwo M) (perturbedInlMatrixTwo N) • perturbedInlMatrixTwo P = 0 := by
  simp only [perturbedInlMatrixTwo_apply, leftInner_self_eq, smul_eq_mul, Prod.star_def, star_one,
    Prod.mk_mul_mk, mul_one, sub_self]

/-- Exact vanishing of the adjoint left inner-product defect of
`CStarModule.perturbedInlMatrixTwo` on `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem perturbedInlMatrixTwo_star_leftInner_smul_sub_eq_zero
    (M N P : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    perturbedInlMatrixTwo
        (star (CStarAlgebra.leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) M N) • P) -
      star (CStarAlgebra.leftInner
        (CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ)
        (perturbedInlMatrixTwo M) (perturbedInlMatrixTwo N)) • perturbedInlMatrixTwo P = 0 := by
  simp only [perturbedInlMatrixTwo_apply, leftInner_self_eq, smul_eq_mul, Prod.star_def, star_one,
    Prod.mk_mul_mk, mul_one, sub_self]

private lemma norm_sub_perturbedInlMatrixTwo_inlMatrixTwoStarHom
    (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ‖perturbedInlMatrixTwo M - inlMatrixTwoStarHom M‖ = 1 := by
  rw [perturbedInlMatrixTwo_apply, inlMatrixTwoStarHom_apply, Prod.mk_sub_mk, sub_self, sub_zero,
    Prod.norm_mk, norm_zero, norm_one_cstarMatrix_fin_two]
  norm_num

/-- On the non-commutative `2 × 2` matrix `C*`-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`, applying
`CStarModule.halfScaleStarHom` with constant gauge `φ _ _ _ = 2` and `L = 1 / 2` to the non-linear
perturbation `CStarModule.perturbedInlMatrixTwo` recovers `CStarModule.inlMatrixTwoStarHom`. -/
theorem halfScaleStarHom_perturbedInlMatrixTwo_eq :
    halfScaleStarHom (f := perturbedInlMatrixTwo) (φ := fun _ _ _ ↦ (2 : ℝ))
      (fun _ _ _ ↦ by positivity)
      (fun M N μ hμ ↦ by
        have h := norm_perturbedInlMatrixTwo_circle_defect_le M N μ hμ
        rw [Real.rpow_zero, Real.rpow_zero] at h
        linarith)
      (fun M N P ↦ by
        rw [perturbedInlMatrixTwo_leftInner_smul_sub_eq_zero, norm_zero]
        positivity)
      (fun M N P ↦ by
        rw [perturbedInlMatrixTwo_star_leftInner_smul_sub_eq_zero, norm_zero]
        positivity)
      (L := (1 / 2 : ℝ)) (by positivity) (by norm_num)
      (fun _ _ _ ↦ by norm_num) = inlMatrixTwoStarHom :=
  (eq_halfScaleStarHom_of_norm_sub_le _ _ _ _ _ _ _ (c := (1 / 2 : ℝ)) (by positivity)
    fun M ↦ by rw [norm_sub_perturbedInlMatrixTwo_inlMatrixTwoStarHom]; norm_num).symm

/-- On the non-commutative `2 × 2` matrix `C*`-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`, applying
`CStarModule.rassiasLtOneStarHom` at `p = 0`, `θ = 1` to the non-linear perturbation
`CStarModule.perturbedInlMatrixTwo` recovers `CStarModule.inlMatrixTwoStarHom`. -/
theorem rassiasLtOneStarHom_perturbedInlMatrixTwo_eq :
    rassiasLtOneStarHom (f := perturbedInlMatrixTwo) (p := 0) le_rfl zero_lt_one (θ := 1)
      zero_le_one
      norm_perturbedInlMatrixTwo_circle_defect_le
      (fun M N P ↦ by
        rw [perturbedInlMatrixTwo_leftInner_smul_sub_eq_zero, norm_zero]
        positivity)
      (fun M N P ↦ by
        rw [perturbedInlMatrixTwo_star_leftInner_smul_sub_eq_zero, norm_zero]
        positivity) = inlMatrixTwoStarHom :=
  (eq_rassiasLtOneStarHom_of_norm_sub_le le_rfl zero_lt_one zero_le_one _ _ _
    (c := 1) zero_le_one fun M ↦ by
      rw [norm_sub_perturbedInlMatrixTwo_inlMatrixTwoStarHom, Real.rpow_zero, mul_one]).symm

/-- Non-degenerate instantiation of `CStarModule.rassiasGtThreeStarHom` at `p = 4 > 3`, `θ = 1` on
the non-commutative `2 × 2` matrix `C*`-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`, recovering the
non-zero `*-homomorphism` `CStarModule.inlMatrixTwoStarHom`. -/
theorem rassiasGtThreeStarHom_inlMatrixTwo_eq :
    rassiasGtThreeStarHom (f := inlMatrixTwoStarHom) (p := 4) (by norm_num) (θ := 1) zero_le_one
      (fun M N μ _ ↦ by
        rw [map_add, map_smul, sub_sub, sub_self, norm_zero]
        positivity)
      (fun M N P ↦ by
        rw [StarHom.map_leftInner_smul, sub_self, norm_zero]
        positivity)
      (fun M N P ↦ by
        rw [StarHom.map_star_leftInner_smul, sub_self, norm_zero]
        positivity) = inlMatrixTwoStarHom :=
  (eq_rassiasGtThreeStarHom_of_norm_sub_le (by norm_num) zero_le_one _ _ _
    (c := 0) le_rfl fun M ↦ by rw [sub_self, norm_zero, zero_mul]).symm

end ConcreteWitness

end CStarModule

end Papers.arxiv_2503_18209
