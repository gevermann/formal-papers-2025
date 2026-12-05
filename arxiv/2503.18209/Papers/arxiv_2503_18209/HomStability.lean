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

public import PaperLib.Analysis.FunctionalEquation.CircleLinear
public import Papers.arxiv_2503_18209.Defs

import PaperLib.Topology.EMetricSpace.ScalingContraction

/-!
# Hyers–Ulam Stability of Hilbert C*-Module Homomorphisms

This module formalizes Section 2 of Sajjad Khan and Choonkil Park, *Hyers-Ulam stability of
homomorphisms and $\ast$-homomorphisms on Hilbert $C^*$-modules* (`arXiv:2503.18209v1`),
establishing generalized Hyers–Ulam and Hyers–Ulam–Rassias stability of homomorphisms between
left Hilbert `C*`-modules via the Cădariu–Radu fixed-point method.

Given a mapping `f : Ξ → F` from a left pre-Hilbert `A`-module `Ξ` into a complete left Hilbert
`B`-module `F` whose circle-linear defect `‖f (μ • x + y) - μ • f x - f y‖` (for `‖μ‖ = 1`) is
bounded by `φ x y 0` and whose trilinear inner-product defect
`‖f (⟨x, y⟩ • z) - ⟨f x, f y⟩ • f z‖` is bounded by `φ x y z`:

- Under the half-scale contraction hypothesis `φ x y z ≤ 2 * L * φ (2⁻¹ • x) (2⁻¹ • y) (2⁻¹ • z)`
  with `0 ≤ L < 1`, the dyadic limit `H x = lim_{n → ∞} 2⁻ⁿ • f (2ⁿ • x)` converges to the unique
  Hilbert `C*`-module homomorphism within `(2 - 2 * L)⁻¹ * φ x x 0` of `f` (and more generally
  within any nonnegative scalar multiple `c * φ x x 0`).
- Specializing to norm-power defects `θ * (‖x‖ ^ p + ‖y‖ ^ p)` and
  `θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)` for `0 ≤ p < 1` yields Hyers–Ulam–Rassias stability with
  bound `2 * θ / (2 - 2 ^ p) * ‖x‖ ^ p`, including the `p = 0` endpoint under `(0 : ℝ) ^ 0 = 1`.
- Under the double-scale contraction hypothesis `φ x y z ≤ (L / 8) * φ (2 • x) (2 • y) (2 • z)`
  with `0 ≤ L < 1`, the inverse dyadic limit `H x = lim_{n → ∞} 2ⁿ • f (2⁻ⁿ • x)` converges to the
  unique Hilbert `C*`-module homomorphism within `L / (8 - 8 * L) * φ x x 0` of `f`.
- Specializing to norm-power defects for `3 < p` yields Hyers–Ulam–Rassias stability with bound
  `2 * θ / (2 ^ p - 2 ^ 3) * ‖x‖ ^ p`.

Park's circle-homogeneity criterion for complex linearity is re-exported from
`PaperLib.Analysis.FunctionalEquation.CircleLinear` (`Complex.IsCircleHomogeneous.isLinearMap`,
`LinearMap.ofAddCircle`, `LinearMap.ofCircleAdd`).

## Main declarations

- `Papers.arxiv_2503_18209.CStarModule.exists_hom_of_half_scale`,
  `Papers.arxiv_2503_18209.CStarModule.halfScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_halfScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_halfScaleHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_halfScaleHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_hom_of_half_scale`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isHom_of_half_scale`: half-scale generalized
  Hyers–Ulam stability of Hilbert `C*`-module homomorphisms.
- `Papers.arxiv_2503_18209.CStarModule.exists_hom_rassias_lt_one`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasLtOneHom`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_rassiasLtOneHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_rassiasLtOneHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_rassiasLtOneHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_hom_rassias_lt_one`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isHom_rassias_lt_one`: Hyers–Ulam–Rassias
  stability for `0 ≤ p < 1`.
- `Papers.arxiv_2503_18209.CStarModule.exists_hom_of_double_scale`,
  `Papers.arxiv_2503_18209.CStarModule.doubleScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_doubleScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_doubleScaleHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_doubleScaleHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_hom_of_double_scale`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isHom_of_double_scale`: double-scale
  generalized Hyers–Ulam stability of Hilbert `C*`-module homomorphisms.
- `Papers.arxiv_2503_18209.CStarModule.rassiasGtThreeHom`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_rassiasGtThreeHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_rassiasGtThreeHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_rassiasGtThreeHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_hom_rassias_gt_three`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isHom_rassias_gt_three`: Hyers–Ulam–Rassias
  stability for `3 < p`.

## Source correspondence

- Source file: `main.tex` (Section 2, lines 177–379).
- `\label{c-linear}` (Lemma 2.1): `Complex.IsCircleHomogeneous.isLinearMap`,
  `LinearMap.ofAddCircle`, `LinearMap.ofCircleAdd` (re-exported from
  `PaperLib.Analysis.FunctionalEquation.CircleLinear`).
- `\label{theorem 1}` (Theorem 2.2, eqs. `\label{2.1}`): `CStarModule.exists_hom_of_half_scale`,
  `Papers.arxiv_2503_18209.CStarModule.halfScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.halfScaleHom_def`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_halfScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_halfScaleHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_halfScaleHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_hom_of_half_scale`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isHom_of_half_scale`.
- Corollary 2.3 (eqs. `\label{2.10}`):
  `Papers.arxiv_2503_18209.CStarModule.exists_hom_rassias_lt_one`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasLtOneHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasLtOneHom_def`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_rassiasLtOneHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_rassiasLtOneHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_rassiasLtOneHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_hom_rassias_lt_one`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isHom_rassias_lt_one`.
- `\label{theorem 2}` (Theorem 2.4, eqs. `\label{2.13}`):
  `Papers.arxiv_2503_18209.CStarModule.exists_hom_of_double_scale`,
  `Papers.arxiv_2503_18209.CStarModule.doubleScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.doubleScaleHom_def`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_doubleScaleHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_doubleScaleHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_doubleScaleHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_hom_of_double_scale`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isHom_of_double_scale`.
- Corollary 2.5: `Papers.arxiv_2503_18209.CStarModule.rassiasGtThreeHom`,
  `Papers.arxiv_2503_18209.CStarModule.rassiasGtThreeHom_def`,
  `Papers.arxiv_2503_18209.CStarModule.tendsto_rassiasGtThreeHom`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sub_rassiasGtThreeHom_le`,
  `Papers.arxiv_2503_18209.CStarModule.eq_rassiasGtThreeHom_of_norm_sub_le`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_hom_rassias_gt_three`,
  `Papers.arxiv_2503_18209.CStarModule.existsUnique_isHom_rassias_gt_three`.

## Formalization Notes

- None affecting theorem statements. (Note: in Corollary 2.3 at the endpoint `p = 0`, under the
  convention `0 ^ 0 = 1`, setting `φ(x, y, z) = θ (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)` gives
  `φ(x, y, 0) = 3 θ`, whereas the stated bound `2 θ / (2 - 2 ^ p) ‖x‖ ^ p = 2 θ` holds
  unaltered via the constant-gauge fixed-point argument; and in the proof display of
  `\label{theorem 2}`, `‖f(2x) - 2 f(x/2)‖` is a typographical slip for `‖f(x) - 2 f(x/2)‖`.)
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2503_18209

namespace CStarModule

/-! ### Private scaling and limit helpers -/

section Helpers

private lemma iterate_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (n : ℕ) (x : V) :
    (fun y : V ↦ c • y)^[n] x = c ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, smul_smul, ← pow_succ']

private lemma norm_two_smul_sub_le {Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] {f : Ξ → F} {B : ℝ} (x : Ξ)
    (h : ‖f ((1 : ℂ) • x + x) - (1 : ℂ) • f x - f x‖ ≤ B) :
    ‖f ((2 : ℂ) • x) - (2 : ℂ) • f x‖ ≤ B := by
  have h2x : (1 : ℂ) • x + x = (2 : ℂ) • x := by rw [one_smul, ← two_smul ℂ x]
  have h2fx : f ((2 : ℂ) • x) - (1 : ℂ) • f x - f x = f ((2 : ℂ) • x) - (2 : ℂ) • f x := by
    rw [one_smul, sub_sub, ← two_smul ℂ (f x)]
  rwa [h2x, h2fx] at h

private lemma norm_inv_two_smul_two_smul_sub_le {Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] {f : Ξ → F} {B : ℝ} (x : Ξ)
    (h : ‖f ((1 : ℂ) • x + x) - (1 : ℂ) • f x - f x‖ ≤ B) :
    ‖(2 : ℂ)⁻¹ • f ((2 : ℂ) • x) - f x‖ ≤ 1 / 2 * B := by
  have hsub : (2 : ℂ)⁻¹ • f ((2 : ℂ) • x) - f x =
      (2 : ℂ)⁻¹ • (f ((2 : ℂ) • x) - (2 : ℂ) • f x) := by
    rw [smul_sub, inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  rw [hsub, norm_smul, show ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left (norm_two_smul_sub_le x h) (by positivity)

private lemma existsUnique_hom_of_witness {A B Ξ F : Type*}
    [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [NormedAddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F]
    {f : Ξ → F} {bound : Ξ → ℝ} (H₀ : Hom A B Ξ F)
    (hbd : ∀ x : Ξ, ‖f x - H₀ x‖ ≤ bound x)
    (huniq : ∀ H' : Hom A B Ξ F, (∀ x : Ξ, ‖f x - H' x‖ ≤ bound x) → H' = H₀) :
    ∃! H : Hom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ bound x :=
  ⟨H₀, hbd, huniq⟩

private lemma existsUnique_isHom_of_witness {A B Ξ F : Type*}
    [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [NormedAddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F]
    {f : Ξ → F} {bound : Ξ → ℝ} (H₀ : Hom A B Ξ F)
    (hbd : ∀ x : Ξ, ‖f x - H₀ x‖ ≤ bound x)
    (huniq : ∀ H' : Hom A B Ξ F, (∀ x : Ξ, ‖f x - H' x‖ ≤ bound x) → H' = H₀) :
    ∃! H : Ξ → F, IsHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ bound x := by
  refine ⟨H₀, ⟨H₀.isHom_coe, hbd⟩, fun H' ⟨hH'_hom, hH'_bd⟩ ↦ ?_⟩
  have heq := huniq (Hom.ofIsHom H' hH'_hom)
    (fun x ↦ by simpa only [Hom.ofIsHom_apply] using hH'_bd x)
  exact funext fun x ↦ by simpa only [Hom.ofIsHom_apply] using DFunLike.congr_fun heq x

private lemma hom_eq_of_norm_sub_rpow_le {A B Ξ F : Type*}
    [NormedAddCommGroup Ξ] [NormedSpace ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Inner B F] [SMul B F]
    {H₀ H' : Hom A B Ξ F} {p c r : ℝ} (hr : 0 < r) (hrp : r⁻¹ * r ^ p < 1)
    (h : ∀ x : Ξ, ‖H₀ x - H' x‖ ≤ c * ‖x‖ ^ p) :
    H' = H₀ := by
  ext x
  have hq₀ : 0 ≤ r⁻¹ * r ^ p := mul_nonneg (by positivity) (Real.rpow_nonneg hr.le p)
  have hpow : ∀ n : ℕ, ‖H₀ x - H' x‖ ≤ c * (r⁻¹ * r ^ p) ^ n * ‖x‖ ^ p := by
    intro n
    have hc_ne : ((r : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr.ne')
    have hsmul : H₀ x - H' x =
        ((r : ℂ) ^ n)⁻¹ • (H₀ ((r : ℂ) ^ n • x) - H' ((r : ℂ) ^ n • x)) := by
      rw [map_smul H₀, map_smul H', ← smul_sub, inv_smul_smul₀ hc_ne]
    have hnorm_rn : ‖(r : ℂ) ^ n • x‖ ^ p = (r ^ p) ^ n * ‖x‖ ^ p := by
      rw [norm_smul, norm_pow, Complex.norm_of_nonneg hr.le,
        Real.mul_rpow (by positivity) (norm_nonneg x), ← Real.rpow_natCast r n,
        ← Real.rpow_mul hr.le, mul_comm (n : ℝ) p, Real.rpow_mul hr.le, Real.rpow_natCast]
    rw [hsmul, norm_smul, norm_inv, norm_pow, Complex.norm_of_nonneg hr.le]
    calc (r ^ n)⁻¹ * ‖H₀ ((r : ℂ) ^ n • x) - H' ((r : ℂ) ^ n • x)‖
        ≤ (r ^ n)⁻¹ * (c * ‖(r : ℂ) ^ n • x‖ ^ p) :=
          mul_le_mul_of_nonneg_left (h _) (by positivity)
      _ = c * (r⁻¹ * r ^ p) ^ n * ‖x‖ ^ p := by
          rw [hnorm_rn, ← inv_pow, mul_pow]
          ring
  have hlim : Tendsto (fun n : ℕ ↦ c * (r⁻¹ * r ^ p) ^ n * ‖x‖ ^ p) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hrp).const_mul c).mul_const (‖x‖ ^ p)
    simpa using h0
  have hle0 : ‖H₀ x - H' x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hpow)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle0)).symm

private lemma isHom_of_tendsto_real_pow_smul {A B Ξ F : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]
    {f T : Ξ → F} {r : ℝ} (hr : r ≠ 0)
    (hlim : ∀ x : Ξ, Tendsto (fun n : ℕ ↦ (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))) atTop (𝓝 (T x)))
    {ψ_add : Ξ → Ξ → ℕ → ℝ}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ∀ n : ℕ,
      ‖f (μ • ((r : ℂ) ^ n • x) + (r : ℂ) ^ n • y) -
        μ • f ((r : ℂ) ^ n • x) - f ((r : ℂ) ^ n • y)‖ ≤ ψ_add x y n)
    (hψ_add : ∀ x y : Ξ, Tendsto (fun n : ℕ ↦ ‖(r : ℂ) ^ n‖⁻¹ * ψ_add x y n) atTop (𝓝 0))
    {ψ_inner : Ξ → Ξ → Ξ → ℕ → ℝ}
    (hf_inner : ∀ (x y z : Ξ) (n : ℕ),
      ‖f (CStarAlgebra.leftInner A ((r : ℂ) ^ n • x) ((r : ℂ) ^ n • y) • ((r : ℂ) ^ n • z)) -
        CStarAlgebra.leftInner B (f ((r : ℂ) ^ n • x)) (f ((r : ℂ) ^ n • y)) •
          f ((r : ℂ) ^ n • z)‖ ≤ ψ_inner x y z n)
    (hψ_inner : ∀ x y z : Ξ,
      Tendsto (fun n : ℕ ↦ ‖(r : ℂ) ^ (3 * n)‖⁻¹ * ψ_inner x y z n) atTop (𝓝 0)) :
    IsHom A B T := by
  have hc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hcirc_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → T (μ • x + y) = μ • T x + T y := by
    intro x y μ hμ
    have hdiff_lim : Tendsto (fun n : ℕ ↦
        ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • (μ • x + y)) -
          (μ • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x)) +
            ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y)))
        atTop (𝓝 (T (μ • x + y) - (μ • T x + T y))) :=
      (hlim (μ • x + y)).sub (((hlim x).const_smul μ).add (hlim y))
    have hbound : ∀ n : ℕ,
        ‖((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • (μ • x + y)) -
          (μ • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x)) +
            ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y))‖ ≤
          ‖(r : ℂ) ^ n‖⁻¹ * ψ_add x y n := by
      intro n
      have halg : ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • (μ • x + y)) -
          (μ • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x)) +
            ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y)) =
          ((r : ℂ) ^ n)⁻¹ • (f (μ • ((r : ℂ) ^ n • x) + (r : ℂ) ^ n • y) -
            μ • f ((r : ℂ) ^ n • x) - f ((r : ℂ) ^ n • y)) := by
        rw [smul_add, smul_comm ((r : ℂ) ^ n) μ x, smul_sub, smul_sub,
          smul_comm μ ((r : ℂ) ^ n)⁻¹, sub_sub]
      rw [halg, norm_smul, norm_inv]
      exact mul_le_mul_of_nonneg_left (hf_add x y μ hμ n) (by positivity)
    have hzero : Tendsto (fun n : ℕ ↦
        ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • (μ • x + y)) -
          (μ • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x)) +
            ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y))) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ by positivity)
          (fun n ↦ by simpa only [sub_zero] using hbound n) (hψ_add x y)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hzero)
  refine isHom_iff.mpr ⟨Complex.forall_norm_eq_one_map_smul_add_iff_isLinearMap.mp hcirc_add, ?_⟩
  intro x y z
  have h3n : Tendsto (fun n : ℕ ↦ 3 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (by positivity)) tendsto_id
  have hlhs : Tendsto (fun n : ℕ ↦
      ((r : ℂ) ^ (3 * n))⁻¹ • f ((r : ℂ) ^ (3 * n) • (CStarAlgebra.leftInner A x y • z)))
      atTop (𝓝 (T (CStarAlgebra.leftInner A x y • z))) :=
    (hlim (CStarAlgebra.leftInner A x y • z)).comp h3n
  have hrhs : Tendsto (fun n : ℕ ↦
      CStarAlgebra.leftInner B (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))
        (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y)) • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z)))
      atTop (𝓝 (CStarAlgebra.leftInner B (T x) (T y) • T z)) := by
    have hprod : Tendsto (fun n : ℕ ↦
        (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x),
          (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y),
            ((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z))))
        atTop (𝓝 (T x, (T y, T z))) :=
      (hlim x).prodMk_nhds ((hlim y).prodMk_nhds (hlim z))
    exact ((continuous_leftInner_smul (A := B) (Ξ := F)).continuousAt.tendsto).comp hprod
  have hbound : ∀ n : ℕ,
      ‖((r : ℂ) ^ (3 * n))⁻¹ • f ((r : ℂ) ^ (3 * n) • (CStarAlgebra.leftInner A x y • z)) -
        CStarAlgebra.leftInner B (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))
          (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y)) • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z))‖ ≤
        ‖(r : ℂ) ^ (3 * n)‖⁻¹ * ψ_inner x y z n := by
    intro n
    have hpow3 : (r : ℂ) ^ n * star ((r : ℂ) ^ n) * (r : ℂ) ^ n = (r : ℂ) ^ (3 * n) := by
      rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← pow_add, ← pow_add]
      congr 1; omega
    have hinv3 : ((r : ℂ) ^ n)⁻¹ * star (((r : ℂ) ^ n)⁻¹) * ((r : ℂ) ^ n)⁻¹ =
        ((r : ℂ) ^ (3 * n))⁻¹ := by
      rw [star_inv₀, ← mul_inv, ← mul_inv, hpow3]
    have halg :
        ((r : ℂ) ^ (3 * n))⁻¹ • f ((r : ℂ) ^ (3 * n) • (CStarAlgebra.leftInner A x y • z)) -
          CStarAlgebra.leftInner B (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))
            (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y)) •
              (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z)) =
        ((r : ℂ) ^ (3 * n))⁻¹ •
          (f (CStarAlgebra.leftInner A ((r : ℂ) ^ n • x) ((r : ℂ) ^ n • y) • ((r : ℂ) ^ n • z)) -
            CStarAlgebra.leftInner B (f ((r : ℂ) ^ n • x)) (f ((r : ℂ) ^ n • y)) •
              f ((r : ℂ) ^ n • z)) := by
      rw [leftInner_smul_complex_smul, leftInner_smul_complex_smul, hpow3, hinv3, smul_sub]
    rw [halg, norm_smul, norm_inv]
    exact mul_le_mul_of_nonneg_left (hf_inner x y z n) (by positivity)
  have hzero : Tendsto (fun n : ℕ ↦
      ((r : ℂ) ^ (3 * n))⁻¹ • f ((r : ℂ) ^ (3 * n) • (CStarAlgebra.leftInner A x y • z)) -
        CStarAlgebra.leftInner B (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • x))
          (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • y)) • (((r : ℂ) ^ n)⁻¹ • f ((r : ℂ) ^ n • z)))
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ by positivity)
        (fun n ↦ by simpa only [sub_zero] using hbound n) (hψ_inner x y z)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hlhs.sub hrhs) hzero)

private lemma half_scale_pow_le {Ξ : Type*} [AddCommGroup Ξ] [Module ℂ Ξ]
    {φ : Ξ → Ξ → Ξ → ℝ} {L : ℝ} (hL₀ : 0 ≤ L)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z))
    (n : ℕ) (x y z : Ξ) :
    φ ((2 : ℂ) ^ n • x) ((2 : ℂ) ^ n • y) ((2 : ℂ) ^ n • z) ≤ (2 * L) ^ n * φ x y z := by
  have hstep : ∀ u v w : Ξ, φ ((2 : ℂ) • u) ((2 : ℂ) • v) ((2 : ℂ) • w) ≤ 2 * L * φ u v w := by
    intro u v w
    simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      hφ_scale ((2 : ℂ) • u) ((2 : ℂ) • v) ((2 : ℂ) • w)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, mul_smul, mul_smul, pow_succ', mul_assoc]
    exact (hstep _ _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma double_scale_pow_le {Ξ : Type*} [AddCommGroup Ξ] [Module ℂ Ξ]
    {φ : Ξ → Ξ → Ξ → ℝ} {L : ℝ} (hL₀ : 0 ≤ L)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z))
    (n : ℕ) (x y z : Ξ) :
    φ (((2 : ℂ) ^ n)⁻¹ • x) (((2 : ℂ) ^ n)⁻¹ • y) (((2 : ℂ) ^ n)⁻¹ • z) ≤
      (L / 8) ^ n * φ x y z := by
  have hstep : ∀ u v w : Ξ,
      φ ((2 : ℂ)⁻¹ • u) ((2 : ℂ)⁻¹ • v) ((2 : ℂ)⁻¹ • w) ≤ L / 8 * φ u v w := by
    intro u v w
    simpa only [smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using
      hφ_scale ((2 : ℂ)⁻¹ • u) ((2 : ℂ)⁻¹ • v) ((2 : ℂ)⁻¹ • w)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_inv_rev, mul_comm ((2 : ℂ) ^ n)⁻¹, mul_smul, mul_smul, mul_smul,
      pow_succ', mul_assoc]
    exact (hstep _ _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Helpers

/-! ### Generalized Hyers–Ulam stability under half-scaling -/

section HalfScale
variable {A B Ξ F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul B F] [CStarModule B F]

/-- Under half-scale gauge contraction `φ x y z ≤ 2 * L * φ (2⁻¹ • x) (2⁻¹ • y) (2⁻¹ • z)` with
`0 ≤ L < 1`, there exists a bundled Hilbert `C*`-module homomorphism `H : Hom A B Ξ F` realized as
the pointwise limit `lim_{n → ∞} 2⁻ⁿ • f (2ⁿ • x)`, satisfying the error bound
`‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0`, and unique among all homomorphisms within any
nonnegative scalar multiple `c * φ x x 0` of `f`. -/
theorem exists_hom_of_half_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) :
    ∃ H : Hom A B Ξ F,
      (∀ x : Ξ, Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ n)⁻¹ • f ((2 : ℂ) ^ n • x)) atTop (𝓝 (H x))) ∧
      (∀ x : Ξ, ‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0) ∧
      ∀ (H' : Hom A B Ξ F) {c : ℝ}, 0 ≤ c → (∀ x : Ξ, ‖f x - H' x‖ ≤ c * φ x x 0) → H' = H := by
  have hw : ∀ x : Ξ, φ ((2 : ℂ) • x) ((2 : ℂ) • x) 0 ≤ L * ‖(2 : ℂ)‖ * φ x x 0 := by
    intro x
    have h1 := half_scale_pow_le hL₀ hφ_scale 1 x x 0
    simp only [pow_one, smul_zero] at h1
    rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; linarith
  have hf_step : ∀ x : Ξ, ‖(2 : ℂ)⁻¹ • f ((2 : ℂ) • x) - f x‖ ≤ (1 / 2 : ℝ) * φ x x 0 :=
    fun x ↦ norm_inv_two_smul_two_smul_sub_le x (hf_add x x 1 norm_one)
  obtain ⟨T, -, -, hlim_raw, herr_raw, huniq⟩ :=
    WeightedFunctionSpace.exists_scaling_fixedPoint_of_norm_sub_le_real
      (φ := fun x ↦ φ x x 0) (fun x ↦ hφ_nonneg x x 0)
      (σ := fun x ↦ (2 : ℂ) • x) (μ := (2 : ℂ)) two_ne_zero hL₀ hL₁ hw
      (f := f) (C := (1 / 2 : ℝ)) (by positivity) hf_step
  have hlim : ∀ x : Ξ,
      Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ n)⁻¹ • f ((2 : ℂ) ^ n • x)) atTop (𝓝 (T x)) :=
    fun x ↦ (hlim_raw x).congr fun n ↦ by rw [inv_pow, iterate_smul]
  have hψ_add : ∀ x y : Ξ,
      Tendsto (fun n : ℕ ↦ ‖((2 : ℝ) : ℂ) ^ n‖⁻¹ * φ (((2 : ℝ) : ℂ) ^ n • x)
        (((2 : ℝ) : ℂ) ^ n • y) 0) atTop (𝓝 0) := by
    intro x y
    have hg : Tendsto (fun n : ℕ ↦ L ^ n * φ x y 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).mul_const (φ x y 0)
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (hφ_nonneg _ _ _)) (fun n ↦ ?_) hg
    have hpow := half_scale_pow_le hL₀ hφ_scale n x y 0
    simp only [Complex.ofReal_ofNat, smul_zero, norm_pow, Complex.norm_ofNat] at hpow ⊢
    calc ((2 : ℝ) ^ n)⁻¹ * φ ((2 : ℂ) ^ n • x) ((2 : ℂ) ^ n • y) 0
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 * L) ^ n * φ x y 0) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = L ^ n * φ x y 0 := by
          rw [← inv_pow, ← mul_assoc, ← mul_pow, show (2 : ℝ)⁻¹ * (2 * L) = L by ring]
  have hψ_inner : ∀ x y z : Ξ,
      Tendsto (fun n : ℕ ↦ ‖((2 : ℝ) : ℂ) ^ (3 * n)‖⁻¹ * φ (((2 : ℝ) : ℂ) ^ n • x)
        (((2 : ℝ) : ℂ) ^ n • y) (((2 : ℝ) : ℂ) ^ n • z)) atTop (𝓝 0) := by
    intro x y z
    have hL4_lt : L / 4 < 1 := by linarith
    have hg : Tendsto (fun n : ℕ ↦ (L / 4) ^ n * φ x y z) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hL4_lt).mul_const (φ x y z)
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (hφ_nonneg _ _ _)) (fun n ↦ ?_) hg
    have hpow := half_scale_pow_le hL₀ hφ_scale n x y z
    simp only [Complex.ofReal_ofNat, norm_pow, Complex.norm_ofNat] at hpow ⊢
    calc ((2 : ℝ) ^ (3 * n))⁻¹ * φ ((2 : ℂ) ^ n • x) ((2 : ℂ) ^ n • y) ((2 : ℂ) ^ n • z)
        ≤ ((2 : ℝ) ^ (3 * n))⁻¹ * ((2 * L) ^ n * φ x y z) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (L / 4) ^ n * φ x y z := by
          rw [pow_mul, ← inv_pow, ← mul_assoc, ← mul_pow,
            show ((2 : ℝ) ^ 3)⁻¹ * (2 * L) = L / 4 by ring]
  have hT_hom : IsHom A B T :=
    isHom_of_tendsto_real_pow_smul (r := 2) two_ne_zero
      (fun x ↦ by simpa only [Complex.ofReal_ofNat] using hlim x)
      (fun x y μ hμ n ↦ hf_add _ _ μ hμ) hψ_add
      (fun x y z n ↦ hf_inner _ _ _) hψ_inner
  refine ⟨Hom.ofIsHom T hT_hom, hlim, fun x ↦ ?_, fun H' {c} hc hH' ↦ ?_⟩
  · have hcoeff : (1 / 2 : ℝ) / (1 - L) = 1 / (2 - 2 * L) := by
      have h1 : 1 - L ≠ 0 := by linarith
      have h2 : 2 - 2 * L ≠ 0 := by linarith
      field_simp
    simpa only [Hom.ofIsHom_apply, hcoeff] using herr_raw x
  · exact Hom.ext (congrFun (huniq H' (fun x ↦ map_smul H' (2 : ℂ) x) ⟨c, hc, hH'⟩))

/-- Canonical bundled Hilbert `C*`-module homomorphism approximating `f : Ξ → F` under the
half-scale contraction hypothesis `φ x y z ≤ 2 * L * φ (2⁻¹ • x) (2⁻¹ • y) (2⁻¹ • z)`. -/
noncomputable def halfScaleHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) : Hom A B Ξ F :=
  (exists_hom_of_half_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose

/-- Definitional equation for `CStarModule.halfScaleHom`. -/
lemma halfScaleHom_def {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) :
    halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale =
      (exists_hom_of_half_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose :=
  rfl

/-- Pointwise dyadic limit representation
`lim_{n → ∞} 2⁻ⁿ • f (2ⁿ • x) = halfScaleHom ... x`. -/
theorem tendsto_halfScaleHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) (x : Ξ) :
    Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ n)⁻¹ • f ((2 : ℂ) ^ n • x)) atTop
      (𝓝 (halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x)) :=
  (exists_hom_of_half_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose_spec.1 x

/-- Pointwise stability estimate `‖f x - halfScaleHom ... x‖ ≤ 1 / (2 - 2 * L) * φ x x 0`. -/
theorem norm_sub_halfScaleHom_le {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) (x : Ξ) :
    ‖f x - halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x‖ ≤
      1 / (2 - 2 * L) * φ x x 0 :=
  (exists_hom_of_half_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose_spec.2.1 x

/-- Uniqueness of `CStarModule.halfScaleHom` among all Hilbert `C*`-module homomorphisms within
any nonnegative scalar multiple `c * φ x x 0` of `f`. -/
theorem eq_halfScaleHom_of_norm_sub_le {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z))
    {H' : Hom A B Ξ F} {c : ℝ} (hc : 0 ≤ c) (hH' : ∀ x : Ξ, ‖f x - H' x‖ ≤ c * φ x x 0) :
    H' = halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale :=
  (exists_hom_of_half_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose_spec.2.2 H' hc hH'

/-- Generalized Hyers–Ulam stability of bundled Hilbert `C*`-module homomorphisms under half-scale
gauge contraction: there exists a unique `H : Hom A B Ξ F` satisfying
`‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0` for all `x : Ξ`. -/
theorem existsUnique_hom_of_half_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) :
    ∃! H : Hom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0 :=
  existsUnique_hom_of_witness (halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale)
    (norm_sub_halfScaleHom_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale)
    (fun _ hH' ↦ eq_halfScaleHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale
      (div_nonneg zero_le_one (by linarith)) hH')

/-- Generalized Hyers–Ulam stability of unbundled Hilbert `C*`-module homomorphisms (`IsHom`) under
half-scale gauge contraction: there exists a unique `H : Ξ → F` satisfying `IsHom A B H` and
`‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0` for all `x : Ξ`. -/
theorem existsUnique_isHom_of_half_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ 2 * L * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z)) :
    ∃! H : Ξ → F, IsHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ 1 / (2 - 2 * L) * φ x x 0 :=
  existsUnique_isHom_of_witness (halfScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale)
    (norm_sub_halfScaleHom_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale)
    (fun _ hH' ↦ eq_halfScaleHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale
      (div_nonneg zero_le_one (by linarith)) hH')

end HalfScale

/-! ### Hyers–Ulam–Rassias stability for `0 ≤ p < 1` -/

section RassiasLtOne
variable {A B Ξ F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup Ξ] [NormedSpace ℂ Ξ] [SMul A Ξ] [CStarModule A Ξ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul B F] [CStarModule B F]

/-- Hyers–Ulam–Rassias existence, dyadic limit formula, error bound, and uniqueness for Hilbert
`C*`-module homomorphisms with norm-power exponent `0 ≤ p < 1` (including `p = 0`). -/
theorem exists_hom_rassias_lt_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃ H : Hom A B Ξ F,
      (∀ x : Ξ, Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ n)⁻¹ • f ((2 : ℂ) ^ n • x)) atTop (𝓝 (H x))) ∧
      (∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p) ∧
      ∀ (H' : Hom A B Ξ F) {c : ℝ}, 0 ≤ c → (∀ x : Ξ, ‖f x - H' x‖ ≤ c * ‖x‖ ^ p) → H' = H := by
  have h2p_lt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp₁
  have h2p_eq : 2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p :=
    calc 2 * (2 : ℝ) ^ (p - 1)
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + (p - 1)) := (Real.rpow_add two_pos 1 (p - 1)).symm
      _ = (2 : ℝ) ^ p := by ring_nf
  have hL₀ : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg zero_le_two _
  have hL₁ : (2 : ℝ) ^ (p - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · have hw : ∀ _ : Ξ, (1 : ℝ) ≤ (1 / 2 : ℝ) * ‖(2 : ℂ)‖ * (1 : ℝ) := by
      intro _; rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; norm_num
    have hf_step : ∀ x : Ξ, ‖(2 : ℂ)⁻¹ • f ((2 : ℂ) • x) - f x‖ ≤ θ * (1 : ℝ) := by
      intro x
      have h1 := norm_inv_two_smul_two_smul_sub_le x (hf_add x x 1 norm_one)
      simp only [Real.rpow_zero] at h1; linarith
    obtain ⟨T, -, -, hlim_raw, herr_raw, huniq⟩ :=
      WeightedFunctionSpace.exists_scaling_fixedPoint_of_norm_sub_le_real
        (φ := fun _ : Ξ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
        (σ := fun x ↦ (2 : ℂ) • x) (μ := (2 : ℂ)) two_ne_zero
        (L := (1 / 2 : ℝ)) (by positivity) (by norm_num) hw (f := f) (C := θ) hθ hf_step
    have hlim : ∀ x : Ξ,
        Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ n)⁻¹ • f ((2 : ℂ) ^ n • x)) atTop (𝓝 (T x)) :=
      fun x ↦ (hlim_raw x).congr fun n ↦ by rw [inv_pow, iterate_smul]
    have hψ_add : ∀ _ _ : Ξ,
        Tendsto (fun n : ℕ ↦ ‖((2 : ℝ) : ℂ) ^ n‖⁻¹ * (2 * θ)) atTop (𝓝 0) := by
      intro _ _
      have hrewrite : (fun n : ℕ ↦ ‖((2 : ℝ) : ℂ) ^ n‖⁻¹ * (2 * θ)) =
          fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (2 * θ) := by ext n; simp [norm_pow, inv_pow]
      rw [hrewrite]
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 * θ)
      simpa using h0
    have hψ_inner : ∀ _ _ _ : Ξ,
        Tendsto (fun n : ℕ ↦ ‖((2 : ℝ) : ℂ) ^ (3 * n)‖⁻¹ * (3 * θ)) atTop (𝓝 0) := by
      intro _ _ _
      have hrewrite : (fun n : ℕ ↦ ‖((2 : ℝ) : ℂ) ^ (3 * n)‖⁻¹ * (3 * θ)) =
          fun n : ℕ ↦ (1 / 8 : ℝ) ^ n * (3 * θ) := by
        ext n; rw [Complex.ofReal_ofNat, norm_pow, Complex.norm_ofNat, pow_mul, ← inv_pow]; norm_num
      rw [hrewrite]
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 8 : ℝ) < 1)).mul_const (3 * θ)
      simpa using h0
    have hT_hom : IsHom A B T :=
      isHom_of_tendsto_real_pow_smul (r := 2) two_ne_zero
        (fun x ↦ by simpa only [Complex.ofReal_ofNat] using hlim x)
        (fun x y μ hμ n ↦ by
          have h := hf_add (((2 : ℝ) : ℂ) ^ n • x) (((2 : ℝ) : ℂ) ^ n • y) μ hμ
          simp only [Real.rpow_zero] at h; linarith) hψ_add
        (fun x y z n ↦ by
          have h := hf_inner (((2 : ℝ) : ℂ) ^ n • x) (((2 : ℝ) : ℂ) ^ n • y)
            (((2 : ℝ) : ℂ) ^ n • z)
          simp only [Real.rpow_zero] at h; linarith) hψ_inner
    refine ⟨Hom.ofIsHom T hT_hom, hlim, fun x ↦ ?_, fun H' {c} hc hH' ↦ ?_⟩
    · simp only [Hom.ofIsHom_apply, Real.rpow_zero]; exact (herr_raw x).trans_eq (by ring)
    · refine Hom.ext (congrFun (huniq H' (fun x ↦ map_smul H' (2 : ℂ) x) ?_))
      exact ⟨c, hc, fun x ↦ by simpa only [Real.rpow_zero] using hH' x⟩
  · let φ : Ξ → Ξ → Ξ → ℝ := fun x y z ↦ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)
    have hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z := fun _ _ _ ↦ mul_nonneg hθ (by positivity)
    have h0_rpow : ‖(0 : Ξ)‖ ^ p = 0 := by rw [norm_zero, Real.zero_rpow hp_pos.ne']
    have hf_add' : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
        ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0 :=
      fun x y μ hμ ↦ by simpa only [φ, h0_rpow, add_zero] using hf_add x y μ hμ
    have hinv_rpow : ∀ w : Ξ, ‖(2 : ℂ)⁻¹ • w‖ ^ p = ((2 : ℝ) ^ p)⁻¹ * ‖w‖ ^ p := fun w ↦ by
      rw [norm_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num,
        Real.mul_rpow (by positivity) (norm_nonneg w), Real.inv_rpow zero_le_two]
    have hφ_scale : ∀ x y z : Ξ,
        φ x y z ≤ 2 * (2 : ℝ) ^ (p - 1) * φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • y) ((2 : ℂ)⁻¹ • z) := by
      intro x y z
      have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
      simp only [φ, hinv_rpow, h2p_eq]; apply le_of_eq; field_simp [h2p_ne]
    let H₀ := halfScaleHom hφ_nonneg hf_add' hf_inner hL₀ hL₁ hφ_scale
    have hbd₀ : ∀ x : Ξ, ‖f x - H₀ x‖ ≤ 2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p := by
      intro x
      have hle := norm_sub_halfScaleHom_le hφ_nonneg hf_add' hf_inner hL₀ hL₁ hφ_scale x
      have hrhs : 1 / (2 - 2 * (2 : ℝ) ^ (p - 1)) * φ x x 0 =
          2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p := by simp only [φ, h0_rpow, add_zero, h2p_eq]; ring
      rwa [hrhs] at hle
    refine ⟨H₀, tendsto_halfScaleHom hφ_nonneg hf_add' hf_inner hL₀ hL₁ hφ_scale, hbd₀, ?_⟩
    intro H' c hc hH'
    rcases eq_or_lt_of_le hθ with rfl | hθ_pos
    · have hf_eq : ∀ y : Ξ, f y = H₀ y := fun y ↦ by
        have hy := hbd₀ y
        simp only [mul_zero, zero_div, zero_mul, norm_le_zero_iff, sub_eq_zero] at hy; exact hy
      exact hom_eq_of_norm_sub_rpow_le (p := p) two_pos (by linarith)
        (fun x ↦ by rw [← hf_eq x]; exact hH' x)
    · refine eq_halfScaleHom_of_norm_sub_le hφ_nonneg hf_add' hf_inner hL₀ hL₁ hφ_scale
        (c := c / (2 * θ)) (div_nonneg hc (by positivity)) fun x ↦ ?_
      have hx : c / (2 * θ) * φ x x 0 = c * ‖x‖ ^ p := by
        simp only [φ, h0_rpow, add_zero]; field_simp [hθ_pos.ne']; ring
      rw [hx]; exact hH' x

/-- Canonical bundled Hilbert `C*`-module homomorphism approximating `f : Ξ → F` under the
Hyers–Ulam–Rassias norm-power bounds for `0 ≤ p < 1`. -/
noncomputable def rassiasLtOneHom {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    Hom A B Ξ F :=
  (exists_hom_rassias_lt_one hp₀ hp₁ hθ hf_add hf_inner).choose

/-- Definitional equation for `CStarModule.rassiasLtOneHom`. -/
lemma rassiasLtOneHom_def {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner =
      (exists_hom_rassias_lt_one hp₀ hp₁ hθ hf_add hf_inner).choose :=
  rfl

/-- Pointwise dyadic limit representation
`lim_{n → ∞} 2⁻ⁿ • f (2ⁿ • x) = rassiasLtOneHom ... x` for all `0 ≤ p < 1` (including `p = 0`). -/
theorem tendsto_rassiasLtOneHom {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) (x : Ξ) :
    Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ n)⁻¹ • f ((2 : ℂ) ^ n • x)) atTop
      (𝓝 (rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner x)) :=
  (exists_hom_rassias_lt_one hp₀ hp₁ hθ hf_add hf_inner).choose_spec.1 x

/-- Hyers–Ulam–Rassias error bound
`‖f x - rassiasLtOneHom ... x‖ ≤ 2 * θ / (2 - 2 ^ p) * ‖x‖ ^ p` for `0 ≤ p < 1`. -/
theorem norm_sub_rassiasLtOneHom_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) (x : Ξ) :
    ‖f x - rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner x‖ ≤
      2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p :=
  (exists_hom_rassias_lt_one hp₀ hp₁ hθ hf_add hf_inner).choose_spec.2.1 x

/-- Uniqueness of `CStarModule.rassiasLtOneHom` among all Hilbert `C*`-module homomorphisms within
any nonnegative scalar multiple `c * ‖x‖ ^ p` of `f` for `0 ≤ p < 1`. -/
theorem eq_rassiasLtOneHom_of_norm_sub_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    {H' : Hom A B Ξ F} {c : ℝ} (hc : 0 ≤ c) (hH' : ∀ x : Ξ, ‖f x - H' x‖ ≤ c * ‖x‖ ^ p) :
    H' = rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner :=
  (exists_hom_rassias_lt_one hp₀ hp₁ hθ hf_add hf_inner).choose_spec.2.2 H' hc hH'

/-- Hyers–Ulam–Rassias stability of bundled Hilbert `C*`-module homomorphisms for `0 ≤ p < 1`:
there exists a unique `H : Hom A B Ξ F` satisfying
`‖f x - H x‖ ≤ 2 * θ / (2 - 2 ^ p) * ‖x‖ ^ p` for all `x : Ξ`. -/
theorem existsUnique_hom_rassias_lt_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! H : Hom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p := by
  have h2p_lt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp₁
  exact existsUnique_hom_of_witness (rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner)
    (norm_sub_rassiasLtOneHom_le hp₀ hp₁ hθ hf_add hf_inner)
    (fun _ hH' ↦ eq_rassiasLtOneHom_of_norm_sub_le hp₀ hp₁ hθ hf_add hf_inner
      (div_nonneg (by positivity) (by linarith)) hH')

/-- Hyers–Ulam–Rassias stability of unbundled Hilbert `C*`-module homomorphisms (`IsHom`) for
`0 ≤ p < 1`: there exists a unique `H : Ξ → F` satisfying `IsHom A B H` and
`‖f x - H x‖ ≤ 2 * θ / (2 - 2 ^ p) * ‖x‖ ^ p` for all `x : Ξ`. -/
theorem existsUnique_isHom_rassias_lt_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! H : Ξ → F, IsHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / (2 - (2 : ℝ) ^ p) * ‖x‖ ^ p := by
  have h2p_lt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp₁
  exact existsUnique_isHom_of_witness (rassiasLtOneHom hp₀ hp₁ hθ hf_add hf_inner)
    (norm_sub_rassiasLtOneHom_le hp₀ hp₁ hθ hf_add hf_inner)
    (fun _ hH' ↦ eq_rassiasLtOneHom_of_norm_sub_le hp₀ hp₁ hθ hf_add hf_inner
      (div_nonneg (by positivity) (by linarith)) hH')

end RassiasLtOne

/-! ### Generalized Hyers–Ulam stability under double-scaling -/

section DoubleScale
variable {A B Ξ F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul B F] [CStarModule B F]

/-- Under double-scale gauge contraction `φ x y z ≤ (L / 8) * φ (2 • x) (2 • y) (2 • z)` with
`0 ≤ L < 1`, there exists a bundled Hilbert `C*`-module homomorphism `H : Hom A B Ξ F` realized as
the pointwise limit `lim_{n → ∞} 2ⁿ • f (2⁻ⁿ • x)`, satisfying the error bound
`‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0`, and unique among all homomorphisms within any
nonnegative scalar multiple `c * φ x x 0` of `f`. -/
theorem exists_hom_of_double_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) :
    ∃ H : Hom A B Ξ F,
      (∀ x : Ξ, Tendsto (fun n : ℕ ↦ (2 : ℂ) ^ n • f (((2 : ℂ) ^ n)⁻¹ • x)) atTop (𝓝 (H x))) ∧
      (∀ x : Ξ, ‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0) ∧
      ∀ (H' : Hom A B Ξ F) {c : ℝ}, 0 ≤ c → (∀ x : Ξ, ‖f x - H' x‖ ≤ c * φ x x 0) → H' = H := by
  have h1_scale : ∀ x : Ξ, φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • x) 0 ≤ L / 8 * φ x x 0 :=
    fun x ↦ by simpa only [pow_one, smul_zero] using double_scale_pow_le hL₀ hφ_scale 1 x x 0
  have hw : ∀ x : Ξ, φ ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • x) 0 ≤ L * ‖(2 : ℂ)⁻¹‖ * φ x x 0 := by
    intro x
    rw [show ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) by norm_num]
    nlinarith [h1_scale x, hφ_nonneg x x 0]
  have hf_step : ∀ x : Ξ, ‖((2 : ℂ)⁻¹)⁻¹ • f ((2 : ℂ)⁻¹ • x) - f x‖ ≤ L / 8 * φ x x 0 := by
    intro x
    have hhalf := norm_two_smul_sub_le ((2 : ℂ)⁻¹ • x)
      (hf_add ((2 : ℂ)⁻¹ • x) ((2 : ℂ)⁻¹ • x) 1 norm_one)
    rw [smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] at hhalf
    rw [inv_inv, norm_sub_rev]
    exact hhalf.trans (h1_scale x)
  obtain ⟨T, -, -, hlim_raw, herr_raw, huniq⟩ :=
    WeightedFunctionSpace.exists_scaling_fixedPoint_of_norm_sub_le_real
      (φ := fun x ↦ φ x x 0) (fun x ↦ hφ_nonneg x x 0)
      (σ := fun x ↦ (2 : ℂ)⁻¹ • x) (μ := (2 : ℂ)⁻¹) (inv_ne_zero two_ne_zero) hL₀ hL₁ hw
      (f := f) (C := L / 8) (by positivity) hf_step
  have hlim : ∀ x : Ξ,
      Tendsto (fun n : ℕ ↦ (2 : ℂ) ^ n • f (((2 : ℂ) ^ n)⁻¹ • x)) atTop (𝓝 (T x)) :=
    fun x ↦ (hlim_raw x).congr fun n ↦ by rw [inv_inv, iterate_smul, inv_pow]
  have hcast_half : ((2⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  have hψ_add : ∀ x y : Ξ,
      Tendsto (fun n : ℕ ↦ ‖((2⁻¹ : ℝ) : ℂ) ^ n‖⁻¹ * φ (((2⁻¹ : ℝ) : ℂ) ^ n • x)
        (((2⁻¹ : ℝ) : ℂ) ^ n • y) 0) atTop (𝓝 0) := by
    intro x y
    have hL4_lt : L / 4 < 1 := by linarith
    have hg : Tendsto (fun n : ℕ ↦ (L / 4) ^ n * φ x y 0) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hL4_lt).mul_const (φ x y 0)
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (hφ_nonneg _ _ _)) (fun n ↦ ?_) hg
    rw [hcast_half, inv_pow]
    have hpow := double_scale_pow_le hL₀ hφ_scale n x y 0
    simp only [smul_zero, norm_inv, norm_pow, Complex.norm_ofNat, inv_inv] at hpow ⊢
    calc (2 : ℝ) ^ n * φ (((2 : ℂ) ^ n)⁻¹ • x) (((2 : ℂ) ^ n)⁻¹ • y) 0
        ≤ (2 : ℝ) ^ n * ((L / 8) ^ n * φ x y 0) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (L / 4) ^ n * φ x y 0 := by
          rw [div_pow, div_pow, ← mul_assoc]
          congr 1; field_simp; rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]; ring
  have hψ_inner : ∀ x y z : Ξ,
      Tendsto (fun n : ℕ ↦ ‖((2⁻¹ : ℝ) : ℂ) ^ (3 * n)‖⁻¹ * φ (((2⁻¹ : ℝ) : ℂ) ^ n • x)
        (((2⁻¹ : ℝ) : ℂ) ^ n • y) (((2⁻¹ : ℝ) : ℂ) ^ n • z)) atTop (𝓝 0) := by
    intro x y z
    have hg : Tendsto (fun n : ℕ ↦ L ^ n * φ x y z) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).mul_const (φ x y z)
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (hφ_nonneg _ _ _)) (fun n ↦ ?_) hg
    rw [hcast_half, inv_pow, inv_pow]
    have hpow := double_scale_pow_le hL₀ hφ_scale n x y z
    simp only [norm_inv, norm_pow, Complex.norm_ofNat, inv_inv] at hpow ⊢
    calc (2 : ℝ) ^ (3 * n) *
          φ (((2 : ℂ) ^ n)⁻¹ • x) (((2 : ℂ) ^ n)⁻¹ • y) (((2 : ℂ) ^ n)⁻¹ • z)
        ≤ (2 : ℝ) ^ (3 * n) * ((L / 8) ^ n * φ x y z) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = L ^ n * φ x y z := by
          rw [pow_mul, ← mul_assoc, ← mul_pow, show (2 : ℝ) ^ 3 * (L / 8) = L by ring]
  have hT_hom : IsHom A B T :=
    isHom_of_tendsto_real_pow_smul (r := 2⁻¹) (by positivity)
      (fun x ↦ (hlim x).congr fun n ↦ by rw [hcast_half, inv_pow, inv_inv])
      (fun x y μ hμ n ↦ hf_add _ _ μ hμ) hψ_add
      (fun x y z n ↦ hf_inner _ _ _) hψ_inner
  refine ⟨Hom.ofIsHom T hT_hom, hlim, fun x ↦ ?_, fun H' {c} hc hH' ↦ ?_⟩
  · have hcoeff : L / 8 / (1 - L) = L / (8 - 8 * L) := by
      have h1 : 1 - L ≠ 0 := by linarith
      have h2 : 8 - 8 * L ≠ 0 := by linarith
      field_simp
    simpa only [Hom.ofIsHom_apply, hcoeff] using herr_raw x
  · exact Hom.ext (congrFun (huniq H' (fun x ↦ map_smul H' (2 : ℂ)⁻¹ x) ⟨c, hc, hH'⟩))

/-- Canonical bundled Hilbert `C*`-module homomorphism approximating `f : Ξ → F` under the
double-scale contraction hypothesis `φ x y z ≤ (L / 8) * φ (2 • x) (2 • y) (2 • z)`. -/
noncomputable def doubleScaleHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) : Hom A B Ξ F :=
  (exists_hom_of_double_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose

/-- Definitional equation for `CStarModule.doubleScaleHom`. -/
lemma doubleScaleHom_def {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) :
    doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale =
      (exists_hom_of_double_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose :=
  rfl

/-- Pointwise inverse dyadic limit representation
`lim_{n → ∞} 2ⁿ • f (2⁻ⁿ • x) = doubleScaleHom ... x`. -/
theorem tendsto_doubleScaleHom {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) (x : Ξ) :
    Tendsto (fun n : ℕ ↦ (2 : ℂ) ^ n • f (((2 : ℂ) ^ n)⁻¹ • x)) atTop
      (𝓝 (doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x)) :=
  (exists_hom_of_double_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose_spec.1 x

/-- Pointwise stability estimate `‖f x - doubleScaleHom ... x‖ ≤ L / (8 - 8 * L) * φ x x 0`. -/
theorem norm_sub_doubleScaleHom_le {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) (x : Ξ) :
    ‖f x - doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale x‖ ≤
      L / (8 - 8 * L) * φ x x 0 :=
  (exists_hom_of_double_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose_spec.2.1 x

/-- Uniqueness of `CStarModule.doubleScaleHom` among all Hilbert `C*`-module homomorphisms within
any nonnegative scalar multiple `c * φ x x 0` of `f`. -/
theorem eq_doubleScaleHom_of_norm_sub_le {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z))
    {H' : Hom A B Ξ F} {c : ℝ} (hc : 0 ≤ c) (hH' : ∀ x : Ξ, ‖f x - H' x‖ ≤ c * φ x x 0) :
    H' = doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale :=
  (exists_hom_of_double_scale hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale).choose_spec.2.2 H' hc hH'

/-- Generalized Hyers–Ulam stability of bundled Hilbert `C*`-module homomorphisms under
double-scale gauge contraction: there exists a unique `H : Hom A B Ξ F` satisfying
`‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0` for all `x : Ξ`. -/
theorem existsUnique_hom_of_double_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) :
    ∃! H : Hom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0 :=
  existsUnique_hom_of_witness (doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale)
    (norm_sub_doubleScaleHom_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale)
    (fun _ hH' ↦ eq_doubleScaleHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale
      (div_nonneg hL₀ (by linarith)) hH')

/-- Generalized Hyers–Ulam stability of unbundled Hilbert `C*`-module homomorphisms (`IsHom`) under
double-scale gauge contraction: there exists a unique `H : Ξ → F` satisfying `IsHom A B H` and
`‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0` for all `x : Ξ`. -/
theorem existsUnique_isHom_of_double_scale {f : Ξ → F} {φ : Ξ → Ξ → Ξ → ℝ}
    (hφ_nonneg : ∀ x y z : Ξ, 0 ≤ φ x y z)
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 → ‖f (μ • x + y) - μ • f x - f y‖ ≤ φ x y 0)
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) - CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ φ x y z)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hφ_scale : ∀ x y z : Ξ,
      φ x y z ≤ L / 8 * φ ((2 : ℂ) • x) ((2 : ℂ) • y) ((2 : ℂ) • z)) :
    ∃! H : Ξ → F, IsHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ L / (8 - 8 * L) * φ x x 0 :=
  existsUnique_isHom_of_witness (doubleScaleHom hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale)
    (norm_sub_doubleScaleHom_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale)
    (fun _ hH' ↦ eq_doubleScaleHom_of_norm_sub_le hφ_nonneg hf_add hf_inner hL₀ hL₁ hφ_scale
      (div_nonneg hL₀ (by linarith)) hH')

end DoubleScale

/-! ### Hyers–Ulam–Rassias stability for `3 < p` -/

private lemma rassias_gt_three_scale {Ξ : Type*} [SeminormedAddCommGroup Ξ] [NormedSpace ℂ Ξ]
    (p θ : ℝ) (x y z : Ξ) :
    θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p) ≤
      (2 : ℝ) ^ (3 - p) / 8 *
        (θ * (‖(2 : ℂ) • x‖ ^ p + ‖(2 : ℂ) • y‖ ^ p + ‖(2 : ℂ) • z‖ ^ p)) := by
  have h2_rpow : ∀ w : Ξ, ‖(2 : ℂ) • w‖ ^ p = (2 : ℝ) ^ p * ‖w‖ ^ p := fun w ↦ by
    rw [norm_smul, Complex.norm_ofNat, Real.mul_rpow zero_le_two (norm_nonneg w)]
  have hprod : (2 : ℝ) ^ (3 - p) * (2 : ℝ) ^ p = 8 := by
    rw [← Real.rpow_add two_pos, sub_add_cancel]; norm_num
  rw [h2_rpow, h2_rpow, h2_rpow]; apply le_of_eq
  calc θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)
      = ((2 : ℝ) ^ (3 - p) * (2 : ℝ) ^ p / 8) * (θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) := by
        rw [hprod]; ring
    _ = (2 : ℝ) ^ (3 - p) / 8 *
          (θ * ((2 : ℝ) ^ p * ‖x‖ ^ p + (2 : ℝ) ^ p * ‖y‖ ^ p + (2 : ℝ) ^ p * ‖z‖ ^ p)) := by
        ring

private lemma rassias_gt_three_add_zero {Ξ F : Type*} [SeminormedAddCommGroup Ξ] [Module ℂ Ξ]
    [SeminormedAddCommGroup F] [Module ℂ F] {p : ℝ} (hp : 3 < p) {θ : ℝ} {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (x y : Ξ) (μ : ℂ) (hμ : ‖μ‖ = 1) :
    ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖(0 : Ξ)‖ ^ p) := by
  have hp0 : p ≠ 0 := by linarith
  simpa only [norm_zero, Real.zero_rpow hp0, add_zero] using hf_add x y μ hμ

section RassiasGtThree
variable {A B Ξ F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup Ξ] [NormedSpace ℂ Ξ] [SMul A Ξ] [CStarModule A Ξ]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul B F] [CStarModule B F]

/-- Canonical bundled Hilbert `C*`-module homomorphism approximating `f : Ξ → F` under the
Hyers–Ulam–Rassias norm-power bounds for `3 < p`. -/
noncomputable def rassiasGtThreeHom {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    Hom A B Ξ F :=
  doubleScaleHom (φ := fun x y z ↦ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (fun _ _ _ ↦ mul_nonneg hθ (by positivity))
    (fun x y μ hμ ↦ by exact rassias_gt_three_add_zero hp hf_add x y μ hμ) hf_inner
    (L := (2 : ℝ) ^ (3 - p)) (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    (fun x y z ↦ by exact rassias_gt_three_scale p θ x y z)

/-- Definitional equation for `CStarModule.rassiasGtThreeHom`. -/
lemma rassiasGtThreeHom_def {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    rassiasGtThreeHom hp hθ hf_add hf_inner =
      doubleScaleHom (φ := fun x y z ↦ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
        (fun _ _ _ ↦ mul_nonneg hθ (by positivity))
        (fun x y μ hμ ↦ by exact rassias_gt_three_add_zero hp hf_add x y μ hμ) hf_inner
        (L := (2 : ℝ) ^ (3 - p)) (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
        (fun x y z ↦ by exact rassias_gt_three_scale p θ x y z) :=
  rfl

/-- Pointwise inverse dyadic limit representation
`lim_{n → ∞} 2ⁿ • f (2⁻ⁿ • x) = rassiasGtThreeHom ... x` for `3 < p`. -/
theorem tendsto_rassiasGtThreeHom {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) (x : Ξ) :
    Tendsto (fun n : ℕ ↦ (2 : ℂ) ^ n • f (((2 : ℂ) ^ n)⁻¹ • x)) atTop
      (𝓝 (rassiasGtThreeHom hp hθ hf_add hf_inner x)) :=
  tendsto_doubleScaleHom _ _ hf_inner _ _ _ x

/-- Hyers–Ulam–Rassias error bound
`‖f x - rassiasGtThreeHom ... x‖ ≤ 2 * θ / (2 ^ p - 2 ^ 3) * ‖x‖ ^ p` for `3 < p`. -/
theorem norm_sub_rassiasGtThreeHom_le {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) (x : Ξ) :
    ‖f x - rassiasGtThreeHom hp hθ hf_add hf_inner x‖ ≤
      2 * θ / ((2 : ℝ) ^ p - 2 ^ 3) * ‖x‖ ^ p := by
  have hle := norm_sub_doubleScaleHom_le (φ := fun x y z ↦ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    (fun _ _ _ ↦ mul_nonneg hθ (by positivity))
    (fun x y μ hμ ↦ rassias_gt_three_add_zero hp hf_add x y μ hμ) hf_inner
    (L := (2 : ℝ) ^ (3 - p)) (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    (fun x y z ↦ rassias_gt_three_scale p θ x y z) x
  have hp0 : p ≠ 0 := by linarith
  have h0_rpow : ‖(0 : Ξ)‖ ^ p = 0 := by rw [norm_zero, Real.zero_rpow hp0]
  have hL_pos : 0 < (2 : ℝ) ^ (3 - p) := Real.rpow_pos_of_pos two_pos _
  have hprod : (2 : ℝ) ^ (3 - p) * (2 : ℝ) ^ p = 8 := by
    rw [← Real.rpow_add two_pos, sub_add_cancel]; norm_num
  have h2p_gt : (8 : ℝ) < (2 : ℝ) ^ p := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp; norm_num at h; exact h
  have hrhs :
      (2 : ℝ) ^ (3 - p) / (8 - 8 * (2 : ℝ) ^ (3 - p)) *
          (θ * (‖x‖ ^ p + ‖x‖ ^ p + ‖(0 : Ξ)‖ ^ p)) =
        2 * θ / ((2 : ℝ) ^ p - 2 ^ 3) * ‖x‖ ^ p := by
    rw [h0_rpow, add_zero]
    have hden2 : (2 : ℝ) ^ p - 2 ^ 3 ≠ 0 := by norm_num; linarith
    have hden_eq : 8 - 8 * (2 : ℝ) ^ (3 - p) = (2 : ℝ) ^ (3 - p) * ((2 : ℝ) ^ p - 2 ^ 3) := by
      calc 8 - 8 * (2 : ℝ) ^ (3 - p)
          = (2 : ℝ) ^ (3 - p) * (2 : ℝ) ^ p - 8 * (2 : ℝ) ^ (3 - p) := by rw [hprod]
        _ = (2 : ℝ) ^ (3 - p) * ((2 : ℝ) ^ p - 2 ^ 3) := by ring
    rw [hden_eq]; field_simp [hL_pos.ne', hden2]; ring
  rwa [← rassiasGtThreeHom_def, hrhs] at hle

/-- Uniqueness of `CStarModule.rassiasGtThreeHom` among all Hilbert `C*`-module homomorphisms
within any nonnegative scalar multiple `c * ‖x‖ ^ p` of `f` for `3 < p`. -/
theorem eq_rassiasGtThreeHom_of_norm_sub_le {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))
    {H' : Hom A B Ξ F} {c : ℝ} (hc : 0 ≤ c) (hH' : ∀ x : Ξ, ‖f x - H' x‖ ≤ c * ‖x‖ ^ p) :
    H' = rassiasGtThreeHom hp hθ hf_add hf_inner := by
  have hp0 : p ≠ 0 := by linarith
  have h0_rpow : ‖(0 : Ξ)‖ ^ p = 0 := by rw [norm_zero, Real.zero_rpow hp0]
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · let H₀ := rassiasGtThreeHom hp le_rfl hf_add hf_inner
    have hf_eq : ∀ y : Ξ, f y = H₀ y := fun y ↦ by
      have hy := norm_sub_rassiasGtThreeHom_le hp le_rfl hf_add hf_inner y
      simp only [mul_zero, zero_div, zero_mul, norm_le_zero_iff, sub_eq_zero] at hy; exact hy
    have hrp : (2⁻¹ : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ p < 1 := by
      have hlt : (2⁻¹ : ℝ) ^ p < (2⁻¹ : ℝ) ^ (3 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by positivity) (by norm_num) hp
      norm_num at hlt ⊢; linarith
    exact hom_eq_of_norm_sub_rpow_le (r := 2⁻¹) (by positivity) hrp
      (fun x ↦ by rw [← hf_eq x]; exact hH' x)
  · rw [rassiasGtThreeHom_def]
    refine eq_doubleScaleHom_of_norm_sub_le _ _ hf_inner _ _ _
      (c := c / (2 * θ)) (div_nonneg hc (by positivity)) fun x ↦ ?_
    have hx : c / (2 * θ) * (θ * (‖x‖ ^ p + ‖x‖ ^ p + ‖(0 : Ξ)‖ ^ p)) = c * ‖x‖ ^ p := by
      rw [h0_rpow, add_zero]; field_simp [hθ_pos.ne']; ring
    rw [hx]; exact hH' x

/-- Hyers–Ulam–Rassias stability of bundled Hilbert `C*`-module homomorphisms for `3 < p`: there
exists a unique `H : Hom A B Ξ F` satisfying
`‖f x - H x‖ ≤ 2 * θ / (2 ^ p - 2 ^ 3) * ‖x‖ ^ p` for all `x : Ξ`. -/
theorem existsUnique_hom_rassias_gt_three {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! H : Hom A B Ξ F, ∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / ((2 : ℝ) ^ p - 2 ^ 3) * ‖x‖ ^ p := by
  have h2p_gt : (8 : ℝ) < (2 : ℝ) ^ p := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp; norm_num at h; exact h
  exact existsUnique_hom_of_witness (rassiasGtThreeHom hp hθ hf_add hf_inner)
    (norm_sub_rassiasGtThreeHom_le hp hθ hf_add hf_inner)
    (fun _ hH' ↦ eq_rassiasGtThreeHom_of_norm_sub_le hp hθ hf_add hf_inner
      (div_nonneg (by positivity) (by norm_num; linarith)) hH')

/-- Hyers–Ulam–Rassias stability of unbundled Hilbert `C*`-module homomorphisms (`IsHom`) for
`3 < p`: there exists a unique `H : Ξ → F` satisfying `IsHom A B H` and
`‖f x - H x‖ ≤ 2 * θ / (2 ^ p - 2 ^ 3) * ‖x‖ ^ p` for all `x : Ξ`. -/
theorem existsUnique_isHom_rassias_gt_three {p : ℝ} (hp : 3 < p) {θ : ℝ} (hθ : 0 ≤ θ) {f : Ξ → F}
    (hf_add : ∀ (x y : Ξ) (μ : ℂ), ‖μ‖ = 1 →
      ‖f (μ • x + y) - μ • f x - f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p))
    (hf_inner : ∀ x y z : Ξ,
      ‖f (CStarAlgebra.leftInner A x y • z) -
        CStarAlgebra.leftInner B (f x) (f y) • f z‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! H : Ξ → F, IsHom A B H ∧ ∀ x : Ξ, ‖f x - H x‖ ≤ 2 * θ / ((2 : ℝ) ^ p - 2 ^ 3) * ‖x‖ ^ p := by
  have h2p_gt : (8 : ℝ) < (2 : ℝ) ^ p := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp; norm_num at h; exact h
  exact existsUnique_isHom_of_witness (rassiasGtThreeHom hp hθ hf_add hf_inner)
    (norm_sub_rassiasGtThreeHom_le hp hθ hf_add hf_inner)
    (fun _ hH' ↦ eq_rassiasGtThreeHom_of_norm_sub_le hp hθ hf_add hf_inner
      (div_nonneg (by positivity) (by norm_num; linarith)) hH')

end RassiasGtThree

end CStarModule

end Papers.arxiv_2503_18209
