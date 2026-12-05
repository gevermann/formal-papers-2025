module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili and Samad Noeiaghdam,
   "A Chebyshev--Ritz Spectral Framework for Nonlinear Vibration of CNT-Reinforced Composite
   Beams", arXiv:2509.11946 (v1), https://arxiv.org/abs/2509.11946v1. Original paper copyright (c)
   2025 Maryam Jalili and Samad Noeiaghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and derivations formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

/-!
# Boundary-Adapted Chebyshev--Ritz Spectral Bases and Exponential Convergence

This module formalizes the spatial coordinate transformation, first-kind Chebyshev recurrence,
boundary-adapted Chebyshev--Ritz trial spaces, simply supported index analysis, and
Bernstein-ellipse $C^2([-1, 1])$ exponential spectral approximation bounds for the nonlinear
Euler--Bernoulli beam discretization in `arXiv:2509.11946v1` (Sections 3.1--3.3, 3.9, and 6.3).

## Main declarations

* Reference coordinate transformation and Chebyshev recurrence:
  `toRefCoord`, `fromRefCoord`, `refCoordEquiv`,
  `toRefCoord_fromRefCoord`, `fromRefCoord_toRefCoord`,
  `mem_Icc_iff_toRefCoord_mem_Icc`, `deriv_comp_toRefCoord`,
  `iteratedDeriv_two_comp_toRefCoord`, `integral_comp_toRefCoord`,
  `eval_chebyshevT_zero`, `eval_chebyshevT_one`,
  `eval_chebyshevT_add_two`.
* Clamped--clamped (C--C) boundary-adapted Chebyshev basis:
  `clampedBasisPoly`, `clampedBasisFun`,
  `natDegree_clampedBasisPoly`, `contDiff_clampedBasisFun`,
  `deriv_clampedBasisFun`, `iteratedDeriv_two_clampedBasisFun`,
  `clampedBasisFun_neg_one`, `clampedBasisFun_one`,
  `deriv_clampedBasisFun_neg_one`, `deriv_clampedBasisFun_one`,
  `linearIndependent_clampedBasisPoly`,
  `eq_zero_of_sum_clampedBasisFun_eq_zero_on_Icc`,
  `linearIndependent_clampedBasisFun`,
  `mem_span_clampedBasisPoly_iff`.
* Simply supported (S--S) boundary-adapted Chebyshev bases and fundamental mode analysis:
  `literalSSBasisPoly`, `literalSSBasisFun`,
  `simplySupportedBasisPoly`, `simplySupportedBasisFun`,
  `natDegree_simplySupportedBasisPoly`,
  `simplySupportedBasisFun_neg_one`, `simplySupportedBasisFun_one`,
  `linearIndependent_simplySupportedBasisPoly`,
  `eq_zero_of_sum_simplySupportedBasisFun_eq_zero_on_Icc`,
  `linearIndependent_simplySupportedBasisFun`,
  `mem_span_simplySupportedBasisPoly_iff`,
  `ssFundamentalMode`, `iteratedDeriv_four_ssFundamentalMode`,
  `literalSSBasisFun_iteratedDeriv_two_l2_error_ge`.
* Exponential $C^2([-1, 1])$ spectral convergence on Bernstein ellipses:
  `exists_clampedBasisFun_c2_approx_of_bernsteinEllipse`,
  `exists_simplySupportedBasisFun_c2_approx_of_bernsteinEllipse`,
  `exists_simplySupportedBasisFun_ssFundamentalMode_exp_conv`.

## Source correspondence

`15-sep-PAPER__1_.tex` (`arXiv:2509.11946v1`):
* Section 3.1: `toRefCoord`, `fromRefCoord`,
  `refCoordEquiv`, `mem_Icc_iff_toRefCoord_mem_Icc`,
  `deriv_comp_toRefCoord`, `iteratedDeriv_two_comp_toRefCoord`,
  `integral_comp_toRefCoord`, `eval_chebyshevT_zero`,
  `eval_chebyshevT_one`, `eval_chebyshevT_add_two`.
* Section 3.3.1:
  `clampedBasisPoly`, `clampedBasisFun`,
  `natDegree_clampedBasisPoly`, `clampedBasisFun_neg_one`,
  `clampedBasisFun_one`, `deriv_clampedBasisFun_neg_one`,
  `deriv_clampedBasisFun_one`, `linearIndependent_clampedBasisPoly`,
  `linearIndependent_clampedBasisFun`, `mem_span_clampedBasisPoly_iff`.
* Section 3.3.2:
  `literalSSBasisPoly`, `literalSSBasisFun`,
  `simplySupportedBasisPoly`, `simplySupportedBasisFun`,
  `natDegree_simplySupportedBasisPoly`,
  `linearIndependent_simplySupportedBasisPoly`,
  `linearIndependent_simplySupportedBasisFun`,
  `mem_span_simplySupportedBasisPoly_iff`,
  `ssFundamentalMode`,
  `literalSSBasisFun_iteratedDeriv_two_l2_error_ge`.
* Sections 3.1, 3.9, and 6.3:
  `exists_clampedBasisFun_c2_approx_of_bernsteinEllipse`,
  `exists_simplySupportedBasisFun_c2_approx_of_bernsteinEllipse`,
  `exists_simplySupportedBasisFun_ssFundamentalMode_exp_conv`.

## Formalization Notes

In `arXiv:2509.11946v1`, Section 3.3.2 writes the simply supported
trial functions as $\phi_j(\xi) = (1 - \xi^2)\,T_j(\xi)$ for $j = 1, \dots, N$ (formalized as
`literalSSBasisFun`), whereas the clamped--clamped formula in Section 3.3.1 uses the
zero-started Chebyshev index $T_{j-1}(\xi)$ for
$j = 1, \dots, N$. Starting at $T_1(\xi)$ omits the even quadratic mode
$(1 - \xi^2)\,T_0(\xi) = 1 - \xi^2$: because $\int_0^\pi T_m(\cos\theta)\,d\theta = 0$ for every
$m \ge 1$, every linear combination $v$ of `literalSSBasisFun` satisfies a weighted
zero-mean constraint that rules out approximating symmetric concave deflections. In particular,
`literalSSBasisFun_iteratedDeriv_two_l2_error_ge` shows that for the exact analytical
fundamental simply supported mode $\cos(\pi\xi / 2)$ (`ssFundamentalMode`), every
expansion in `literalSSBasisFun` of any order $N$ incurs curvature $L^2$ error
$\int_{-1}^1 (w''(\xi) - v''(\xi))^2\,d\xi \ge 1 / 64$. Using the index-aligned family
$\phi_j(\xi) = (1 - \xi^2)\,T_{j-1}(\xi)$ for $j = 1, \dots, N$
(`simplySupportedBasisFun`) spans all polynomials of degree $< N + 2$ vanishing at
$\pm 1$ (`mem_span_simplySupportedBasisPoly_iff`) and restores geometric convergence in
$C^2([-1, 1])$ (`exists_simplySupportedBasisFun_ssFundamentalMode_exp_conv`).
-/

@[expose] public section

open scoped Polynomial Topology

namespace Papers.arxiv_2509_11946

/-! ### Reference coordinate transformation and Chebyshev recurrence -/

/-- Affine map $\xi(x) = 2x / L - 1$ sending the physical beam domain $[0, L]$ onto the Chebyshev
reference interval $[-1, 1]$. -/
noncomputable def toRefCoord (L x : ℝ) : ℝ :=
  2 * x / L - 1

theorem toRefCoord_def (L x : ℝ) : toRefCoord L x = 2 * x / L - 1 := by rfl

/-- Inverse affine map $x(\xi) = (L / 2)(\xi + 1)$ sending the Chebyshev reference interval
$[-1, 1]$ onto $[0, L]$. -/
noncomputable def fromRefCoord (L ξ : ℝ) : ℝ :=
  (L / 2) * (ξ + 1)

theorem fromRefCoord_def (L ξ : ℝ) : fromRefCoord L ξ = (L / 2) * (ξ + 1) := by rfl

/-- `toRefCoord` is a left inverse to `fromRefCoord` when $L \neq 0$. -/
@[simp, grind =]
theorem toRefCoord_fromRefCoord {L : ℝ} (hL : L ≠ 0) (ξ : ℝ) :
    toRefCoord L (fromRefCoord L ξ) = ξ := by
  rw [toRefCoord_def, fromRefCoord_def]
  field_simp [hL]
  ring

/-- `fromRefCoord` is a left inverse to `toRefCoord` when $L \neq 0$. -/
@[simp, grind =]
theorem fromRefCoord_toRefCoord {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    fromRefCoord L (toRefCoord L x) = x := by
  rw [fromRefCoord_def, toRefCoord_def]
  field_simp [hL]
  ring

/-- Bundled equivalence between the physical coordinate $x \in \mathbb{R}$ and the reference
coordinate $\xi \in \mathbb{R}$ for $L \neq 0$. -/
noncomputable def refCoordEquiv {L : ℝ} (hL : L ≠ 0) : ℝ ≃ ℝ where
  toFun := toRefCoord L
  invFun := fromRefCoord L
  left_inv := fromRefCoord_toRefCoord hL
  right_inv := toRefCoord_fromRefCoord hL

@[simp, grind =]
theorem refCoordEquiv_apply {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    refCoordEquiv hL x = toRefCoord L x := by rfl

@[simp, grind =]
theorem refCoordEquiv_symm_apply {L : ℝ} (hL : L ≠ 0) (ξ : ℝ) :
    (refCoordEquiv hL).symm ξ = fromRefCoord L ξ := by rfl

@[simp, grind =]
theorem toRefCoord_zero (L : ℝ) : toRefCoord L 0 = -1 := by simp [toRefCoord_def]

@[simp, grind =]
theorem toRefCoord_self {L : ℝ} (hL : L ≠ 0) : toRefCoord L L = 1 := by
  rw [toRefCoord_def, mul_div_cancel_right₀ 2 hL]
  norm_num

@[simp, grind =]
theorem fromRefCoord_neg_one (L : ℝ) : fromRefCoord L (-1) = 0 := by simp [fromRefCoord_def]

@[simp, grind =]
theorem fromRefCoord_one (L : ℝ) : fromRefCoord L 1 = L := by rw [fromRefCoord_def]; ring

/-- For $L > 0$, a physical point $x$ lies in $[0, L]$ if and only if `toRefCoord L x` lies in
$[-1, 1]$. -/
theorem mem_Icc_iff_toRefCoord_mem_Icc {L : ℝ} (hL : 0 < L) {x : ℝ} :
    x ∈ Set.Icc 0 L ↔ toRefCoord L x ∈ Set.Icc (-1) 1 := by
  rw [Set.mem_Icc, Set.mem_Icc, toRefCoord_def]
  constructor
  · rintro ⟨hx0, hxL⟩
    exact ⟨by linarith [div_nonneg (by linarith : 0 ≤ 2 * x) hL.le],
      by linarith [(div_le_iff₀ hL).mpr (by linarith : 2 * x ≤ 2 * L)]⟩
  · rintro ⟨h1, h2⟩
    have hnn : 0 ≤ 2 * x := by
      have h0 : 0 ≤ 2 * x / L := by linarith
      rwa [le_div_iff₀ hL, zero_mul] at h0
    have hle : 2 * x ≤ 2 * L := (div_le_iff₀ hL).mp (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- For $L > 0$, a reference point $\xi$ lies in $[-1, 1]$ if and only if `fromRefCoord L ξ` lies in
$[0, L]$. -/
theorem mem_Icc_iff_fromRefCoord_mem_Icc {L : ℝ} (hL : 0 < L) {ξ : ℝ} :
    ξ ∈ Set.Icc (-1) 1 ↔ fromRefCoord L ξ ∈ Set.Icc 0 L := by
  rw [mem_Icc_iff_toRefCoord_mem_Icc hL, toRefCoord_fromRefCoord hL.ne']

/-- First-order spatial chain rule $\partial_x (f \circ \xi)(x) = (2 / L) f'(\xi(x))$ under
`toRefCoord`. -/
theorem deriv_comp_toRefCoord (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ f (toRefCoord L y)) x = (2 / L) * deriv f (toRefCoord L x) := by
  rcases eq_or_ne L 0 with rfl | hL
  · have hconst : (fun y : ℝ ↦ f (toRefCoord 0 y)) = fun _ ↦ f (-1) :=
      funext fun y ↦ by simp [toRefCoord_def]
    rw [hconst, deriv_const, div_zero, zero_mul]
  · have hto : HasDerivAt (toRefCoord L) (2 / L) x := by
      have hid : HasDerivAt (fun y : ℝ ↦ (2 / L) * y - 1) (2 / L) x := by
        simpa [mul_one] using ((hasDerivAt_id x).const_mul (2 / L)).sub_const 1
      refine hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [toRefCoord_def]
      ring
    by_cases hdf : DifferentiableAt ℝ f (toRefCoord L x)
    · have hc := (hdf.hasDerivAt.comp x hto).deriv
      simpa only [Function.comp_def, mul_comm] using hc
    · rw [deriv_zero_of_not_differentiableAt hdf, mul_zero]
      refine deriv_zero_of_not_differentiableAt fun hcomp ↦ hdf ?_
      let ξ : ℝ := toRefCoord L x
      have hfrom : DifferentiableAt ℝ (fromRefCoord L) ξ := by
        unfold fromRefCoord
        fun_prop
      have hcomp0 : DifferentiableAt ℝ (fun y ↦ f (toRefCoord L y)) (fromRefCoord L ξ) := by
        rwa [fromRefCoord_toRefCoord hL x]
      have hcomp1 := DifferentiableAt.comp ξ hcomp0 hfrom
      have heq : ((fun y ↦ f (toRefCoord L y)) ∘ fromRefCoord L) = f :=
        funext fun η ↦ by simp [toRefCoord_fromRefCoord hL η]
      rwa [heq] at hcomp1

/-- Second-order spatial chain rule $\partial_x^2 (f \circ \xi)(x) = (2 / L)^2 f''(\xi(x))$ under
`toRefCoord`. -/
theorem iteratedDeriv_two_comp_toRefCoord (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f (toRefCoord L y)) x =
      (2 / L) ^ 2 * iteratedDeriv 2 f (toRefCoord L x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun y ↦ f (toRefCoord L y)) = fun y ↦ (2 / L) * deriv f (toRefCoord L y) :=
    funext (deriv_comp_toRefCoord L f)
  rw [hfun, deriv_const_mul_field, deriv_comp_toRefCoord L (deriv f) x]
  ring

/-- Change-of-variables identity $\int_0^L g(\xi(x))\,dx = (L / 2)\int_{-1}^1 g(\xi)\,d\xi$ for
$L > 0$. -/
theorem integral_comp_toRefCoord {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..L, g (toRefCoord L x) = (L / 2) * ∫ ξ in (-1 : ℝ)..1, g ξ := by
  have h2L : (2 / L : ℝ) ≠ 0 := div_ne_zero two_ne_zero hL.ne'
  have hfun : (fun x : ℝ ↦ g (toRefCoord L x)) = fun x : ℝ ↦ g ((2 / L) * x + (-1)) := by
    ext x
    rw [toRefCoord_def]
    ring_nf
  rw [hfun, intervalIntegral.integral_comp_mul_add g h2L (-1)]
  have ha : (2 / L) * (0 : ℝ) + (-1) = -1 := by ring
  have hb : (2 / L) * L + (-1) = 1 := by field_simp [hL.ne']; ring
  rw [ha, hb, smul_eq_mul, inv_div]

/-- Zeroth first-kind Chebyshev evaluation $T_0(\xi) = 1$. -/
theorem eval_chebyshevT_zero (ξ : ℝ) : (Polynomial.Chebyshev.T ℝ 0).eval ξ = 1 := by simp

/-- First-degree first-kind Chebyshev evaluation $T_1(\xi) = \xi$. -/
theorem eval_chebyshevT_one (ξ : ℝ) : (Polynomial.Chebyshev.T ℝ 1).eval ξ = ξ := by simp

/-- Three-term evaluation recurrence $T_{n+2}(\xi) = 2\xi\,T_{n+1}(\xi) - T_n(\xi)$ for first-kind
Chebyshev polynomials over $\mathbb{R}$. -/
theorem eval_chebyshevT_add_two (n : ℕ) (ξ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (n + 2 : ℕ)).eval ξ =
      2 * ξ * (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval ξ -
        (Polynomial.Chebyshev.T ℝ (n : ℕ)).eval ξ := by
  have h := congr_arg (Polynomial.eval ξ) (Polynomial.Chebyshev.T_add_two ℝ (n : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h
  exact h

/-! ### Shared polynomial multiplier infrastructure -/

private lemma degree_one_sub_X_sq : (1 - Polynomial.X ^ 2 : ℝ[X]).degree = 2 := by
  have h1 : (1 : ℝ[X]).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]; decide
  rw [sub_eq_add_neg, Polynomial.degree_add_eq_right_of_degree_lt (by rwa [Polynomial.degree_neg]),
    Polynomial.degree_neg, Polynomial.degree_X_pow]; rfl

private lemma one_sub_X_sq_ne_zero : (1 - Polynomial.X ^ 2 : ℝ[X]) ≠ 0 := by
  intro h0; have hd := degree_one_sub_X_sq; simp [h0] at hd

private lemma degree_one_sub_X_sq_sq : ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ 2).degree = 4 := by
  rw [Polynomial.degree_pow, degree_one_sub_X_sq]; rfl

private lemma one_sub_X_sq_sq_ne_zero : ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ 2) ≠ 0 :=
  pow_ne_zero 2 one_sub_X_sq_ne_zero

private lemma degree_mul_chebyshevT {B : ℝ[X]} {d : ℕ}
    (hB : B.degree = (d : WithBot ℕ)) (k : ℕ) :
    (B * Polynomial.Chebyshev.T ℝ k).degree = ((k + d : ℕ) : WithBot ℕ) := by
  have hT_deg : (Polynomial.Chebyshev.T ℝ k).degree = (k : WithBot ℕ) := by
    rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
  rw [Polynomial.degree_mul, hB, hT_deg]
  push_cast
  exact add_comm _ _

private lemma linearIndependent_mul_chebyshevT {B : ℝ[X]} (hB : B ≠ 0) :
    LinearIndependent ℝ (fun k : ℕ ↦ B * Polynomial.Chebyshev.T ℝ k) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hfact : B * (∑ j ∈ s, g j • Polynomial.Chebyshev.T ℝ j) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hsum
    rw [Algebra.mul_smul_comm]
  have hsumT : ∑ j ∈ s, g j • Polynomial.Chebyshev.T ℝ j = 0 :=
    (mul_eq_zero.mp hfact).resolve_left hB
  exact linearIndependent_iff'.mp Polynomial.Chebyshev.chebyshevTBasis.linearIndependent s g
    (by simpa using hsumT) i hi

private lemma eq_zero_of_sum_mul_chebyshevT_eval_eq_zero_on_Icc {B : ℝ[X]} (hB : B ≠ 0)
    {N : ℕ} {c : Fin N → ℝ}
    (h : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1,
      ∑ j : Fin N, c j * (B * Polynomial.Chebyshev.T ℝ j.1).eval ξ = 0) :
    c = 0 := by
  let P : ℝ[X] := ∑ j : Fin N, c j • (B * Polynomial.Chebyshev.T ℝ j.1)
  have hP_root : Set.Icc (-1 : ℝ) 1 ⊆ {ξ : ℝ | P.IsRoot ξ} := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_smul, smul_eq_mul] using h ξ hξ
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot P
      (Set.Infinite.mono hP_root (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)))
  have hli : LinearIndependent ℝ (fun j : Fin N ↦ B * Polynomial.Chebyshev.T ℝ j.1) :=
    (linearIndependent_mul_chebyshevT hB).comp (Fin.val : Fin N → ℕ) Fin.val_injective
  funext j
  exact linearIndependent_iff'.mp hli Finset.univ c hP0 j (Finset.mem_univ j)

private lemma mem_span_mul_chebyshevT_fin_iff {B : ℝ[X]} {d : ℕ}
    (hB : B.degree = (d : WithBot ℕ)) (N : ℕ) (P : ℝ[X]) :
    P ∈ Submodule.span ℝ (Set.range (fun j : Fin N ↦ B * Polynomial.Chebyshev.T ℝ j.1)) ↔
      P.degree < ((N + d : ℕ) : WithBot ℕ) ∧ B ∣ P := by
  constructor
  · intro hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨j, rfl⟩
      refine ⟨?_, dvd_mul_right B _⟩
      rw [degree_mul_chebyshevT hB j.1]
      exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right j.isLt d)
    · exact ⟨WithBot.bot_lt_coe _, dvd_zero B⟩
    · rintro p q _ _ ⟨hp_deg, hp_dvd⟩ ⟨hq_deg, hq_dvd⟩
      exact ⟨(Polynomial.degree_add_le p q).trans_lt (max_lt hp_deg hq_deg), dvd_add hp_dvd hq_dvd⟩
    · rintro a p _ ⟨hp_deg, hp_dvd⟩
      refine ⟨(Polynomial.degree_smul_le a p).trans_lt hp_deg, ?_⟩
      rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right hp_dvd _
  · rintro ⟨hP_deg, Q, rfl⟩
    rcases N with _ | m
    · rcases eq_or_ne Q 0 with rfl | hQ0
      · simp
      · rw [Polynomial.degree_mul, hB, zero_add] at hP_deg
        have hQ_ge : (0 : WithBot ℕ) ≤ Q.degree := Polynomial.zero_le_degree_iff.mpr hQ0
        exact (not_lt_of_ge (le_add_of_nonneg_right hQ_ge) hP_deg).elim
    · rcases eq_or_ne Q 0 with rfl | hQ0
      · simp
      · have hQ_le : Q ∈ Polynomial.degreeLE ℝ m := by
          rw [Polynomial.degree_mul, hB] at hP_deg
          obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp (Polynomial.degree_ne_bot.mpr hQ0)
          have hr' : Q.degree = (r : WithBot ℕ) := hr.symm
          rw [hr', ← Nat.cast_add] at hP_deg
          rw [Polynomial.mem_degreeLE, hr']
          exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hP_deg; omega)
        have hBQ : B * Q = ∑ j : Fin (m + 1),
            (Polynomial.Chebyshev.chebyshevReprCoeff m Q hQ_le j) •
              (B * Polynomial.Chebyshev.T ℝ j.1) := by
          nth_rw 1 [Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hQ_le]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Polynomial.smul_eq_C_mul, mul_left_comm]
        rw [hBQ]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma isCoprime_X_sub_one_X_add_one :
    IsCoprime (Polynomial.X - 1 : ℝ[X]) (Polynomial.X + 1 : ℝ[X]) :=
  ⟨Polynomial.C (-1 / 2 : ℝ), Polynomial.C (1 / 2 : ℝ), by
    ext n
    rcases n with _ | _ | n <;> simp <;> ring⟩

private lemma sq_X_sub_C_dvd_of_eval_and_deriv_eq_zero {P : ℝ[X]} {a : ℝ}
    (h0 : P.eval a = 0) (h1 : P.derivative.eval a = 0) :
    (Polynomial.X - Polynomial.C a) ^ 2 ∣ P := by
  obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hQ0 : Q.eval a = 0 := by simpa [Polynomial.derivative_mul] using h1
  obtain ⟨R, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
  exact ⟨R, by ring⟩

/-! ### Clamped--clamped (C--C) boundary-adapted Chebyshev basis -/

/-- The $k$-th clamped--clamped Chebyshev trial polynomial
$\Phi_k^{\mathrm{CC}}(X) = (1 - X^2)^2\,T_k(X)$ ($k = j - 1$ for $j = 1, \dots, N$). -/
noncomputable def clampedBasisPoly (k : ℕ) : ℝ[X] :=
  (1 - Polynomial.X ^ 2) ^ 2 * Polynomial.Chebyshev.T ℝ k

theorem clampedBasisPoly_def (k : ℕ) :
    clampedBasisPoly k = (1 - Polynomial.X ^ 2) ^ 2 * Polynomial.Chebyshev.T ℝ k := by rfl

/-- Real evaluation $\phi_{k+1}^{\mathrm{CC}}(\xi) = (1 - \xi^2)^2\,T_k(\xi)$ of the $k$-th
clamped--clamped Chebyshev trial polynomial. -/
noncomputable def clampedBasisFun (k : ℕ) (ξ : ℝ) : ℝ :=
  (clampedBasisPoly k).eval ξ

theorem clampedBasisFun_def (k : ℕ) (ξ : ℝ) :
    clampedBasisFun k ξ = (clampedBasisPoly k).eval ξ := by rfl

theorem clampedBasisFun_eq_mul_eval_T (k : ℕ) (ξ : ℝ) :
    clampedBasisFun k ξ = (1 - ξ ^ 2) ^ 2 * (Polynomial.Chebyshev.T ℝ k).eval ξ := by
  simp [clampedBasisFun_def, clampedBasisPoly_def]

/-- Exact `WithBot ℕ` degree $(k + 4)$ of `clampedBasisPoly k`. -/
theorem degree_clampedBasisPoly (k : ℕ) :
    (clampedBasisPoly k).degree = ((k + 4 : ℕ) : WithBot ℕ) :=
  degree_mul_chebyshevT degree_one_sub_X_sq_sq k

/-- Every clamped--clamped Chebyshev trial polynomial is nonzero. -/
theorem clampedBasisPoly_ne_zero (k : ℕ) : clampedBasisPoly k ≠ 0 :=
  Polynomial.ne_zero_of_degree_gt (by rw [degree_clampedBasisPoly]; exact WithBot.bot_lt_coe _)

/-- Exact natural degree $\deg(\Phi_k^{\mathrm{CC}}) = k + 4$. -/
theorem natDegree_clampedBasisPoly (k : ℕ) :
    (clampedBasisPoly k).natDegree = k + 4 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_clampedBasisPoly k)

/-- Smoothness ($C^\infty$) of every clamped--clamped Chebyshev basis function on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_clampedBasisFun (k : ℕ) : ContDiff ℝ ⊤ (clampedBasisFun k) :=
  Polynomial.contDiff_eval (clampedBasisPoly k) ⊤

/-- First derivative of `clampedBasisFun k` via formal polynomial differentiation. -/
theorem deriv_clampedBasisFun (k : ℕ) (ξ : ℝ) :
    deriv (clampedBasisFun k) ξ = (clampedBasisPoly k).derivative.eval ξ :=
  (clampedBasisPoly k).deriv

/-- Second derivative of `clampedBasisFun k` via formal polynomial differentiation. -/
theorem iteratedDeriv_two_clampedBasisFun (k : ℕ) (ξ : ℝ) :
    iteratedDeriv 2 (clampedBasisFun k) ξ = (clampedBasisPoly k).derivative.derivative.eval ξ := by
  rw [show clampedBasisFun k = fun y ↦ (clampedBasisPoly k).eval y from rfl]
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
    Polynomial.iteratedDeriv_eval (clampedBasisPoly k) 2 ξ

/-- Zero-deflection boundary condition $\phi^{\mathrm{CC}}_k(-1) = 0$ at the left clamped end. -/
@[simp, grind =]
theorem clampedBasisFun_neg_one (k : ℕ) : clampedBasisFun k (-1) = 0 := by
  simp [clampedBasisFun_eq_mul_eval_T]

/-- Zero-deflection boundary condition $\phi^{\mathrm{CC}}_k(1) = 0$ at the right clamped end. -/
@[simp, grind =]
theorem clampedBasisFun_one (k : ℕ) : clampedBasisFun k 1 = 0 := by
  simp [clampedBasisFun_eq_mul_eval_T]

/-- Zero-slope boundary condition $(\phi^{\mathrm{CC}}_k)'(-1) = 0$ at the left clamped end. -/
@[simp, grind =]
theorem deriv_clampedBasisFun_neg_one (k : ℕ) : deriv (clampedBasisFun k) (-1) = 0 := by
  rw [deriv_clampedBasisFun, clampedBasisPoly_def]; simp [Polynomial.derivative_pow]

/-- Zero-slope boundary condition $(\phi^{\mathrm{CC}}_k)'(1) = 0$ at the right clamped end. -/
@[simp, grind =]
theorem deriv_clampedBasisFun_one (k : ℕ) : deriv (clampedBasisFun k) 1 = 0 := by
  rw [deriv_clampedBasisFun, clampedBasisPoly_def]; simp [Polynomial.derivative_pow]

/-- Linear independence of the full clamped--clamped polynomial sequence
$(\Phi_k^{\mathrm{CC}})_{k \in \mathbb{N}}$ over $\mathbb{R}$. -/
theorem linearIndependent_clampedBasisPoly : LinearIndependent ℝ clampedBasisPoly :=
  linearIndependent_mul_chebyshevT one_sub_X_sq_sq_ne_zero

/-- Zero-sum injectivity on $[-1, 1]$ for finite clamped--clamped expansions: if
$\sum_{j=0}^{N-1} c_j \phi_j^{\mathrm{CC}}(\xi) = 0$ for all $\xi \in [-1, 1]$, then $c = 0$. -/
theorem eq_zero_of_sum_clampedBasisFun_eq_zero_on_Icc {N : ℕ} {c : Fin N → ℝ}
    (h : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∑ j : Fin N, c j * clampedBasisFun j.1 ξ = 0) :
    c = 0 :=
  eq_zero_of_sum_mul_chebyshevT_eval_eq_zero_on_Icc one_sub_X_sq_sq_ne_zero h

/-- Linear independence of the $N$-term clamped--clamped function family on $\mathbb{R}$. -/
theorem linearIndependent_clampedBasisFun (N : ℕ) :
    LinearIndependent ℝ (fun j : Fin N ↦ clampedBasisFun j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := eq_zero_of_sum_clampedBasisFun_eq_zero_on_Icc (N := N) (c := c) fun ξ _ ↦ by
    simpa using congr_fun hc ξ
  exact fun j ↦ congr_fun h0 j

/-- Exact characterization of the $N$-term clamped--clamped polynomial trial space: it consists
precisely of all real polynomials $P$ of degree $< N + 4$ satisfying $P(\pm 1) = P'(\pm 1) = 0$. -/
theorem mem_span_clampedBasisPoly_iff (N : ℕ) (P : ℝ[X]) :
    P ∈ Submodule.span ℝ (Set.range (fun j : Fin N ↦ clampedBasisPoly j.1)) ↔
      P.degree < ((N + 4 : ℕ) : WithBot ℕ) ∧
        P.eval (-1) = 0 ∧ P.eval 1 = 0 ∧
        P.derivative.eval (-1) = 0 ∧ P.derivative.eval 1 = 0 := by
  rw [show (fun j : Fin N ↦ clampedBasisPoly j.1) =
      fun j : Fin N ↦ (1 - Polynomial.X ^ 2) ^ 2 * Polynomial.Chebyshev.T ℝ j.1 from rfl,
    mem_span_mul_chebyshevT_fin_iff degree_one_sub_X_sq_sq N P]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨by simp, by simp, ?_, ?_⟩ <;>
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  · rintro ⟨hm1, h1, hdm1, hd1⟩
    have hdvd_pos : (Polynomial.X - 1 : ℝ[X]) ^ 2 ∣ P := by
      simpa using sq_X_sub_C_dvd_of_eval_and_deriv_eq_zero h1 hd1
    have hdvd_neg : (Polynomial.X + 1 : ℝ[X]) ^ 2 ∣ P := by
      have h := sq_X_sub_C_dvd_of_eval_and_deriv_eq_zero hm1 hdm1
      rwa [map_neg, map_one, sub_neg_eq_add] at h
    obtain ⟨Q, rfl⟩ := isCoprime_X_sub_one_X_add_one.pow.mul_dvd hdvd_pos hdvd_neg
    exact ⟨Q, by ring⟩

/-! ### Simply supported (S--S) bases and fundamental mode counterexample -/

/-- Literal Section 3.3.2 polynomial family $\Phi_k^{\mathrm{SS,lit}}(X) = (1 - X^2)\,T_{k+1}(X)$
corresponding to $(1 - \xi^2)\,T_j(\xi)$ for $j = 1, \dots, N$ ($j = k + 1$). -/
noncomputable def literalSSBasisPoly (k : ℕ) : ℝ[X] :=
  (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)

theorem literalSSBasisPoly_def (k : ℕ) :
    literalSSBasisPoly k = (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.T ℝ (k + 1 : ℕ) := by
  rfl

/-- Real evaluation $\phi_{k+1}^{\mathrm{SS,lit}}(\xi) = (1 - \xi^2)\,T_{k+1}(\xi)$ of the literal
Section 3.3.2 simply supported trial polynomial. -/
noncomputable def literalSSBasisFun (k : ℕ) (ξ : ℝ) : ℝ :=
  (literalSSBasisPoly k).eval ξ

theorem literalSSBasisFun_def (k : ℕ) (ξ : ℝ) :
    literalSSBasisFun k ξ = (literalSSBasisPoly k).eval ξ := by rfl

theorem literalSSBasisFun_eq_mul_eval_T (k : ℕ) (ξ : ℝ) :
    literalSSBasisFun k ξ = (1 - ξ ^ 2) * (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval ξ := by
  simp [literalSSBasisFun_def, literalSSBasisPoly_def]

@[simp, grind =]
theorem literalSSBasisFun_neg_one (k : ℕ) : literalSSBasisFun k (-1) = 0 := by
  simp [literalSSBasisFun_eq_mul_eval_T]

@[simp, grind =]
theorem literalSSBasisFun_one (k : ℕ) : literalSSBasisFun k 1 = 0 := by
  simp [literalSSBasisFun_eq_mul_eval_T]

/-- Index-aligned simply supported Chebyshev trial polynomial
$\Phi_k^{\mathrm{SS}}(X) = (1 - X^2)\,T_k(X)$ ($k = j - 1$ for $j = 1, \dots, N$, matching the
zero-started indexing of Section 3.3.1). -/
noncomputable def simplySupportedBasisPoly (k : ℕ) : ℝ[X] :=
  (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.T ℝ k

theorem simplySupportedBasisPoly_def (k : ℕ) :
    simplySupportedBasisPoly k = (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.T ℝ k := by rfl

/-- Real evaluation $\phi_{k+1}^{\mathrm{SS}}(\xi) = (1 - \xi^2)\,T_k(\xi)$ of the index-aligned
simply supported Chebyshev trial polynomial. -/
noncomputable def simplySupportedBasisFun (k : ℕ) (ξ : ℝ) : ℝ :=
  (simplySupportedBasisPoly k).eval ξ

theorem simplySupportedBasisFun_def (k : ℕ) (ξ : ℝ) :
    simplySupportedBasisFun k ξ = (simplySupportedBasisPoly k).eval ξ := by rfl

theorem simplySupportedBasisFun_eq_mul_eval_T (k : ℕ) (ξ : ℝ) :
    simplySupportedBasisFun k ξ = (1 - ξ ^ 2) * (Polynomial.Chebyshev.T ℝ k).eval ξ := by
  simp [simplySupportedBasisFun_def, simplySupportedBasisPoly_def]

/-- Exact `WithBot ℕ` degree $(k + 2)$ of `simplySupportedBasisPoly k`. -/
theorem degree_simplySupportedBasisPoly (k : ℕ) :
    (simplySupportedBasisPoly k).degree = ((k + 2 : ℕ) : WithBot ℕ) :=
  degree_mul_chebyshevT degree_one_sub_X_sq k

/-- Every index-aligned simply supported Chebyshev trial polynomial is nonzero. -/
theorem simplySupportedBasisPoly_ne_zero (k : ℕ) : simplySupportedBasisPoly k ≠ 0 :=
  Polynomial.ne_zero_of_degree_gt
    (by rw [degree_simplySupportedBasisPoly]; exact WithBot.bot_lt_coe _)

/-- Exact natural degree $\deg(\Phi_k^{\mathrm{SS}}) = k + 2$. -/
theorem natDegree_simplySupportedBasisPoly (k : ℕ) :
    (simplySupportedBasisPoly k).natDegree = k + 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_simplySupportedBasisPoly k)

/-- Smoothness ($C^\infty$) of every index-aligned simply supported basis function on
$\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_simplySupportedBasisFun (k : ℕ) :
    ContDiff ℝ ⊤ (simplySupportedBasisFun k) :=
  Polynomial.contDiff_eval (simplySupportedBasisPoly k) ⊤

/-- First derivative of `simplySupportedBasisFun k` via formal polynomial
differentiation. -/
theorem deriv_simplySupportedBasisFun (k : ℕ) (ξ : ℝ) :
    deriv (simplySupportedBasisFun k) ξ = (simplySupportedBasisPoly k).derivative.eval ξ :=
  (simplySupportedBasisPoly k).deriv

/-- Second derivative of `simplySupportedBasisFun k` via formal polynomial
differentiation. -/
theorem iteratedDeriv_two_simplySupportedBasisFun (k : ℕ) (ξ : ℝ) :
    iteratedDeriv 2 (simplySupportedBasisFun k) ξ =
      (simplySupportedBasisPoly k).derivative.derivative.eval ξ := by
  rw [show simplySupportedBasisFun k = fun y ↦ (simplySupportedBasisPoly k).eval y from rfl]
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
    Polynomial.iteratedDeriv_eval (simplySupportedBasisPoly k) 2 ξ

/-- Essential zero-deflection boundary condition $\phi^{\mathrm{SS}}_k(-1) = 0$. -/
@[simp, grind =]
theorem simplySupportedBasisFun_neg_one (k : ℕ) : simplySupportedBasisFun k (-1) = 0 := by
  simp [simplySupportedBasisFun_eq_mul_eval_T]

/-- Essential zero-deflection boundary condition $\phi^{\mathrm{SS}}_k(1) = 0$. -/
@[simp, grind =]
theorem simplySupportedBasisFun_one (k : ℕ) : simplySupportedBasisFun k 1 = 0 := by
  simp [simplySupportedBasisFun_eq_mul_eval_T]

/-- Linear independence of the full index-aligned simply supported polynomial sequence
$(\Phi_k^{\mathrm{SS}})_{k \in \mathbb{N}}$ over $\mathbb{R}$. -/
theorem linearIndependent_simplySupportedBasisPoly :
    LinearIndependent ℝ simplySupportedBasisPoly :=
  linearIndependent_mul_chebyshevT one_sub_X_sq_ne_zero

/-- Zero-sum injectivity on $[-1, 1]$ for finite index-aligned simply supported expansions: if
$\sum_{j=0}^{N-1} c_j \phi_j^{\mathrm{SS}}(\xi) = 0$ for all $\xi \in [-1, 1]$, then $c = 0$. -/
theorem eq_zero_of_sum_simplySupportedBasisFun_eq_zero_on_Icc {N : ℕ} {c : Fin N → ℝ}
    (h : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∑ j : Fin N, c j * simplySupportedBasisFun j.1 ξ = 0) :
    c = 0 :=
  eq_zero_of_sum_mul_chebyshevT_eval_eq_zero_on_Icc one_sub_X_sq_ne_zero h

/-- Linear independence of the $N$-term index-aligned simply supported function family on
$\mathbb{R}$. -/
theorem linearIndependent_simplySupportedBasisFun (N : ℕ) :
    LinearIndependent ℝ (fun j : Fin N ↦ simplySupportedBasisFun j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := eq_zero_of_sum_simplySupportedBasisFun_eq_zero_on_Icc (N := N) (c := c) fun ξ _ ↦ by
    simpa using congr_fun hc ξ
  exact fun j ↦ congr_fun h0 j

/-- Exact characterization of the $N$-term index-aligned simply supported polynomial trial space:
it consists precisely of all real polynomials $P$ of degree $< N + 2$ satisfying $P(\pm 1) = 0$. -/
theorem mem_span_simplySupportedBasisPoly_iff (N : ℕ) (P : ℝ[X]) :
    P ∈ Submodule.span ℝ (Set.range (fun j : Fin N ↦ simplySupportedBasisPoly j.1)) ↔
      P.degree < ((N + 2 : ℕ) : WithBot ℕ) ∧ P.eval (-1) = 0 ∧ P.eval 1 = 0 := by
  rw [show (fun j : Fin N ↦ simplySupportedBasisPoly j.1) =
      fun j : Fin N ↦ (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.T ℝ j.1 from rfl,
    mem_span_mul_chebyshevT_fin_iff degree_one_sub_X_sq N P]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨by simp, by simp⟩
  · rintro ⟨hm1, h1⟩
    have hdvd_pos : (Polynomial.X - 1 : ℝ[X]) ∣ P := by
      simpa using Polynomial.dvd_iff_isRoot.mpr h1
    have hdvd_neg : (Polynomial.X + 1 : ℝ[X]) ∣ P := by
      have h := Polynomial.dvd_iff_isRoot.mpr hm1
      rwa [map_neg, map_one, sub_neg_eq_add] at h
    obtain ⟨Q, rfl⟩ := isCoprime_X_sub_one_X_add_one.mul_dvd hdvd_pos hdvd_neg
    exact ⟨-Q, by ring⟩

/-- Exact analytical fundamental eigenmode $w_1^{\mathrm{SS}}(\xi) = \cos(\pi\xi / 2)$ of a
homogeneous simply supported Euler--Bernoulli beam in the reference coordinate $\xi \in [-1, 1]$
(equal to $\sin(\pi x / L)$ under $\xi = 2x / L - 1$). -/
noncomputable def ssFundamentalMode (ξ : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) * ξ)

theorem ssFundamentalMode_def (ξ : ℝ) :
    ssFundamentalMode ξ = Real.cos ((Real.pi / 2) * ξ) := by rfl

/-- Smoothness ($C^\infty$) of `ssFundamentalMode` on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_ssFundamentalMode : ContDiff ℝ ⊤ ssFundamentalMode := by
  unfold ssFundamentalMode
  fun_prop

private lemma deriv_ssFundamentalMode (ξ : ℝ) :
    deriv ssFundamentalMode ξ = -(Real.pi / 2) * Real.sin ((Real.pi / 2) * ξ) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (Real.pi / 2) * s) (Real.pi / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.pi / 2)
  have hcos : HasDerivAt ssFundamentalMode
      (-Real.sin ((Real.pi / 2) * ξ) * (Real.pi / 2)) ξ :=
    (Real.hasDerivAt_cos ((Real.pi / 2) * ξ)).comp ξ hlin
  rw [hcos.deriv]
  ring

/-- Essential boundary condition $w_1^{\mathrm{SS}}(-1) = 0$. -/
@[simp, grind =]
theorem ssFundamentalMode_neg_one : ssFundamentalMode (-1) = 0 := by
  rw [ssFundamentalMode_def, mul_neg_one, Real.cos_neg, Real.cos_pi_div_two]

/-- Essential boundary condition $w_1^{\mathrm{SS}}(1) = 0$. -/
@[simp, grind =]
theorem ssFundamentalMode_one : ssFundamentalMode 1 = 0 := by
  rw [ssFundamentalMode_def, mul_one, Real.cos_pi_div_two]

/-- Second derivative $(w_1^{\mathrm{SS}})''(\xi) = -(\pi / 2)^2 w_1^{\mathrm{SS}}(\xi)$. -/
theorem iteratedDeriv_two_ssFundamentalMode (ξ : ℝ) :
    iteratedDeriv 2 ssFundamentalMode ξ = -(Real.pi / 2) ^ 2 * ssFundamentalMode ξ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_ssFundamentalMode]
  have hlin : HasDerivAt (fun s : ℝ ↦ (Real.pi / 2) * s) (Real.pi / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.pi / 2)
  have hsin : HasDerivAt (fun s : ℝ ↦ -(Real.pi / 2) * Real.sin ((Real.pi / 2) * s))
      (-(Real.pi / 2) * (Real.cos ((Real.pi / 2) * ξ) * (Real.pi / 2))) ξ :=
    ((Real.hasDerivAt_sin ((Real.pi / 2) * ξ)).comp ξ hlin).const_mul (-(Real.pi / 2))
  rw [hsin.deriv, ssFundamentalMode_def]
  ring

/-- Moment-free natural boundary condition $(w_1^{\mathrm{SS}})''(-1) = 0$. -/
@[simp, grind =]
theorem iteratedDeriv_two_ssFundamentalMode_neg_one :
    iteratedDeriv 2 ssFundamentalMode (-1) = 0 := by
  rw [iteratedDeriv_two_ssFundamentalMode, ssFundamentalMode_neg_one, mul_zero]

/-- Moment-free natural boundary condition $(w_1^{\mathrm{SS}})''(1) = 0$. -/
@[simp, grind =]
theorem iteratedDeriv_two_ssFundamentalMode_one :
    iteratedDeriv 2 ssFundamentalMode 1 = 0 := by
  rw [iteratedDeriv_two_ssFundamentalMode, ssFundamentalMode_one, mul_zero]

/-- Fourth-order Euler--Bernoulli eigenmode equation
$(w_1^{\mathrm{SS}})''''(\xi) = (\pi / 2)^4 w_1^{\mathrm{SS}}(\xi)$. -/
theorem iteratedDeriv_four_ssFundamentalMode (ξ : ℝ) :
    iteratedDeriv 4 ssFundamentalMode ξ = (Real.pi / 2) ^ 4 * ssFundamentalMode ξ := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, funext iteratedDeriv_two_ssFundamentalMode]
  have h1 : deriv (fun s ↦ -(Real.pi / 2) ^ 2 * ssFundamentalMode s) =
      fun s ↦ -(Real.pi / 2) ^ 2 * deriv ssFundamentalMode s :=
    funext fun _ ↦ deriv_const_mul_field _
  rw [h1, deriv_const_mul_field, ← iteratedDeriv_one, ← iteratedDeriv_succ',
    iteratedDeriv_two_ssFundamentalMode]
  ring

private lemma sq_intervalIntegral_le_two_mul_integral_sq {h : ℝ → ℝ} (hh : Continuous h)
    {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    (∫ s in a..b, h s) ^ 2 ≤ 2 * ∫ s in (-1 : ℝ)..1, (h s) ^ 2 := by
  have aux : ∀ {p q : ℝ}, -1 ≤ p → p ≤ q → q ≤ 1 →
      (∫ s in p..q, h s) ^ 2 ≤ 2 * ∫ s in (-1 : ℝ)..1, (h s) ^ 2 := by
    intro p q hp hpq hq
    let L : ℝ := ∫ s in p..q, h s
    let I : ℝ := ∫ s in p..q, (h s) ^ 2
    let J : ℝ := ∫ s in (-1 : ℝ)..1, (h s) ^ 2
    have hIJ : I ≤ J := by
      have h1 : IntervalIntegrable (fun s ↦ (h s) ^ 2) MeasureTheory.volume (-1) p :=
        (hh.pow 2).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun s ↦ (h s) ^ 2) MeasureTheory.volume p q :=
        (hh.pow 2).intervalIntegrable _ _
      have h3 : IntervalIntegrable (fun s ↦ (h s) ^ 2) MeasureTheory.volume q 1 :=
        (hh.pow 2).intervalIntegrable _ _
      have hsplit : J = (∫ s in (-1 : ℝ)..p, (h s) ^ 2) + I + (∫ s in q..1, (h s) ^ 2) := by
        dsimp [I, J]
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 (h2.trans h3),
          ← intervalIntegral.integral_add_adjacent_intervals h2 h3, add_assoc]
      have hleft : 0 ≤ ∫ s in (-1 : ℝ)..p, (h s) ^ 2 :=
        intervalIntegral.integral_nonneg hp fun _ _ ↦ sq_nonneg _
      have hright : 0 ≤ ∫ s in q..1, (h s) ^ 2 :=
        intervalIntegral.integral_nonneg hq fun _ _ ↦ sq_nonneg _
      linarith
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hpq fun _ _ ↦ sq_nonneg _
    have hJ_nn : 0 ≤ J :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hpq with rfl | hpq_lt
    · rw [intervalIntegral.integral_same]
      linarith
    · have hquad_nn : 0 ≤ ∫ s in p..q, ((q - p) * h s - L) ^ 2 :=
        intervalIntegral.integral_nonneg hpq fun _ _ ↦ sq_nonneg _
      have hquad_eq : ∫ s in p..q, ((q - p) * h s - L) ^ 2 =
          (q - p) * ((q - p) * I - L ^ 2) := by
        have hi_sq : IntervalIntegrable (fun s ↦ (q - p) ^ 2 * (h s) ^ 2)
            MeasureTheory.volume p q := ((hh.pow 2).const_mul _).intervalIntegrable p q
        have hi_lin : IntervalIntegrable (fun s ↦ 2 * (q - p) * L * h s)
            MeasureTheory.volume p q := (hh.const_mul _).intervalIntegrable p q
        have hexp : (fun s ↦ ((q - p) * h s - L) ^ 2) =
            fun s ↦ ((q - p) ^ 2 * (h s) ^ 2 - 2 * (q - p) * L * h s) + L ^ 2 :=
          funext fun _ ↦ by ring
        rw [hexp, intervalIntegral.integral_add (hi_sq.sub hi_lin) intervalIntegrable_const,
          intervalIntegral.integral_sub hi_sq hi_lin,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        change (q - p) ^ 2 * I - 2 * (q - p) * L * L + (q - p) * L ^ 2 =
          (q - p) * ((q - p) * I - L ^ 2)
        ring
      rw [hquad_eq] at hquad_nn
      have hqp_pos : 0 < q - p := sub_pos.mpr hpq_lt
      have hL_le : L ^ 2 ≤ (q - p) * I := by nlinarith
      have hqp_le : q - p ≤ 2 := by linarith
      nlinarith
  rcases le_total a b with hab | hba
  · exact aux ha.1 hab hb.2
  · rw [intervalIntegral.integral_symm b a, neg_sq]; exact aux hb.1 hba ha.2

private lemma abs_inv_one_sub_sq_mul_le_of_vanish_endpoints {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hm1 : u (-1) = 0) (h1 : u 1 = 0) :
    let B := Real.sqrt (2 * ∫ s in (-1 : ℝ)..1, (iteratedDeriv 2 u s) ^ 2)
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |(1 - ξ ^ 2)⁻¹ * u ξ| ≤ B := by
  intro B
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hu_diff : Differentiable ℝ u := hu.differentiable (by decide)
  have hdu_diff : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hd2u_cont : Continuous (iteratedDeriv 2 u) := hu.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_zero⟩ := exists_deriv_eq_zero (by norm_num : (-1 : ℝ) < 1)
    hu.continuous.continuousOn (hm1.trans h1.symm)
  have hξ₀_Icc : ξ₀ ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hξ₀_mem
  have hdu_le : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |deriv u s| ≤ B := by
    intro s hs
    have hftc : ∫ t in ξ₀..s, iteratedDeriv 2 u t = deriv u s - deriv u ξ₀ := by
      have hd : ∀ t ∈ Set.uIcc ξ₀ s, HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
        intro t _
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdu_diff t).hasDerivAt
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hd2u_cont.intervalIntegrable ξ₀ s)
    rw [hξ₀_zero, sub_zero] at hftc
    have hsq : (deriv u s) ^ 2 ≤ 2 * ∫ t in (-1 : ℝ)..1, (iteratedDeriv 2 u t) ^ 2 := by
      rw [← hftc]
      exact sq_intervalIntegral_le_two_mul_integral_sq hd2u_cont hξ₀_Icc hs
    calc |deriv u s| = Real.sqrt ((deriv u s) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ B := Real.sqrt_le_sqrt hsq
  have hu_le : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |u ξ| ≤ B * (1 - |ξ|) := fun ξ hξ ↦ by
    rcases le_or_gt 0 ξ with hξ0 | hξ0
    · have hftc : ∫ s in ξ..1, deriv u s = u 1 - u ξ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hu_diff s).hasDerivAt)
          (hdu_diff.continuous.intervalIntegrable ξ 1)
      rw [h1, zero_sub] at hftc
      have habs : |u ξ| = |∫ s in ξ..1, deriv u s| := by rw [hftc, abs_neg]
      rw [habs, abs_of_nonneg hξ0]
      refine (intervalIntegral.abs_integral_le_integral_abs hξ.2).trans
        ((intervalIntegral.integral_mono_on hξ.2
          (hdu_diff.continuous.abs.intervalIntegrable ξ 1) intervalIntegrable_const
          fun s hs ↦ hdu_le s ⟨hξ.1.trans hs.1, hs.2⟩).trans_eq ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    · have hftc : ∫ s in (-1 : ℝ)..ξ, deriv u s = u ξ - u (-1) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hu_diff s).hasDerivAt)
          (hdu_diff.continuous.intervalIntegrable (-1) ξ)
      rw [hm1, sub_zero] at hftc
      rw [← hftc, abs_of_neg hξ0]
      refine (intervalIntegral.abs_integral_le_integral_abs hξ.1).trans
        ((intervalIntegral.integral_mono_on hξ.1
          (hdu_diff.continuous.abs.intervalIntegrable (-1) ξ) intervalIntegrable_const
          fun s hs ↦ hdu_le s ⟨hs.1, hs.2.trans hξ.2⟩).trans_eq ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  intro ξ hξ
  rcases eq_or_lt_of_le (abs_le.mpr hξ) with h_end | h_int
  · have hsq1 : ξ ^ 2 = 1 := by rw [← sq_abs, h_end, one_pow]
    simp [hsq1, hB_nn]
  · have h1m_pos : 0 < 1 - |ξ| := sub_pos.mpr h_int
    have h1p_ge : 1 ≤ 1 + |ξ| := le_add_of_nonneg_right (abs_nonneg ξ)
    have h1p_pos : 0 < 1 + |ξ| := zero_lt_one.trans_le h1p_ge
    have h1sq : 1 - ξ ^ 2 = (1 - |ξ|) * (1 + |ξ|) := by rw [← sq_abs]; ring
    rw [abs_mul, h1sq, abs_of_pos (inv_pos.mpr (mul_pos h1m_pos h1p_pos))]
    calc ((1 - |ξ|) * (1 + |ξ|))⁻¹ * |u ξ|
        ≤ ((1 - |ξ|) * (1 + |ξ|))⁻¹ * (B * (1 - |ξ|)) :=
          mul_le_mul_of_nonneg_left (hu_le ξ hξ) (inv_nonneg.mpr (mul_pos h1m_pos h1p_pos).le)
      _ = B / (1 + |ξ|) := by field_simp [h1m_pos.ne', h1p_pos.ne']
      _ ≤ B / 1 := div_le_div_of_nonneg_left hB_nn zero_lt_one h1p_ge
      _ = B := div_one B

private lemma integral_cos_succ_mul_zero_to_pi (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((k + 1 : ℕ) : ℝ) * θ) = 0 := by
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Real.sin (((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ))
        (Real.cos (((k + 1 : ℕ) : ℝ) * θ)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t) ((k + 1 : ℕ) : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (((k + 1 : ℕ) : ℝ))
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (((k + 1 : ℕ) : ℝ) * t))
        (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * ((k + 1 : ℕ) : ℝ)) θ :=
      (Real.hasDerivAt_sin (((k + 1 : ℕ) : ℝ) * θ)).comp θ hlin
    have h2 := h1.div_const (((k + 1 : ℕ) : ℝ))
    rwa [mul_div_cancel_right₀ _ hk0] at h2
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (((k + 1 : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hpi : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi) = 0 := by
    exact_mod_cast Real.sin_int_mul_pi (k + 1 : ℤ)
  rw [hpi, mul_zero, Real.sin_zero, zero_div, sub_zero]

private lemma integral_inv_one_sub_cos_sq_ssFundamentalMode_ge :
    (Real.pi / 3) * (Real.sqrt 2 / 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (1 - (Real.cos θ) ^ 2)⁻¹ * ssFundamentalMode (Real.cos θ) := by
  let g₁ : ℝ → ℝ := fun θ ↦ (1 - (Real.cos θ) ^ 2)⁻¹ * ssFundamentalMode (Real.cos θ)
  let B₁ : ℝ := Real.sqrt (2 * ∫ s in (-1 : ℝ)..1, (iteratedDeriv 2 ssFundamentalMode s) ^ 2)
  have hB₁_bound : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |(1 - ξ ^ 2)⁻¹ * ssFundamentalMode ξ| ≤ B₁ :=
    abs_inv_one_sub_sq_mul_le_of_vanish_endpoints
      (contDiff_ssFundamentalMode.of_le le_top) ssFundamentalMode_neg_one ssFundamentalMode_one
  have hg₁_int : ∀ a b : ℝ, IntervalIntegrable g₁ MeasureTheory.volume a b := fun a b ↦
    (intervalIntegrable_const (c := B₁)).mono_fun' (by fun_prop)
      (Filter.Eventually.of_forall fun θ ↦ by
        dsimp only
        rw [Real.norm_eq_abs]
        exact hB₁_bound (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  have hg₁_nn : ∀ θ : ℝ, 0 ≤ g₁ θ := fun θ ↦ by
    refine mul_nonneg (inv_nonneg.mpr ?_) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · nlinarith [Real.cos_sq_le_one θ]
    · nlinarith [Real.neg_one_le_cos θ, Real.pi_pos]
    · nlinarith [Real.cos_le_one θ, Real.pi_pos]
  have hmid : (Real.pi / 3) * (Real.sqrt 2 / 2) ≤
      ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), g₁ θ := by
    have hab : Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
    calc (Real.pi / 3) * (Real.sqrt 2 / 2)
        = ∫ _ in (Real.pi / 3)..(2 * Real.pi / 3), (Real.sqrt 2 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), g₁ θ := by
          refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hg₁_int _ _) fun θ hθ ↦ ?_
          have hcos_upper : Real.cos θ ≤ 1 / 2 := by
            rw [← Real.cos_pi_div_three]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by positivity, by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩ hθ.1
          have hcos_lower : -(1 / 2 : ℝ) ≤ Real.cos θ := by
            have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
              rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
                Real.cos_pi_sub, Real.cos_pi_div_three]
            rw [← h2pi3]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
          have harg_abs : |(Real.pi / 2) * Real.cos θ| ≤ Real.pi / 4 :=
            abs_le.mpr ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          have hcos_mode : Real.sqrt 2 / 2 ≤ ssFundamentalMode (Real.cos θ) := by
            rw [ssFundamentalMode_def, ← Real.cos_abs, ← Real.cos_pi_div_four]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, harg_abs.trans (by linarith [Real.pi_pos])⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_abs
          have h1cos_pos : 0 < 1 - (Real.cos θ) ^ 2 := by nlinarith
          have hinv_ge : 1 ≤ (1 - (Real.cos θ) ^ 2)⁻¹ :=
            (one_le_inv₀ h1cos_pos).mpr (by nlinarith [sq_nonneg (Real.cos θ)])
          calc Real.sqrt 2 / 2 = 1 * (Real.sqrt 2 / 2) := (one_mul _).symm
            _ ≤ (1 - (Real.cos θ) ^ 2)⁻¹ * ssFundamentalMode (Real.cos θ) :=
                mul_le_mul hinv_ge hcos_mode (by positivity) (inv_nonneg.mpr h1cos_pos.le)
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, g₁ θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 3), g₁ θ) +
        (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), g₁ θ) +
        (∫ θ in (2 * Real.pi / 3)..Real.pi, g₁ θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg₁_int 0 (Real.pi / 3))
        ((hg₁_int (Real.pi / 3) (2 * Real.pi / 3)).trans (hg₁_int (2 * Real.pi / 3) Real.pi)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg₁_int (Real.pi / 3) (2 * Real.pi / 3)) (hg₁_int (2 * Real.pi / 3) Real.pi),
      add_assoc]
  have h1_nn : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 3), g₁ θ :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ hg₁_nn θ
  have h3_nn : 0 ≤ ∫ θ in (2 * Real.pi / 3)..Real.pi, g₁ θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ hg₁_nn θ
  linarith

/-- Uniform curvature non-approximability of `ssFundamentalMode` by the literal
Section 3.3.2 basis `literalSSBasisFun`: for every expansion order $N \in \mathbb{N}$
and coefficient vector $c : \mathrm{Fin}\,N \to \mathbb{R}$, the squared $L^2([-1, 1])$ error of the
second derivative is bounded below by $1 / 64$. -/
theorem literalSSBasisFun_iteratedDeriv_two_l2_error_ge (N : ℕ) (c : Fin N → ℝ) :
    (1 / 64 : ℝ) ≤
      ∫ ξ in (-1 : ℝ)..1,
        (iteratedDeriv 2 ssFundamentalMode ξ -
          iteratedDeriv 2 (fun s ↦ ∑ j : Fin N, c j * literalSSBasisFun j.1 s) ξ) ^ 2 := by
  let P_v : ℝ[X] := ∑ j : Fin N, c j • literalSSBasisPoly j.1
  let v : ℝ → ℝ := fun s ↦ ∑ j : Fin N, c j * literalSSBasisFun j.1 s
  have hv_eq : v = fun s ↦ P_v.eval s :=
    funext fun s ↦ by simp [v, P_v, literalSSBasisFun_def, Polynomial.eval_finsetSum]
  have hv_cd : ContDiff ℝ 2 v := hv_eq ▸ Polynomial.contDiff_eval P_v 2
  let u : ℝ → ℝ := fun ξ ↦ ssFundamentalMode ξ - v ξ
  have hu_cd : ContDiff ℝ 2 u := (contDiff_ssFundamentalMode.of_le le_top).sub hv_cd
  have hd2u : ∀ ξ : ℝ,
      iteratedDeriv 2 u ξ = iteratedDeriv 2 ssFundamentalMode ξ - iteratedDeriv 2 v ξ :=
    fun ξ ↦ iteratedDeriv_sub (contDiff_ssFundamentalMode.of_le le_top).contDiffAt hv_cd.contDiffAt
  let J : ℝ := ∫ ξ in (-1 : ℝ)..1, (iteratedDeriv 2 u ξ) ^ 2
  have hJ_eq : J = ∫ ξ in (-1 : ℝ)..1,
      (iteratedDeriv 2 ssFundamentalMode ξ - iteratedDeriv 2 v ξ) ^ 2 := by
    dsimp [J]; simp_rw [hd2u]
  rw [← hJ_eq]
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  let B : ℝ := Real.sqrt (2 * J)
  have hB_bound : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |(1 - ξ ^ 2)⁻¹ * u ξ| ≤ B :=
    abs_inv_one_sub_sq_mul_le_of_vanish_endpoints hu_cd (by simp [u, v]) (by simp [u, v])
  let B₁ : ℝ := Real.sqrt (2 * ∫ s in (-1 : ℝ)..1, (iteratedDeriv 2 ssFundamentalMode s) ^ 2)
  have hB₁_bound : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |(1 - ξ ^ 2)⁻¹ * ssFundamentalMode ξ| ≤ B₁ :=
    abs_inv_one_sub_sq_mul_le_of_vanish_endpoints
      (contDiff_ssFundamentalMode.of_le le_top) ssFundamentalMode_neg_one ssFundamentalMode_one
  let g : ℝ → ℝ := fun θ ↦ (1 - (Real.cos θ) ^ 2)⁻¹ * u (Real.cos θ)
  let g₁ : ℝ → ℝ := fun θ ↦ (1 - (Real.cos θ) ^ 2)⁻¹ * ssFundamentalMode (Real.cos θ)
  let q_v : ℝ → ℝ := fun θ ↦ ∑ j : Fin N,
      c j * (Polynomial.Chebyshev.T ℝ (j.1 + 1 : ℕ)).eval (Real.cos θ)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 Real.pi :=
    (intervalIntegrable_const (c := B)).mono_fun' (by fun_prop)
      (Filter.Eventually.of_forall fun θ ↦ by
        dsimp only; rw [Real.norm_eq_abs]
        exact hB_bound (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  have hg₁_int : IntervalIntegrable g₁ MeasureTheory.volume 0 Real.pi :=
    (intervalIntegrable_const (c := B₁)).mono_fun' (by fun_prop)
      (Filter.Eventually.of_forall fun θ ↦ by
        dsimp only; rw [Real.norm_eq_abs]
        exact hB₁_bound (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  have hqv_int : IntervalIntegrable q_v MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous q_v).intervalIntegrable 0 Real.pi
  have hae_eq : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.uIoc 0 Real.pi)),
      g θ = g₁ θ - q_v θ := by
    rw [Set.uIoc_of_le Real.pi_pos.le,
      ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with θ hθ
    have h1cos : 1 - (Real.cos θ) ^ 2 ≠ 0 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      nlinarith
    have hv_cos : v (Real.cos θ) = (1 - (Real.cos θ) ^ 2) * q_v θ := by
      simp only [v, q_v, literalSSBasisFun_eq_mul_eval_T, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [g, g₁, u]
    rw [hv_cos, mul_sub, inv_mul_cancel_left₀ h1cos]
  have hqv_zero : ∫ θ in (0 : ℝ)..Real.pi, q_v θ = 0 := by
    dsimp [q_v]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_finsetSum _ fun j _ ↦
        ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi).1]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul]
    have hTcos : (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ ((j.1 : ℤ) + 1)).eval (Real.cos x)) =
        fun x : ℝ ↦ Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) :=
      funext fun x ↦ by rw [Polynomial.Chebyshev.T_real_cos]; push_cast; rfl
    rw [hTcos, integral_cos_succ_mul_zero_to_pi j.1, mul_zero]
  have hint_eq : ∫ θ in (0 : ℝ)..Real.pi, g θ = ∫ θ in (0 : ℝ)..Real.pi, g₁ θ := by
    rw [intervalIntegral.integral_congr_ae_restrict hae_eq,
      intervalIntegral.integral_sub hg₁_int hqv_int, hqv_zero, sub_zero]
  have hupper : ∫ θ in (0 : ℝ)..Real.pi, g θ ≤ Real.pi * B := by
    calc ∫ θ in (0 : ℝ)..Real.pi, g θ
        ≤ ∫ _ in (0 : ℝ)..Real.pi, B :=
          intervalIntegral.integral_mono_on Real.pi_pos.le hg_int intervalIntegrable_const
            fun θ _ ↦ (le_abs_self _).trans
              (hB_bound (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
      _ = Real.pi * B := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hlower := integral_inv_one_sub_cos_sq_ssFundamentalMode_ge
  have hpi_B : Real.sqrt 2 / 6 ≤ B := by
    have hmul : Real.pi * (Real.sqrt 2 / 6) ≤ Real.pi * B := by
      dsimp [g₁] at hint_eq
      linarith
    exact le_of_mul_le_mul_left hmul Real.pi_pos
  have hsq_B : (Real.sqrt 2 / 6) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hpi_B 2
  have hB_sq : B ^ 2 = 2 * J := Real.sq_sqrt (by positivity)
  have h2_sq : (Real.sqrt 2 / 6) ^ 2 = (1 / 18 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

/-! ### Exponential spectral convergence in $C^2([-1, 1])$ on Bernstein ellipses -/

private noncomputable def polyAntiderivAtZero (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k / ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ (k + 1)

private lemma eval_zero_polyAntiderivAtZero (p : ℝ[X]) :
    (polyAntiderivAtZero p).eval 0 = 0 := by
  simp [polyAntiderivAtZero, Polynomial.eval_finsetSum]

private lemma derivative_polyAntiderivAtZero (p : ℝ[X]) :
    (polyAntiderivAtZero p).derivative = p := by
  rw [polyAntiderivAtZero, map_sum]
  calc ∑ k ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C (p.coeff k / ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ (k + 1)).derivative
      = ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.derivative_C_mul_X_pow]
        simp only [add_tsub_cancel_right]
        rw [div_mul_cancel₀ _ (by positivity)]
    _ = p := p.as_sum_range_C_mul_X_pow.symm

private lemma polyAntiderivAtZero_mem_degreeLE {p : ℝ[X]} {d : ℕ}
    (hp : p ∈ Polynomial.degreeLE ℝ d) :
    polyAntiderivAtZero p ∈ Polynomial.degreeLE ℝ ((d + 1 : ℕ) : WithBot ℕ) := by
  rw [polyAntiderivAtZero]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hck : p.coeff k = 0
  · simp [hck]
  · have hk_le : k ≤ d :=
      (Polynomial.le_natDegree_of_ne_zero hck).trans
        (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))
    rw [Polynomial.mem_degreeLE]
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
      (WithBot.coe_le_coe.mpr (Nat.succ_le_succ hk_le))

private lemma abs_sub_midpoint_integral_le {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hdh : Continuous (deriv h)) (h0 : h 0 = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |deriv h s| ≤ ε)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    |h ξ| ≤ ε := by
  have hftc : ∫ s in (0 : ℝ)..ξ, deriv h s = h ξ - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hh s).hasDerivAt)
      (hdh.intervalIntegrable 0 ξ)
  rw [h0, sub_zero] at hftc
  rw [← hftc]
  have huIoc : ∀ s ∈ Set.uIoc (0 : ℝ) ξ, ‖deriv h s‖ ≤ ε := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact hbound s (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hξ (Set.uIoc_subset_uIcc hs))
  calc |∫ s in (0 : ℝ)..ξ, deriv h s|
      ≤ ε * |ξ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const huIoc
    _ = ε * |ξ| := by rw [sub_zero]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hξ) hε
    _ = ε := mul_one ε

private lemma exists_boundary_c2_approx_of_bernsteinEllipse
    (B : ℝ[X]) {C₀ C₁ C₂ : ℝ}
    (hB₀ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.eval s| ≤ C₀)
    (hB₁ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.derivative.eval s| ≤ C₁)
    (hB₂ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.derivative.derivative.eval s| ≤ C₂)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {ρ M : ℝ} (hρ : 1 < ρ)
    {G : ℂ → ℂ} (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖G z‖ ≤ M)
    (hG_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, G x = iteratedDeriv 2 g x)
    {N : ℕ} (hN : 3 ≤ N) :
    let w := fun ξ : ℝ ↦ B.eval ξ * g ξ
    let ε := 2 * M / (ρ - 1) * ρ ^ (-((N - 3 : ℕ) : ℤ))
    ∃ c : Fin N → ℝ,
      let v := fun ξ : ℝ ↦ ∑ j : Fin N, c j * (B * Polynomial.Chebyshev.T ℝ j.1).eval ξ
      ∀ ξ ∈ Set.Icc (-1 : ℝ) 1,
        |w ξ - v ξ| ≤ C₀ * ε ∧
          |deriv w ξ - deriv v ξ| ≤ (C₁ + C₀) * ε ∧
          |iteratedDeriv 2 w ξ - iteratedDeriv 2 v ξ| ≤ (C₂ + 2 * C₁ + C₀) * ε := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  intro w ε
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (hG_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  have hd2g_cont : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 le_rfl
  let f₂ : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ iteratedDeriv 2 g x.1, by fun_prop⟩
  have hf₂_ext : ∀ x : Set.Icc (-1 : ℝ) 1, G (x.1 : ℂ) = (f₂ x : ℂ) :=
    fun x ↦ hG_ext x.1 x.2
  let R₂ : ℝ[X] := Polynomial.Chebyshev.bernsteinChebyshevPartialSum G m
  have hR₂_deg : R₂ ∈ Polynomial.degreeLE ℝ m :=
    Polynomial.Chebyshev.bernsteinChebyshevPartialSum_mem_degreeLE G m
  have hR₂_norm := Polynomial.Chebyshev.norm_sub_bernsteinChebyshevPartialSum_le hρ f₂
    hG_diff hf₂_ext hG_bound m
  have hR₂_err : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 g s - R₂.eval s| ≤ ε := by
    intro s hs
    have hpt := ContinuousMap.norm_coe_le_norm
      (f₂ - R₂.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨s, hs⟩
    rw [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs] at hpt
    refine (hpt.trans hR₂_norm).trans_eq ?_
    dsimp [ε]; rw [Nat.add_sub_cancel]; ring
  let Q₁ : ℝ[X] := Polynomial.C (deriv g 0) + polyAntiderivAtZero R₂
  let Q : ℝ[X] := Polynomial.C (g 0) + polyAntiderivAtZero Q₁
  have hQ₁_deg : Q₁ ∈ Polynomial.degreeLE ℝ ((m + 1 : ℕ) : WithBot ℕ) :=
    Submodule.add_mem _ (Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))))
      (polyAntiderivAtZero_mem_degreeLE hR₂_deg)
  have hQ_deg : Q ∈ Polynomial.degreeLE ℝ ((m + 2 : ℕ) : WithBot ℕ) :=
    Submodule.add_mem _ (Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))))
      (polyAntiderivAtZero_mem_degreeLE hQ₁_deg)
  have hQ_d1 : Q.derivative = Q₁ := by simp [Q, derivative_polyAntiderivAtZero]
  have hQ_d2 : Q.derivative.derivative = R₂ := by simp [hQ_d1, Q₁, derivative_polyAntiderivAtZero]
  let e : ℝ → ℝ := fun s ↦ g s - Q.eval s
  have he_cd : ContDiff ℝ 2 e := hg.sub (Polynomial.contDiff_eval Q 2)
  have he_diff : Differentiable ℝ e := he_cd.differentiable (by decide)
  have hde_diff : Differentiable ℝ (deriv e) := he_cd.differentiable_deriv_two
  have hde_eq : ∀ s : ℝ, deriv e s = deriv g s - Q₁.eval s := fun s ↦ by
    have hd : HasDerivAt e (deriv g s - Q.derivative.eval s) s :=
      ((hg.differentiable (by decide) s).hasDerivAt).sub (Q.hasDerivAt s)
    rw [hd.deriv, hQ_d1]
  have hd2e_eq : ∀ s : ℝ, deriv (deriv e) s = iteratedDeriv 2 g s - R₂.eval s := fun s ↦ by
    rw [funext hde_eq]
    have hd : HasDerivAt (fun t ↦ deriv g t - Q₁.eval t)
        (deriv (deriv g) s - Q₁.derivative.eval s) s :=
      ((hg.differentiable_deriv_two s).hasDerivAt).sub (Q₁.hasDerivAt s)
    rw [hd.deriv, ← iteratedDeriv_one, ← iteratedDeriv_succ', ← hQ_d1, hQ_d2]
  have hde_err : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |deriv e s| ≤ ε := fun s hs ↦ by
    refine abs_sub_midpoint_integral_le hde_diff
      (by rw [funext hd2e_eq]; exact hd2g_cont.sub R₂.continuous) ?_ hε_nn ?_ hs
    · simp [hde_eq 0, Q₁, eval_zero_polyAntiderivAtZero]
    · intro t ht; rw [hd2e_eq t]; exact hR₂_err t ht
  have he_err : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |e s| ≤ ε := fun s hs ↦
    abs_sub_midpoint_integral_le he_diff hde_diff.continuous
      (by simp [e, Q, eval_zero_polyAntiderivAtZero]) hε_nn hde_err hs
  let c : Fin (m + 3) → ℝ := Polynomial.Chebyshev.chebyshevReprCoeff (m + 2) Q hQ_deg
  refine ⟨c, fun ξ hξ ↦ ?_⟩
  let v : ℝ → ℝ := fun s ↦ ∑ j : Fin (m + 3), c j * (B * Polynomial.Chebyshev.T ℝ j.1).eval s
  have hv_eq : ∀ s : ℝ, v s = B.eval s * Q.eval s := fun s ↦ by
    have hQ_eval := Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hQ_deg s
    simp only [v, c, Polynomial.eval_mul]
    rw [hQ_eval, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_cd : ContDiff ℝ 2 w := (Polynomial.contDiff_eval B 2).mul hg
  have hv_cd : ContDiff ℝ 2 v := by
    rw [funext hv_eq]; exact (Polynomial.contDiff_eval B 2).mul (Polynomial.contDiff_eval Q 2)
  have hwv_eq : (fun s ↦ w s - v s) = fun s ↦ B.eval s * e s :=
    funext fun s ↦ by dsimp [w, e]; rw [hv_eq s]; ring
  have hd1_sub : deriv w ξ - deriv v ξ = deriv (fun s ↦ B.eval s * e s) ξ := by
    rw [← hwv_eq]
    exact (((hw_cd.differentiable (by decide) ξ).hasDerivAt).sub
      ((hv_cd.differentiable (by decide) ξ).hasDerivAt)).deriv.symm
  have hd2_sub : iteratedDeriv 2 w ξ - iteratedDeriv 2 v ξ =
      iteratedDeriv 2 (fun s ↦ B.eval s * e s) ξ := by
    rw [← hwv_eq]; exact (iteratedDeriv_sub hw_cd.contDiffAt hv_cd.contDiffAt).symm
  have hd1_prod : ∀ s : ℝ, deriv (fun t ↦ B.eval t * e t) s =
      B.derivative.eval s * e s + B.eval s * deriv e s := fun s ↦ by
    have hd : HasDerivAt (fun t ↦ B.eval t * e t)
        (B.derivative.eval s * e s + B.eval s * deriv e s) s :=
      (B.hasDerivAt s).mul (he_diff s).hasDerivAt
    exact hd.deriv
  have hd2_prod : iteratedDeriv 2 (fun t ↦ B.eval t * e t) ξ =
      B.derivative.derivative.eval ξ * e ξ + 2 * B.derivative.eval ξ * deriv e ξ +
        B.eval ξ * deriv (deriv e) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1_prod]
    have h12 : HasDerivAt (fun s ↦ B.derivative.eval s * e s + B.eval s * deriv e s)
        ((B.derivative.derivative.eval ξ * e ξ + B.derivative.eval ξ * deriv e ξ) +
          (B.derivative.eval ξ * deriv e ξ + B.eval ξ * deriv (deriv e) ξ)) ξ :=
      ((B.derivative.hasDerivAt ξ).mul (he_diff ξ).hasDerivAt).add
        ((B.hasDerivAt ξ).mul (hde_diff ξ).hasDerivAt)
    rw [h12.deriv]; ring
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hB₀ ξ hξ)
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hB₁ ξ hξ)
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hB₂ ξ hξ)
  have hm₀ : |B.eval ξ * e ξ| ≤ C₀ * ε := by
    rw [abs_mul]; exact mul_le_mul (hB₀ ξ hξ) (he_err ξ hξ) (abs_nonneg _) hC₀_nn
  have hm₁₀ : |B.derivative.eval ξ * e ξ| ≤ C₁ * ε := by
    rw [abs_mul]; exact mul_le_mul (hB₁ ξ hξ) (he_err ξ hξ) (abs_nonneg _) hC₁_nn
  have hm₀₁ : |B.eval ξ * deriv e ξ| ≤ C₀ * ε := by
    rw [abs_mul]; exact mul_le_mul (hB₀ ξ hξ) (hde_err ξ hξ) (abs_nonneg _) hC₀_nn
  have hm₂₀ : |B.derivative.derivative.eval ξ * e ξ| ≤ C₂ * ε := by
    rw [abs_mul]; exact mul_le_mul (hB₂ ξ hξ) (he_err ξ hξ) (abs_nonneg _) hC₂_nn
  have hm₁₁ : |2 * B.derivative.eval ξ * deriv e ξ| ≤ 2 * (C₁ * ε) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg zero_le_two, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hB₁ ξ hξ) (hde_err ξ hξ) (abs_nonneg _) hC₁_nn) zero_le_two
  have hm₀₂ : |B.eval ξ * deriv (deriv e) ξ| ≤ C₀ * ε := by
    rw [abs_mul]
    exact mul_le_mul (hB₀ ξ hξ) (by rw [hd2e_eq ξ]; exact hR₂_err ξ hξ) (abs_nonneg _) hC₀_nn
  refine ⟨?_, ?_, ?_⟩
  · change |w ξ - v ξ| ≤ C₀ * ε
    rwa [congr_fun hwv_eq ξ]
  · change |deriv w ξ - deriv v ξ| ≤ (C₁ + C₀) * ε
    rw [hd1_sub, hd1_prod ξ]
    linarith [abs_add_le (B.derivative.eval ξ * e ξ) (B.eval ξ * deriv e ξ)]
  · change |iteratedDeriv 2 w ξ - iteratedDeriv 2 v ξ| ≤ (C₂ + 2 * C₁ + C₀) * ε
    rw [hd2_sub, hd2_prod]
    have htri1 := abs_add_le
      (B.derivative.derivative.eval ξ * e ξ + 2 * B.derivative.eval ξ * deriv e ξ)
      (B.eval ξ * deriv (deriv e) ξ)
    have htri2 := abs_add_le (B.derivative.derivative.eval ξ * e ξ)
      (2 * B.derivative.eval ξ * deriv e ξ)
    linarith

/-- **Clamped--clamped exponential spectral convergence in $C^2([-1, 1])$**: if
$g \in C^2(\mathbb{R})$ and $g''$ extends holomorphically to the open Bernstein ellipse
`Complex.bernsteinEllipse ρ` ($\rho > 1$) with modulus bounded by $M$, then for every $N \ge 3$ the
clamped profile $w(\xi) = (1 - \xi^2)^2 g(\xi)$ is approximated by an $N$-term expansion $v$ in
`clampedBasisFun` with uniform error at most $\varepsilon$, slope error at most
$5\varepsilon$, and curvature error at most $17\varepsilon$ on $[-1, 1]$, where
$\varepsilon = \frac{2M}{\rho - 1}\rho^{-(N - 3)}$. -/
theorem exists_clampedBasisFun_c2_approx_of_bernsteinEllipse
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {ρ M : ℝ} (hρ : 1 < ρ)
    {G : ℂ → ℂ} (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖G z‖ ≤ M)
    (hG_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, G x = iteratedDeriv 2 g x) {N : ℕ} (hN : 3 ≤ N) :
    let w := fun ξ : ℝ ↦ (1 - ξ ^ 2) ^ 2 * g ξ
    let ε := 2 * M / (ρ - 1) * ρ ^ (-((N - 3 : ℕ) : ℤ))
    ∃ c : Fin N → ℝ,
      let v := fun ξ : ℝ ↦ ∑ j : Fin N, c j * clampedBasisFun j.1 ξ
      ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |w ξ - v ξ| ≤ ε ∧
        |deriv w ξ - deriv v ξ| ≤ 5 * ε ∧ |iteratedDeriv 2 w ξ - iteratedDeriv 2 v ξ| ≤ 17 * ε := by
  let B : ℝ[X] := (1 - Polynomial.X ^ 2) ^ 2
  have hB₀ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.eval s| ≤ 1 := fun s hs ↦ by
    have hev : B.eval s = (1 - s ^ 2) ^ 2 := by simp [B]
    have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h2 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    rw [hev, abs_of_nonneg (sq_nonneg _)]; nlinarith
  have hB₁ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.derivative.eval s| ≤ 4 := fun s hs ↦ by
    have hev : B.derivative.eval s = -4 * s * (1 - s ^ 2) := by
      simp [B, Polynomial.derivative_pow]; ring
    have h1s_nn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h1s_le : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    rw [hev, abs_mul, abs_mul, abs_of_nonneg h1s_nn]
    calc |-4| * |s| * (1 - s ^ 2) = 4 * |s| * (1 - s ^ 2) := by norm_num
      _ ≤ 4 * 1 * 1 := by gcongr; exact abs_le.mpr hs
      _ = 4 := by norm_num
  have hB₂ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.derivative.derivative.eval s| ≤ 8 := fun s hs ↦ by
    have hBp : B = Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 1 := by dsimp [B]; ring
    have hev : B.derivative.derivative.eval s = 12 * s ^ 2 - 4 := by
      rw [hBp]; simp [Polynomial.derivative_pow]; ring
    rw [hev, abs_le]; exact ⟨by nlinarith [sq_nonneg s], by nlinarith [hs.1, hs.2]⟩
  obtain ⟨c, hc⟩ := exists_boundary_c2_approx_of_bernsteinEllipse B hB₀ hB₁ hB₂
    hg hρ hG_diff hG_bound hG_ext hN
  refine ⟨c, fun ξ hξ ↦ ?_⟩
  have hw_eq : (fun s : ℝ ↦ (1 - s ^ 2) ^ 2 * g s) = fun s : ℝ ↦ B.eval s * g s :=
    funext fun s ↦ by simp [B]
  have hv_eq : (fun s : ℝ ↦ ∑ j : Fin N, c j * clampedBasisFun j.1 s) =
      fun s : ℝ ↦ ∑ j : Fin N, c j * (B * Polynomial.Chebyshev.T ℝ j.1).eval s := rfl
  obtain ⟨hb0, hb1, hb2⟩ := hc ξ hξ
  rw [← hw_eq, ← hv_eq] at hb0 hb1 hb2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Index-aligned simply supported exponential spectral convergence in $C^2([-1, 1])$**: if
$g \in C^2(\mathbb{R})$ and $g''$ extends holomorphically to `Complex.bernsteinEllipse ρ`
($\rho > 1$) with modulus bounded by $M$, then for every $N \ge 3$ the profile
$w(\xi) = (1 - \xi^2) g(\xi)$ is approximated by an $N$-term expansion $v$ in
`simplySupportedBasisFun` with uniform error at most $\varepsilon$, slope error at most
$3\varepsilon$, and curvature error at most $7\varepsilon$ on $[-1, 1]$, where
$\varepsilon = \frac{2M}{\rho - 1}\rho^{-(N - 3)}$. -/
theorem exists_simplySupportedBasisFun_c2_approx_of_bernsteinEllipse
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {ρ M : ℝ} (hρ : 1 < ρ)
    {G : ℂ → ℂ} (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖G z‖ ≤ M)
    (hG_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, G x = iteratedDeriv 2 g x) {N : ℕ} (hN : 3 ≤ N) :
    let w := fun ξ : ℝ ↦ (1 - ξ ^ 2) * g ξ
    let ε := 2 * M / (ρ - 1) * ρ ^ (-((N - 3 : ℕ) : ℤ))
    ∃ c : Fin N → ℝ,
      let v := fun ξ : ℝ ↦ ∑ j : Fin N, c j * simplySupportedBasisFun j.1 ξ
      ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |w ξ - v ξ| ≤ ε ∧
        |deriv w ξ - deriv v ξ| ≤ 3 * ε ∧ |iteratedDeriv 2 w ξ - iteratedDeriv 2 v ξ| ≤ 7 * ε := by
  let B : ℝ[X] := 1 - Polynomial.X ^ 2
  have hB₀ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.eval s| ≤ 1 := fun s hs ↦ by
    have hev : B.eval s = 1 - s ^ 2 := by simp [B]
    rw [hev, abs_of_nonneg (by nlinarith [hs.1, hs.2])]; nlinarith [sq_nonneg s]
  have hB₁ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.derivative.eval s| ≤ 2 := fun s hs ↦ by
    have hev : B.derivative.eval s = -2 * s := by simp [B, Polynomial.derivative_pow]
    rw [hev, abs_mul]
    calc |-2| * |s| = 2 * |s| := by norm_num
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hs) zero_le_two
      _ = 2 := mul_one 2
  have hB₂ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |B.derivative.derivative.eval s| ≤ 2 := fun s _ ↦ by
    have hev : B.derivative.derivative.eval s = -2 := by
      rw [show B = -Polynomial.X ^ 2 + 1 by dsimp [B]; ring]; simp [Polynomial.derivative_pow]
    rw [hev]; norm_num
  obtain ⟨c, hc⟩ := exists_boundary_c2_approx_of_bernsteinEllipse B hB₀ hB₁ hB₂
    hg hρ hG_diff hG_bound hG_ext hN
  refine ⟨c, fun ξ hξ ↦ ?_⟩
  have hw_eq : (fun s : ℝ ↦ (1 - s ^ 2) * g s) = fun s : ℝ ↦ B.eval s * g s :=
    funext fun s ↦ by simp [B]
  have hv_eq : (fun s : ℝ ↦ ∑ j : Fin N, c j * simplySupportedBasisFun j.1 s) =
      fun s : ℝ ↦ ∑ j : Fin N, c j * (B * Polynomial.Chebyshev.T ℝ j.1).eval s := rfl
  obtain ⟨hb0, hb1, hb2⟩ := hc ξ hξ
  rw [← hw_eq, ← hv_eq] at hb0 hb1 hb2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma deriv_complex_eq_ofReal_deriv {H : ℂ → ℂ} {h : ℝ → ℝ}
    (hH : Differentiable ℂ H) (hh : Differentiable ℝ h)
    (hext : ∀ x : ℝ, H (x : ℂ) = (h x : ℂ)) (x : ℝ) :
    deriv H (x : ℂ) = ((deriv h x : ℝ) : ℂ) := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ H (t : ℂ)) (deriv H (x : ℂ)) x :=
    (hH (x : ℂ)).hasDerivAt.comp_ofReal
  have hd2 : HasDerivAt (fun t : ℝ ↦ (h t : ℂ)) ((deriv h x : ℝ) : ℂ) x :=
    (hh x).hasDerivAt.ofReal_comp
  rw [funext hext] at hd1
  exact hd1.unique hd2

/-- **Geometric curvature convergence for `ssFundamentalMode` in the index-aligned
simply supported basis**: there exists a nonnegative constant $C$ such that for every $N \ge 3$,
some $N$-term combination of `simplySupportedBasisFun` approximates the curvature
$(w_1^{\mathrm{SS}})''$ uniformly on $[-1, 1]$ within $C \cdot 2^{-N}$, in contrast to the uniform
$\ge 1 / 64$ $L^2$ barrier for `literalSSBasisFun`. -/
theorem exists_simplySupportedBasisFun_ssFundamentalMode_exp_conv :
    ∃ C ≥ 0, ∀ N ≥ 3, ∃ c : Fin N → ℝ, ∀ ξ ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDeriv 2 ssFundamentalMode ξ -
        iteratedDeriv 2 (fun s ↦ ∑ j : Fin N, c j * simplySupportedBasisFun j.1 s) ξ| ≤
        C * (2 : ℝ) ^ (-(N : ℤ)) := by
  let g : ℝ → ℝ := fun x ↦ -dslope (dslope ssFundamentalMode 1) (-1) x
  have hg_an : ∀ x : ℝ, AnalyticAt ℝ g x := fun x ↦ by
    have h0 : ∀ t : ℝ, AnalyticAt ℝ ssFundamentalMode t := fun t ↦ by
      unfold ssFundamentalMode
      exact Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
    exact (((h0 x).dslope 1).dslope (-1)).neg
  have hg_diff : Differentiable ℝ g := fun x ↦ (hg_an x).differentiableAt
  have hdg_an : ∀ x : ℝ, AnalyticAt ℝ (deriv g) x := fun x ↦ (hg_an x).deriv
  have hdg_diff : Differentiable ℝ (deriv g) := fun x ↦ (hdg_an x).differentiableAt
  have hg_cd : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hg_diff, by simp, contDiff_one_iff_deriv.mpr ⟨hdg_diff, ?_⟩⟩
    exact continuous_iff_continuousAt.mpr fun x ↦ ((hdg_an x).deriv).continuousAt
  have hdslope1_m1 : dslope ssFundamentalMode 1 (-1) = 0 := by
    have h := sub_smul_dslope_of_zero ssFundamentalMode_one (-1)
    rw [ssFundamentalMode_neg_one, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hwg : ∀ ξ : ℝ, (1 - ξ ^ 2) * g ξ = ssFundamentalMode ξ := fun ξ ↦ by
    have h1 := sub_smul_dslope_of_zero ssFundamentalMode_one ξ
    have h2 := sub_smul_dslope_of_zero hdslope1_m1 ξ
    rw [smul_eq_mul] at h1 h2
    calc (1 - ξ ^ 2) * g ξ
        = (ξ - 1) * ((ξ - (-1)) * dslope (dslope ssFundamentalMode 1) (-1) ξ) := by
          dsimp [g]; ring
      _ = (ξ - 1) * dslope ssFundamentalMode 1 ξ := by rw [h2]
      _ = ssFundamentalMode ξ := h1
  let F₀ : ℂ → ℂ := fun z ↦ Complex.cos (((Real.pi / 2 : ℝ) : ℂ) * z)
  have hF₀_an : ∀ z : ℂ, AnalyticAt ℂ F₀ z := fun z ↦
    Complex.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
  have hF₀_1 : F₀ 1 = 0 := by
    dsimp [F₀]; rw [mul_one, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hF₀_m1 : F₀ (-1) = 0 := by
    dsimp [F₀]; rw [mul_neg_one, Complex.cos_neg, ← Complex.ofReal_cos, Real.cos_pi_div_two,
      Complex.ofReal_zero]
  let F_g : ℂ → ℂ := fun z ↦ -dslope (dslope F₀ 1) (-1) z
  have hFg_an : ∀ z : ℂ, AnalyticAt ℂ F_g z := fun z ↦ (((hF₀_an z).dslope 1).dslope (-1)).neg
  have hF₁_m1 : dslope F₀ 1 (-1) = 0 := by
    have h := sub_smul_dslope_of_zero hF₀_1 (-1)
    rw [hF₀_m1, smul_eq_mul] at h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hwFg : ∀ z : ℂ, (1 - z ^ 2) * F_g z = F₀ z := fun z ↦ by
    have h1 := sub_smul_dslope_of_zero hF₀_1 z
    have h2 := sub_smul_dslope_of_zero hF₁_m1 z
    rw [smul_eq_mul] at h1 h2
    calc (1 - z ^ 2) * F_g z
        = (z - 1) * ((z - (-1)) * dslope (dslope F₀ 1) (-1) z) := by dsimp [F_g]; ring
      _ = (z - 1) * dslope F₀ 1 z := by rw [h2]
      _ = F₀ z := h1
  have hFg_ne : ∀ x : ℝ, x ≠ 1 → x ≠ -1 → F_g (x : ℂ) = (g x : ℂ) := fun x hx1 hxm1 ↦ by
    have h1x_real : 1 - x ^ 2 ≠ 0 := fun h0 ↦ by
      rcases sq_eq_one_iff.mp (by linarith : x ^ 2 = 1) with rfl | rfl
      · exact hx1 rfl
      · exact hxm1 rfl
    apply mul_left_cancel₀ (by exact_mod_cast h1x_real : (1 - (x : ℂ) ^ 2) ≠ 0)
    have hF₀_real : F₀ (x : ℂ) = (ssFundamentalMode x : ℂ) := by
      dsimp [F₀, ssFundamentalMode]; rw [← Complex.ofReal_mul, Complex.ofReal_cos]
    rw [hwFg (x : ℂ), hF₀_real, ← hwg x]; push_cast; ring
  have hFg_ext : ∀ x : ℝ, F_g (x : ℂ) = (g x : ℂ) := by
    have hcontL : Continuous (fun t : ℝ ↦ F_g (t : ℂ)) :=
      (continuous_iff_continuousAt.mpr fun z ↦ (hFg_an z).continuousAt).comp
        Complex.continuous_ofReal
    have hcontR : Continuous (fun t : ℝ ↦ (g t : ℂ)) :=
      Complex.continuous_ofReal.comp hg_diff.continuous
    intro x
    have hlim : ∀ {a : ℝ}, (∀ n : ℕ, a + ((n + 3 : ℕ) : ℝ)⁻¹ ≠ 1 ∧
        a + ((n + 3 : ℕ) : ℝ)⁻¹ ≠ -1) → F_g (a : ℂ) = (g a : ℂ) := fun {a} hne ↦ by
      have hseq : Filter.Tendsto (fun n : ℕ ↦ a + ((n + 3 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 3)))
      exact tendsto_nhds_unique (hcontL.continuousAt.tendsto.comp hseq)
        ((hcontR.continuousAt.tendsto.comp hseq).congr fun n ↦
          (hFg_ne _ (hne n).1 (hne n).2).symm)
    rcases eq_or_ne x 1 with rfl | hx1
    · exact hlim fun n ↦ ⟨by linarith [show (0 : ℝ) < ((n + 3 : ℕ) : ℝ)⁻¹ by positivity],
        by linarith [show (0 : ℝ) < ((n + 3 : ℕ) : ℝ)⁻¹ by positivity]⟩
    · rcases eq_or_ne x (-1) with rfl | hxm1
      · exact hlim fun n ↦ by
          have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ)⁻¹ := by positivity
          have hlt1 : ((n + 3 : ℕ) : ℝ)⁻¹ < 1 :=
            inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 3))
          exact ⟨by linarith, by linarith⟩
      · exact hFg_ne x hx1 hxm1
  let G : ℂ → ℂ := fun z ↦ deriv (deriv F_g) z
  have hFg_diff : Differentiable ℂ F_g := fun z ↦ (hFg_an z).differentiableAt
  have hdFg_an : ∀ z : ℂ, AnalyticAt ℂ (deriv F_g) z := fun z ↦ (hFg_an z).deriv
  have hdFg_diff : Differentiable ℂ (deriv F_g) := fun z ↦ (hdFg_an z).differentiableAt
  have hG_diff_all : Differentiable ℂ G := fun z ↦ ((hdFg_an z).deriv).differentiableAt
  have hd1_ext : ∀ x : ℝ, deriv F_g (x : ℂ) = ((deriv g x : ℝ) : ℂ) :=
    deriv_complex_eq_ofReal_deriv hFg_diff hg_diff hFg_ext
  have hG_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, G (x : ℂ) = ((iteratedDeriv 2 g x : ℝ) : ℂ) :=
    fun x _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact deriv_complex_eq_ofReal_deriv hdFg_diff hdg_diff hd1_ext x
  have hsub_ball : Complex.bernsteinEllipse 2 ⊆ Metric.closedBall (0 : ℂ) 2 := by
    intro w hw; rw [Complex.bernsteinEllipse_def] at hw
    rcases hw with ⟨z, ⟨hz1, hz2⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.joukowsky_def]
    have hz_pos : 0 < ‖z‖ := (by positivity : (0 : ℝ) < 2⁻¹).trans hz1
    have hinv_le : ‖z⁻¹‖ ≤ 2 := by rw [norm_inv]; exact (inv_le_comm₀ hz_pos two_pos).mpr hz1.le
    calc ‖(z + z⁻¹) / 2‖ = ‖z + z⁻¹‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖z‖ + ‖z⁻¹‖) / 2 := by gcongr; exact norm_add_le z z⁻¹
      _ ≤ 2 := by linarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hG_diff_all.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hG_bound : ∀ z ∈ Complex.bernsteinEllipse 2, ‖G z‖ ≤ M :=
    fun z hz ↦ (hM₀ z (hsub_ball hz)).trans (le_max_left M₀ 0)
  refine ⟨112 * M, by positivity, fun N hN ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_simplySupportedBasisFun_c2_approx_of_bernsteinEllipse
    hg_cd one_lt_two hG_diff_all.differentiableOn hG_bound hG_ext hN
  refine ⟨c, fun ξ hξ ↦ ?_⟩
  have hcurv := (hc ξ hξ).2.2
  rw [show (fun s : ℝ ↦ (1 - s ^ 2) * g s) = ssFundamentalMode from funext hwg] at hcurv
  refine hcurv.trans_eq ?_
  have hexp : (-((N - 3 : ℕ) : ℤ)) = (3 : ℤ) + (-(N : ℤ)) := by omega
  rw [hexp, zpow_add₀ two_ne_zero]; norm_num; ring

end Papers.arxiv_2509_11946
