module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2502_07318.ChannelDerivatives
public import Papers.arxiv_2502_07318.ChannelModel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Second-Order Taylor Expansion of the Dyadic Green's Channel

This module formalizes the second-order Taylor expansion of the $3 \times 3$ dyadic Green's
channel matrix $\mathbf{H}_m(\mathbf{r})$ around a target receiver location
$\mathbf{r}_0 \in \mathbb{R}^3$.

## Main declarations

* Spectral operator-norm bounds: `l2_opNorm_radialProjector_le`, `l2_opNorm_perpProjector_le`,
  `l2_opNorm_elementChannel_le`, `exists_nicePolynomial_channelGradient_bound`,
  `exists_nicePolynomial_channelHessian_bound`.
* Main expansion theorems (Proposition 1): `channel_taylor_expansion`,
  `channel_taylor_expansion_zMin`.
* Errata witness: `exists_channelHessianUnhalved_taylor_counterexample`.

## Source correspondence

Formalizes Section II (Proposition 1) and Appendix A of `main.tex` (`arXiv:2502.07318v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_07318

open Matrix
open scoped Matrix ComplexConjugate RealInnerProductSpace Matrix.Norms.L2Operator

private instance instL2OpNormedAlgebraReal3 : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private lemma l2_opNorm_le_of_mulVec {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin x‖ ≤ C * ‖x‖) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ h x

private lemma l2_opNorm_vecMulVec_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
  refine l2_opNorm_le_of_mulVec _ (by positivity) fun x ↦ ?_
  have hv : (Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp v)).toEuclideanLin x =
      (inner ℝ v x) • u := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hv, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg u)).trans_eq
    (by ring)

private lemma l2_opNorm_map_ofReal_le (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A.map Complex.ofReal‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_mulVec _ (norm_nonneg A) fun x ↦ ?_
  let xRe : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ (x.ofLp i).re
  let xIm : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ (x.ofLp i).im
  have hx_sq : ‖x‖ ^ 2 = ‖xRe‖ ^ 2 + ‖xIm‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [xRe, xIm, sq]
  have hAx_sq : ‖(A.map Complex.ofReal).toEuclideanLin x‖ ^ 2 =
      ‖A.toEuclideanLin xRe‖ ^ 2 + ‖A.toEuclideanLin xIm‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : (∑ j : Fin 3, ((A i j : ℝ) : ℂ) * x.ofLp j).re =
        ∑ j : Fin 3, A i j * (x.ofLp j).re := by simp [Complex.re_sum]
    have him : (∑ j : Fin 3, ((A i j : ℝ) : ℂ) * x.ofLp j).im =
        ∑ j : Fin 3, A i j * (x.ofLp j).im := by simp [Complex.im_sum]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; simp [xRe, xIm, sq]
  have hbound : ‖(A.map Complex.ofReal).toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [hAx_sq, mul_pow, hx_sq, mul_add]
    exact add_le_add
      ((pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec xRe) 2).trans_eq (by ring))
      ((pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec xIm) 2).trans_eq (by ring))
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg A) (norm_nonneg x)) hbound

private lemma l2_opNorm_proj_pair (p r : EuclideanSpace ℝ (Fin 3)) :
    ‖radialProjector p r‖ ≤ 1 ∧ ‖perpProjector p r‖ ≤ 1 := by
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖(radialProjector p r).toEuclideanLin x‖ ^ 2 +
        ‖(perpProjector p r).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    set u := (radialProjector p r).toEuclideanLin x
    set v := (perpProjector p r).toEuclideanLin x
    have huv_add : u + v = x := by
      ext i; simp [u, v, Matrix.toLpLin_apply, perpProjector_def, Matrix.sub_mulVec]
    have huv_orth : inner ℝ u v = 0 := by
      simp only [u, v, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mulVec, dotProduct]
      have hterm : ∀ i : Fin 3,
          (∑ k : Fin 3, perpProjector p r i k * x.ofLp k) *
            (∑ j : Fin 3, radialProjector p r i j * x.ofLp j) =
          ∑ j : Fin 3, ∑ k : Fin 3,
            x.ofLp j * (radialProjector p r j i * perpProjector p r i k) * x.ofLp k := by
        intro i; rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsym : radialProjector p r i k = radialProjector p r k i :=
          congr_fun (congr_fun (radialProjector_isSymm p r) k) i
        rw [hsym]; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hjk := congr_fun (congr_fun (radialProjector_mul_perpProjector p r) j) k
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hjk
      calc ∑ i : Fin 3, x.ofLp j * (radialProjector p r j i * perpProjector p r i k) * x.ofLp k
          = (∑ i : Fin 3, x.ofLp j * (radialProjector p r j i * perpProjector p r i k)) *
              x.ofLp k := by rw [← Finset.sum_mul]
        _ = (x.ofLp j * ∑ i : Fin 3, radialProjector p r j i * perpProjector p r i k) *
              x.ofLp k := by rw [← Finset.mul_sum]
        _ = 0 := by rw [hjk, mul_zero, zero_mul]
    rw [← huv_add, norm_add_sq_real, huv_orth, mul_zero, add_zero]
  refine ⟨l2_opNorm_le_of_mulVec _ zero_le_one fun x ↦ ?_,
    l2_opNorm_le_of_mulVec _ zero_le_one fun x ↦ ?_⟩
  · have hu : ‖(radialProjector p r).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      linarith [hquad x, sq_nonneg ‖(perpProjector p r).toEuclideanLin x‖]
    simpa using (abs_le_of_sq_le_sq' hu (norm_nonneg x)).2
  · have hv : ‖(perpProjector p r).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      linarith [hquad x, sq_nonneg ‖(radialProjector p r).toEuclideanLin x‖]
    simpa using (abs_le_of_sq_le_sq' hv (norm_nonneg x)).2

/-- The radial projector $\mathbf{P}_m$ has spectral operator norm at most $1$. -/
theorem l2_opNorm_radialProjector_le (p r : EuclideanSpace ℝ (Fin 3)) :
    ‖radialProjector p r‖ ≤ 1 := (l2_opNorm_proj_pair p r).1

/-- The perpendicular projector $\mathbf{P}_m^\perp$ has spectral operator norm at most $1$. -/
theorem l2_opNorm_perpProjector_le (p r : EuclideanSpace ℝ (Fin 3)) :
    ‖perpProjector p r‖ ≤ 1 := (l2_opNorm_proj_pair p r).2

private lemma abs_dotProduct_mulVec_le (M : Matrix (Fin 3) (Fin 3) ℝ)
    (a b : EuclideanSpace ℝ (Fin 3)) :
    |dotProduct (WithLp.ofLp a) (M *ᵥ WithLp.ofLp b)| ≤ ‖M‖ * ‖a‖ * ‖b‖ := by
  have hinner : dotProduct (WithLp.ofLp a) (M *ᵥ WithLp.ofLp b) =
      inner ℝ a (M.toEuclideanLin b) := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [hinner]
  calc |inner ℝ a (M.toEuclideanLin b)|
      ≤ ‖a‖ * ‖M.toEuclideanLin b‖ := abs_real_inner_le_norm a (M.toEuclideanLin b)
    _ ≤ ‖a‖ * (‖M‖ * ‖b‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec b) (norm_nonneg a)
    _ = ‖M‖ * ‖a‖ * ‖b‖ := by ring

private lemma norm_greenScalar_le (ξ : ℂ) {lam : ℝ} (hlam : 0 ≤ lam)
    (p r : EuclideanSpace ℝ (Fin 3)) :
    ‖greenScalar ξ lam p r‖ ≤ (‖ξ‖ / lam) * ‖r - p‖⁻¹ := by
  rw [greenScalar_def]
  have hexp : ‖Complex.exp (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
      ((‖r - p‖ : ℝ) : ℂ))‖ = 1 := by
    have hre : (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * ((‖r - p‖ : ℝ) : ℂ)) =
        ((-(2 * Real.pi / lam * ‖r - p‖) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp, mul_one, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hlam, one_div, norm_inv, Complex.norm_real, norm_norm]

/-- Spectral operator-norm bound on the elementwise dyadic Green's channel matrix
$\|\mathbf{H}_m(\mathbf{r})\| \le \frac{|\xi|}{\lambda} \|\mathbf{r} - \mathbf{p}_m\|^{-1}$. -/
theorem l2_opNorm_elementChannel_le (ξ : ℂ) {lam : ℝ} (hlam : 0 ≤ lam)
    (p r : EuclideanSpace ℝ (Fin 3)) :
    ‖elementChannel ξ lam p r‖ ≤ (‖ξ‖ / lam) * ‖r - p‖⁻¹ := by
  have hch : elementChannel ξ lam p r =
      greenScalar ξ lam p r • (perpProjector p r).map Complex.ofReal := by ext i j; simp
  rw [hch, norm_smul]
  calc ‖greenScalar ξ lam p r‖ * ‖(perpProjector p r).map Complex.ofReal‖
      ≤ ((‖ξ‖ / lam) * ‖r - p‖⁻¹) * 1 :=
        mul_le_mul (norm_greenScalar_le ξ hlam p r)
          ((l2_opNorm_map_ofReal_le _).trans (l2_opNorm_perpProjector_le p r))
          (norm_nonneg _) (by positivity)
    _ = (‖ξ‖ / lam) * ‖r - p‖⁻¹ := mul_one _

private lemma l2_opNorm_perpProjectorDeriv_le (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    ‖perpProjectorDeriv p r a‖ ≤ 2 * ‖r - p‖⁻¹ * ‖a‖ := by
  have hd : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrp)
  rw [perpProjectorDeriv_def, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a) * perpProjector p r‖ ≤
      ‖r - p‖ * ‖a‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (by
      simpa using mul_le_mul (l2_opNorm_vecMulVec_le (r - p) a)
        (l2_opNorm_perpProjector_le p r) (norm_nonneg _) (by positivity))
  have h2 : ‖perpProjector p r * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p))‖ ≤
      ‖r - p‖ * ‖a‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (by
      calc ‖perpProjector p r‖ * ‖Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p))‖
          ≤ 1 * (‖a‖ * ‖r - p‖) := mul_le_mul (l2_opNorm_perpProjector_le p r)
              (l2_opNorm_vecMulVec_le a (r - p)) (norm_nonneg _) zero_le_one
        _ = ‖r - p‖ * ‖a‖ := by ring)
  calc (‖r - p‖ ^ 2)⁻¹ * ‖_ + _‖
      ≤ (‖r - p‖ ^ 2)⁻¹ * (‖r - p‖ * ‖a‖ + ‖r - p‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = 2 * ‖r - p‖⁻¹ * ‖a‖ := by field_simp; ring

private lemma l2_opNorm_triple_le (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) {cA cB : ℝ} (hcA : 0 ≤ cA)
    (hA : ‖A‖ ≤ cA) (hB : ‖B‖ ≤ cB) :
    ‖A * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * B‖ ≤ cA * cB * ‖a‖ ^ 2 := by
  have hD : ‖Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)‖ ≤ ‖a‖ ^ 2 := by
    simpa [sq] using l2_opNorm_vecMulVec_le a a
  calc ‖A * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * B‖
      ≤ ‖A * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖A‖ * ‖Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg B)
    _ ≤ (cA * ‖a‖ ^ 2) * cB :=
        mul_le_mul (mul_le_mul hA hD (norm_nonneg _) hcA) hB (norm_nonneg _) (by positivity)
    _ = cA * cB * ‖a‖ ^ 2 := by ring

private lemma l2_opNorm_quadSmul_le (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) {cA cB : ℝ} (hcA : 0 ≤ cA)
    (hA : ‖A‖ ≤ cA) (hB : ‖B‖ ≤ cB) :
    ‖(dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp a)) • B‖ ≤ cA * cB * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs]
  have hq : |dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp a)| ≤ cA * ‖a‖ ^ 2 := by
    calc |dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp a)|
        ≤ ‖A‖ * ‖a‖ * ‖a‖ := abs_dotProduct_mulVec_le A a a
      _ ≤ cA * ‖a‖ * ‖a‖ := by gcongr
      _ = cA * ‖a‖ ^ 2 := by ring
  calc |dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp a)| * ‖B‖
      ≤ (cA * ‖a‖ ^ 2) * cB := mul_le_mul hq hB (norm_nonneg _) (by positivity)
    _ = cA * cB * ‖a‖ ^ 2 := by ring

private lemma l2_opNorm_mulDeriv_le {A A' B B' : Matrix (Fin 3) (Fin 3) ℝ}
    (a : EuclideanSpace ℝ (Fin 3)) {u : ℝ} (hu : 0 ≤ u) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hA' : ‖A'‖ ≤ 2 * u * ‖a‖) (hB' : ‖B'‖ ≤ 2 * u * ‖a‖) :
    ‖mulDeriv A A' (Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)) B B'‖ ≤
      4 * u * ‖a‖ ^ 3 := by
  rw [mulDeriv_def]
  linarith [norm_add_le (A' * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * B)
    (A * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * B'),
    l2_opNorm_triple_le A' B a (by positivity) hA' hB,
    l2_opNorm_triple_le A B' a zero_le_one hA hB']

private lemma l2_opNorm_quadDeriv_le {A A' B B' : Matrix (Fin 3) (Fin 3) ℝ}
    (a : EuclideanSpace ℝ (Fin 3)) {u : ℝ} (hu : 0 ≤ u) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hA' : ‖A'‖ ≤ 2 * u * ‖a‖) (hB' : ‖B'‖ ≤ 2 * u * ‖a‖) :
    ‖quadDeriv a A A' B B'‖ ≤ 4 * u * ‖a‖ ^ 3 := by
  rw [quadDeriv_def]
  linarith [norm_add_le ((dotProduct (WithLp.ofLp a) (A' *ᵥ WithLp.ofLp a)) • B)
    ((dotProduct (WithLp.ofLp a) (A *ᵥ WithLp.ofLp a)) • B'),
    l2_opNorm_quadSmul_le A' B a (by positivity) hA' hB,
    l2_opNorm_quadSmul_le A B' a zero_le_one hA hB']

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (x₁ x₂ x₃ : E) :
    ‖x₁ + x₂ + x₃‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private lemma norm_add5_le {E : Type*} [SeminormedAddCommGroup E] (x₁ x₂ x₃ x₄ x₅ : E) :
    ‖x₁ + x₂ + x₃ + x₄ + x₅‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ :=
  calc ‖x₁ + x₂ + x₃ + x₄ + x₅‖
      ≤ ‖x₁ + x₂ + x₃ + x₄‖ + ‖x₅‖ := norm_add_le _ _
    _ ≤ (‖x₁ + x₂ + x₃‖ + ‖x₄‖) + ‖x₅‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖x₁‖ + ‖x₂‖ + ‖x₃‖) + ‖x₄‖) + ‖x₅‖ :=
        add_le_add (add_le_add (norm_add3_le _ _ _) le_rfl) le_rfl
    _ = ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ := by ring

private lemma norm_add_sub_le {E : Type*} [SeminormedAddCommGroup E] (x₁ x₂ x₃ : E) :
    ‖x₁ + x₂ - x₃‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ :=
  (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private lemma norm_two_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {b : ℝ} (h : ‖x‖ ≤ b) : ‖(2 : ℝ) • x‖ ≤ 2 * b := by
  have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [norm_smul, h2]; linarith

private lemma norm_neg_two_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {b : ℝ} (h : ‖x‖ ≤ b) : ‖(-2 : ℝ) • x‖ ≤ 2 * b := by
  have hn2 : ‖(-2 : ℝ)‖ = 2 := by norm_num
  rw [norm_smul, hn2]; linarith

private lemma l2_opNorm_hessianXi1_le (p r a : EuclideanSpace ℝ (Fin 3)) :
    ‖hessianXi1 p r a‖ ≤ 9 * ‖a‖ ^ 2 := by
  set P := radialProjector p r; set Pp := perpProjector p r
  have hP := l2_opNorm_radialProjector_le p r; have hPp := l2_opNorm_perpProjector_le p r
  rw [hessianXi1_def]
  have h5 : ‖(2 * dotProduct (WithLp.ofLp a) (Pp *ᵥ WithLp.ofLp a)) • P‖ ≤ 2 * ‖a‖ ^ 2 := by
    rw [← smul_smul]
    simpa using norm_two_smul_le _ (l2_opNorm_quadSmul_le Pp P a zero_le_one hPp hP)
  linarith [norm_add5_le
    ((-2 : ℝ) • (Pp * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * Pp))
    ((2 : ℝ) • (P * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * Pp))
    ((2 : ℝ) • (Pp * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * P))
    ((dotProduct (WithLp.ofLp a) (P *ᵥ WithLp.ofLp a)) • Pp)
    ((2 * dotProduct (WithLp.ofLp a) (Pp *ᵥ WithLp.ofLp a)) • P),
    norm_neg_two_smul_le _ (l2_opNorm_triple_le Pp Pp a zero_le_one hPp hPp),
    norm_two_smul_le _ (l2_opNorm_triple_le P Pp a zero_le_one hP hPp),
    norm_two_smul_le _ (l2_opNorm_triple_le Pp P a zero_le_one hPp hP),
    l2_opNorm_quadSmul_le P Pp a zero_le_one hP hPp, h5]

private lemma l2_opNorm_hessianXi2_le (p r a : EuclideanSpace ℝ (Fin 3)) :
    ‖hessianXi2 p r a‖ ≤ 5 * ‖a‖ ^ 2 := by
  set P := radialProjector p r; set Pp := perpProjector p r
  have hP := l2_opNorm_radialProjector_le p r; have hPp := l2_opNorm_perpProjector_le p r
  rw [hessianXi2_def]
  linarith [norm_add_sub_le
    ((2 : ℝ) • (P * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * Pp))
    ((2 : ℝ) • (Pp * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) * P))
    ((dotProduct (WithLp.ofLp a) (Pp *ᵥ WithLp.ofLp a)) • Pp),
    norm_two_smul_le _ (l2_opNorm_triple_le P Pp a zero_le_one hP hPp),
    norm_two_smul_le _ (l2_opNorm_triple_le Pp P a zero_le_one hPp hP),
    l2_opNorm_quadSmul_le Pp Pp a zero_le_one hPp hPp]

private lemma l2_opNorm_hessianXi3_le (p r a : EuclideanSpace ℝ (Fin 3)) :
    ‖hessianXi3 p r a‖ ≤ ‖a‖ ^ 2 := by
  rw [hessianXi3_def]
  simpa using l2_opNorm_quadSmul_le (radialProjector p r) (perpProjector p r) a zero_le_one
    (l2_opNorm_radialProjector_le p r) (l2_opNorm_perpProjector_le p r)

private lemma l2_opNorm_hessianXi1Deriv_le (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    ‖hessianXi1Deriv p r a‖ ≤ 36 * ‖r - p‖⁻¹ * ‖a‖ ^ 3 := by
  set P := radialProjector p r; set Pp := perpProjector p r
  set P' := radialProjectorDeriv p r a; set Pp' := perpProjectorDeriv p r a
  have hP := l2_opNorm_radialProjector_le p r; have hPp := l2_opNorm_perpProjector_le p r
  have hPp' := l2_opNorm_perpProjectorDeriv_le p r a hrp
  have hP' : ‖P'‖ ≤ 2 * ‖r - p‖⁻¹ * ‖a‖ := by
    dsimp only [P']; rw [radialProjectorDeriv_def, norm_neg]; exact hPp'
  have hu : 0 ≤ ‖r - p‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  set D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
  rw [hessianXi1Deriv_def]
  linarith [norm_add5_le ((-2 : ℝ) • mulDeriv Pp Pp' D Pp Pp')
    ((2 : ℝ) • mulDeriv P P' D Pp Pp') ((2 : ℝ) • mulDeriv Pp Pp' D P P')
    (quadDeriv a P P' Pp Pp') ((2 : ℝ) • quadDeriv a Pp Pp' P P'),
    norm_neg_two_smul_le _ (l2_opNorm_mulDeriv_le a hu hPp hPp hPp' hPp'),
    norm_two_smul_le _ (l2_opNorm_mulDeriv_le a hu hP hPp hP' hPp'),
    norm_two_smul_le _ (l2_opNorm_mulDeriv_le a hu hPp hP hPp' hP'),
    l2_opNorm_quadDeriv_le a hu hP hPp hP' hPp',
    norm_two_smul_le _ (l2_opNorm_quadDeriv_le a hu hPp hP hPp' hP')]

private lemma l2_opNorm_hessianXi2Deriv_le (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    ‖hessianXi2Deriv p r a‖ ≤ 20 * ‖r - p‖⁻¹ * ‖a‖ ^ 3 := by
  set P := radialProjector p r; set Pp := perpProjector p r
  set P' := radialProjectorDeriv p r a; set Pp' := perpProjectorDeriv p r a
  have hP := l2_opNorm_radialProjector_le p r; have hPp := l2_opNorm_perpProjector_le p r
  have hPp' := l2_opNorm_perpProjectorDeriv_le p r a hrp
  have hP' : ‖P'‖ ≤ 2 * ‖r - p‖⁻¹ * ‖a‖ := by
    dsimp only [P']; rw [radialProjectorDeriv_def, norm_neg]; exact hPp'
  have hu : 0 ≤ ‖r - p‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  set D := Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a)
  rw [hessianXi2Deriv_def]
  linarith [norm_add_sub_le ((2 : ℝ) • mulDeriv P P' D Pp Pp')
    ((2 : ℝ) • mulDeriv Pp Pp' D P P') (quadDeriv a Pp Pp' Pp Pp'),
    norm_two_smul_le _ (l2_opNorm_mulDeriv_le a hu hP hPp hP' hPp'),
    norm_two_smul_le _ (l2_opNorm_mulDeriv_le a hu hPp hP hPp' hP'),
    l2_opNorm_quadDeriv_le a hu hPp hPp hPp' hPp']

private lemma l2_opNorm_hessianXi3Deriv_le (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    ‖hessianXi3Deriv p r a‖ ≤ 4 * ‖r - p‖⁻¹ * ‖a‖ ^ 3 := by
  have hPp' := l2_opNorm_perpProjectorDeriv_le p r a hrp
  have hP' : ‖radialProjectorDeriv p r a‖ ≤ 2 * ‖r - p‖⁻¹ * ‖a‖ := by
    rw [radialProjectorDeriv_def, norm_neg]; exact hPp'
  rw [hessianXi3Deriv_def]
  exact l2_opNorm_quadDeriv_le a (inv_nonneg.mpr (norm_nonneg _))
    (l2_opNorm_radialProjector_le p r) (l2_opNorm_perpProjector_le p r) hP' hPp'

private lemma isNice_C_mul_X_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    IsNicePolynomial (Polynomial.C a * Polynomial.X ^ k) :=
  isNicePolynomial_mul (isNicePolynomial_C ha) (isNicePolynomial_pow isNicePolynomial_X k)

/-- Nice polynomial spectral-norm bound for `channelGradient`. -/
theorem exists_nicePolynomial_channelGradient_bound (ξ : ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ P : Polynomial ℝ, IsNicePolynomial P ∧
      ∀ (p r₀ Δr : EuclideanSpace ℝ (Fin 3)),
        r₀ ≠ p → ‖channelGradient ξ lam p r₀ Δr‖ ≤ P.eval (‖r₀ - p‖⁻¹) * ‖Δr‖ := by
  let c : ℝ := 2 * Real.pi / lam
  have hc : 0 ≤ c := by positivity
  let P : Polynomial ℝ :=
    Polynomial.C (‖ξ‖ / lam) * (Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X)
  refine ⟨P, ?_, fun p r₀ Δr hrp ↦ ?_⟩
  · exact isNicePolynomial_mul (isNicePolynomial_C (by positivity))
      (isNicePolynomial_add (isNice_C_mul_X_pow (by norm_num) 2)
        (isNicePolynomial_mul (isNicePolynomial_C hc) isNicePolynomial_X))
  · have hd : 0 < ‖r₀ - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrp)
    have hH := l2_opNorm_elementChannel_le ξ hlam.le p r₀
    have hV₁ : ‖(Matrix.vecMulVec (WithLp.ofLp (r₀ - p)) (WithLp.ofLp Δr)).map Complex.ofReal‖ ≤
        ‖r₀ - p‖ * ‖Δr‖ :=
      (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_vecMulVec_le (r₀ - p) Δr)
    have hV₂ : ‖(Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp (r₀ - p))).map Complex.ofReal‖ ≤
        ‖r₀ - p‖ * ‖Δr‖ :=
      (l2_opNorm_map_ofReal_le _).trans ((l2_opNorm_vecMulVec_le Δr (r₀ - p)).trans_eq
        (mul_comm _ _))
    have hsc1 : ‖-(1 + Complex.I * ((c * ‖r₀ - p‖ : ℝ) : ℂ)) *
        ((inner ℝ Δr (r₀ - p) / ‖r₀ - p‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (1 + c * ‖r₀ - p‖) * (‖Δr‖ * ‖r₀ - p‖⁻¹) := by
      rw [norm_mul, norm_neg]
      have ha : ‖(1 : ℂ) + Complex.I * ((c * ‖r₀ - p‖ : ℝ) : ℂ)‖ ≤ 1 + c * ‖r₀ - p‖ := by
        calc ‖_‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * ((c * ‖r₀ - p‖ : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = 1 + c * ‖r₀ - p‖ := by
              rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg hc hd.le)]
      have hb : ‖((inner ℝ Δr (r₀ - p) / ‖r₀ - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖Δr‖ * ‖r₀ - p‖⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sq]
        calc |inner ℝ Δr (r₀ - p)| / ‖r₀ - p‖ ^ 2
            ≤ (‖Δr‖ * ‖r₀ - p‖) / ‖r₀ - p‖ ^ 2 :=
              div_le_div_of_nonneg_right (abs_real_inner_le_norm Δr (r₀ - p)) (by positivity)
          _ = ‖Δr‖ * ‖r₀ - p‖⁻¹ := by field_simp
      exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
    have hsc2 : ‖((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)⁻¹‖ = (‖r₀ - p‖ ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [channelGradient_def]
    calc ‖_ - _ - _‖
        ≤ ‖_‖ + ‖_‖ + ‖_‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (1 + c * ‖r₀ - p‖) * (‖Δr‖ * ‖r₀ - p‖⁻¹) * ((‖ξ‖ / lam) * ‖r₀ - p‖⁻¹) +
            (‖r₀ - p‖ ^ 2)⁻¹ * ((‖r₀ - p‖ * ‖Δr‖) * ((‖ξ‖ / lam) * ‖r₀ - p‖⁻¹)) +
            (‖r₀ - p‖ ^ 2)⁻¹ * (((‖ξ‖ / lam) * ‖r₀ - p‖⁻¹) * (‖r₀ - p‖ * ‖Δr‖)) := by
          simp only [norm_smul, hsc2]
          exact add_le_add (add_le_add
            (mul_le_mul hsc1 hH (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul hV₁ hH (norm_nonneg _) (by positivity))) (by positivity)))
            (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul hH hV₂ (norm_nonneg _) (by positivity))) (by positivity))
      _ = P.eval (‖r₀ - p‖⁻¹) * ‖Δr‖ := by
          simp only [P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          field_simp; ring

/-- Nice polynomial spectral-norm bound for `channelHessian`. -/
theorem exists_nicePolynomial_channelHessian_bound (ξ : ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ P : Polynomial ℝ, IsNicePolynomial P ∧
      ∀ (p r₀ Δr : EuclideanSpace ℝ (Fin 3)),
        r₀ ≠ p → ‖channelHessian ξ lam p r₀ Δr‖ ≤ P.eval (‖r₀ - p‖⁻¹) * ‖Δr‖ ^ 2 := by
  let c : ℝ := 2 * Real.pi / lam
  have hc : 0 ≤ c := by positivity
  let Pα : Polynomial ℝ := Polynomial.X + Polynomial.C c
  let P : Polynomial ℝ := Polynomial.C ((1 / 2 : ℝ) * (‖ξ‖ / lam)) *
    (Polynomial.C 9 * Polynomial.X ^ 3 + Polynomial.C 5 * Polynomial.X ^ 2 * Pα +
      Polynomial.X * Pα ^ 2)
  refine ⟨P, ?_, fun p r₀ Δr hrp ↦ ?_⟩
  · have hPα : IsNicePolynomial Pα :=
      isNicePolynomial_add isNicePolynomial_X (isNicePolynomial_C hc)
    exact isNicePolynomial_mul (isNicePolynomial_C (by positivity))
      (isNicePolynomial_add (isNicePolynomial_add (isNice_C_mul_X_pow (by norm_num) 3)
        (isNicePolynomial_mul (isNice_C_mul_X_pow (by norm_num) 2) hPα))
        (isNicePolynomial_mul isNicePolynomial_X (isNicePolynomial_pow hPα 2)))
  · have hd : 0 < ‖r₀ - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrp)
    have hφ : ‖greenScalar ξ lam p r₀ / ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (‖ξ‖ / lam) * ‖r₀ - p‖⁻¹ ^ 3 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖greenScalar ξ lam p r₀‖ / ‖r₀ - p‖ ^ 2
          ≤ ((‖ξ‖ / lam) * ‖r₀ - p‖⁻¹) / ‖r₀ - p‖ ^ 2 :=
            div_le_div_of_nonneg_right (norm_greenScalar_le ξ hlam.le p r₀) (by positivity)
        _ = (‖ξ‖ / lam) * ‖r₀ - p‖⁻¹ ^ 3 := by field_simp
    set α : ℂ := 1 + Complex.I * ((c * ‖r₀ - p‖ : ℝ) : ℂ)
    have hα : ‖α‖ ≤ 1 + c * ‖r₀ - p‖ := by
      calc ‖α‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * ((c * ‖r₀ - p‖ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = 1 + c * ‖r₀ - p‖ := by
            rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg hc hd.le)]
    have hX1 := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi1_le p r₀ Δr)
    have hX2 := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi2_le p r₀ Δr)
    have hX3 := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi3_le p r₀ Δr)
    rw [channelHessian_def, norm_smul, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    have ht2 : ‖α • (hessianXi2 p r₀ Δr).map Complex.ofReal‖ ≤
        (1 + c * ‖r₀ - p‖) * (5 * ‖Δr‖ ^ 2) := by
      rw [norm_smul]; exact mul_le_mul hα hX2 (norm_nonneg _) (by positivity)
    have ht3 : ‖α ^ 2 • (hessianXi3 p r₀ Δr).map Complex.ofReal‖ ≤
        (1 + c * ‖r₀ - p‖) ^ 2 * ‖Δr‖ ^ 2 := by
      rw [norm_smul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα 2) hX3 (norm_nonneg _) (by positivity)
    calc (1 / 2 : ℝ) * (‖_‖ * ‖_ + α • _ + α ^ 2 • _‖)
        ≤ (1 / 2 : ℝ) * (((‖ξ‖ / lam) * ‖r₀ - p‖⁻¹ ^ 3) *
            (9 * ‖Δr‖ ^ 2 + (1 + c * ‖r₀ - p‖) * (5 * ‖Δr‖ ^ 2) +
              (1 + c * ‖r₀ - p‖) ^ 2 * ‖Δr‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hφ ((norm_add3_le _ _ _).trans
            (add_le_add (add_le_add hX1 ht2) ht3))
            (norm_nonneg _) (by positivity)) (by norm_num)
      _ = P.eval (‖r₀ - p‖⁻¹) * ‖Δr‖ ^ 2 := by
          simp only [P, Pα, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          field_simp

private lemma l2_opNorm_channelThirdDeriv_le (ξ : ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Q : Polynomial ℝ, IsNicePolynomial Q ∧
      ∀ (p r a : EuclideanSpace ℝ (Fin 3)),
        r ≠ p → ‖channelThirdDeriv ξ lam p r a‖ ≤ Q.eval (‖r - p‖⁻¹) * ‖a‖ ^ 3 := by
  let c : ℝ := 2 * Real.pi / lam
  have hc : 0 ≤ c := by positivity
  let Pα : Polynomial ℝ := Polynomial.X + Polynomial.C c
  let Pφ' : Polynomial ℝ := Polynomial.C 3 * Polynomial.X + Polynomial.C c
  let Q : Polynomial ℝ := Polynomial.C (‖ξ‖ / lam) *
    (Pφ' * (Polynomial.C 9 * Polynomial.X ^ 3 + Polynomial.C 5 * Polynomial.X ^ 2 * Pα +
        Polynomial.X * Pα ^ 2) +
      (Polynomial.C 36 * Polynomial.X ^ 4 + Polynomial.C 20 * Polynomial.X ^ 3 * Pα +
        Polynomial.C 4 * Polynomial.X ^ 2 * Pα ^ 2) +
      (Polynomial.C (5 * c) * Polynomial.X ^ 3 + Polynomial.C (2 * c) * Polynomial.X ^ 2 * Pα))
  refine ⟨Q, ?_, fun p r a hrp ↦ ?_⟩
  · have hPα : IsNicePolynomial Pα :=
      isNicePolynomial_add isNicePolynomial_X (isNicePolynomial_C hc)
    have hPφ' : IsNicePolynomial Pφ' := isNicePolynomial_add
      (by simpa using isNice_C_mul_X_pow (a := 3) (by norm_num) 1) (isNicePolynomial_C hc)
    exact isNicePolynomial_mul (isNicePolynomial_C (by positivity)) (isNicePolynomial_add
      (isNicePolynomial_add (isNicePolynomial_mul hPφ' (isNicePolynomial_add (isNicePolynomial_add
        (isNice_C_mul_X_pow (by norm_num) 3) (isNicePolynomial_mul
          (isNice_C_mul_X_pow (by norm_num) 2) hPα))
        (isNicePolynomial_mul isNicePolynomial_X (isNicePolynomial_pow hPα 2))))
        (isNicePolynomial_add (isNicePolynomial_add (isNice_C_mul_X_pow (by norm_num) 4)
          (isNicePolynomial_mul (isNice_C_mul_X_pow (by norm_num) 3) hPα))
          (isNicePolynomial_mul (isNice_C_mul_X_pow (by norm_num) 2) (isNicePolynomial_pow hPα 2))))
      (isNicePolynomial_add (isNice_C_mul_X_pow (by positivity) 3)
        (isNicePolynomial_mul (isNice_C_mul_X_pow (by positivity) 2) hPα)))
  · have hd : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrp)
    set φ : ℂ := greenScalar ξ lam p r / ((‖r - p‖ ^ 2 : ℝ) : ℂ)
    set α : ℂ := 1 + Complex.I * ((c * ‖r - p‖ : ℝ) : ℂ)
    set α' : ℂ := Complex.I * ((c * (inner ℝ a (r - p) / ‖r - p‖) : ℝ) : ℂ)
    set φ' : ℂ := -(3 + Complex.I * ((c * ‖r - p‖ : ℝ) : ℂ)) *
      ((inner ℝ a (r - p) / ‖r - p‖ ^ 2 : ℝ) : ℂ) * φ
    have hφ : ‖φ‖ ≤ (‖ξ‖ / lam) * ‖r - p‖⁻¹ ^ 3 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖greenScalar ξ lam p r‖ / ‖r - p‖ ^ 2
          ≤ ((‖ξ‖ / lam) * ‖r - p‖⁻¹) / ‖r - p‖ ^ 2 :=
            div_le_div_of_nonneg_right (norm_greenScalar_le ξ hlam.le p r) (by positivity)
        _ = (‖ξ‖ / lam) * ‖r - p‖⁻¹ ^ 3 := by field_simp
    have hα : ‖α‖ ≤ 1 + c * ‖r - p‖ := by
      calc ‖α‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * ((c * ‖r - p‖ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = 1 + c * ‖r - p‖ := by
            rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg hc hd.le)]
    have hα' : ‖α'‖ ≤ c * ‖a‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hc, abs_div, abs_of_pos hd]
      calc c * (|inner ℝ a (r - p)| / ‖r - p‖)
          ≤ c * ((‖a‖ * ‖r - p‖) / ‖r - p‖) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (abs_real_inner_le_norm a (r - p)) hd.le) hc
        _ = c * ‖a‖ := by field_simp
    have hφ' : ‖φ'‖ ≤
        (3 + c * ‖r - p‖) * (‖a‖ * ‖r - p‖⁻¹) * ((‖ξ‖ / lam) * ‖r - p‖⁻¹ ^ 3) := by
      rw [norm_mul, norm_mul, norm_neg]
      have h3 : ‖(3 : ℂ) + Complex.I * ((c * ‖r - p‖ : ℝ) : ℂ)‖ ≤ 3 + c * ‖r - p‖ := by
        calc ‖_‖ ≤ ‖(3 : ℂ)‖ + ‖Complex.I * ((c * ‖r - p‖ : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = 3 + c * ‖r - p‖ := by
              rw [Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg hc hd.le)]
      have hin : ‖((inner ℝ a (r - p) / ‖r - p‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖a‖ * ‖r - p‖⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sq]
        calc |inner ℝ a (r - p)| / ‖r - p‖ ^ 2
            ≤ (‖a‖ * ‖r - p‖) / ‖r - p‖ ^ 2 :=
              div_le_div_of_nonneg_right (abs_real_inner_le_norm a (r - p)) (by positivity)
          _ = ‖a‖ * ‖r - p‖⁻¹ := by field_simp
      exact mul_le_mul (mul_le_mul h3 hin (norm_nonneg _) (by positivity)) hφ
        (norm_nonneg _) (by positivity)
    have hX1 := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi1_le p r a)
    have hX2 := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi2_le p r a)
    have hX3 := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi3_le p r a)
    have hX1' := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi1Deriv_le p r a hrp)
    have hX2' := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi2Deriv_le p r a hrp)
    have hX3' := (l2_opNorm_map_ofReal_le _).trans (l2_opNorm_hessianXi3Deriv_le p r a hrp)
    have hM : ‖(hessianXi1 p r a).map Complex.ofReal + α • (hessianXi2 p r a).map Complex.ofReal +
          α ^ 2 • (hessianXi3 p r a).map Complex.ofReal‖ ≤
        (9 + 5 * (1 + c * ‖r - p‖) + (1 + c * ‖r - p‖) ^ 2) * ‖a‖ ^ 2 := by
      have ha2 : ‖α • (hessianXi2 p r a).map Complex.ofReal‖ ≤
          (1 + c * ‖r - p‖) * (5 * ‖a‖ ^ 2) := by
        rw [norm_smul]; exact mul_le_mul hα hX2 (norm_nonneg _) (by positivity)
      have ha3 : ‖α ^ 2 • (hessianXi3 p r a).map Complex.ofReal‖ ≤
          (1 + c * ‖r - p‖) ^ 2 * ‖a‖ ^ 2 := by
        rw [norm_smul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα 2) hX3 (norm_nonneg _) (by positivity)
      linarith [norm_add3_le ((hessianXi1 p r a).map Complex.ofReal)
        (α • (hessianXi2 p r a).map Complex.ofReal) (α ^ 2 • (hessianXi3 p r a).map Complex.ofReal)]
    have hM' : ‖(hessianXi1Deriv p r a).map Complex.ofReal +
          (α' • (hessianXi2 p r a).map Complex.ofReal +
            α • (hessianXi2Deriv p r a).map Complex.ofReal) +
          ((2 * α * α') • (hessianXi3 p r a).map Complex.ofReal +
            α ^ 2 • (hessianXi3Deriv p r a).map Complex.ofReal)‖ ≤
        (36 * ‖r - p‖⁻¹ + 20 * ‖r - p‖⁻¹ * (1 + c * ‖r - p‖) +
          4 * ‖r - p‖⁻¹ * (1 + c * ‖r - p‖) ^ 2 + 5 * c + 2 * c * (1 + c * ‖r - p‖)) *
          ‖a‖ ^ 3 := by
      have hb1 : ‖α' • (hessianXi2 p r a).map Complex.ofReal‖ ≤ (c * ‖a‖) * (5 * ‖a‖ ^ 2) := by
        rw [norm_smul]; exact mul_le_mul hα' hX2 (norm_nonneg _) (by positivity)
      have hb2 : ‖α • (hessianXi2Deriv p r a).map Complex.ofReal‖ ≤
          (1 + c * ‖r - p‖) * (20 * ‖r - p‖⁻¹ * ‖a‖ ^ 3) := by
        rw [norm_smul]; exact mul_le_mul hα hX2' (norm_nonneg _) (by positivity)
      have hb3 : ‖(2 * α * α') • (hessianXi3 p r a).map Complex.ofReal‖ ≤
          (2 * (1 + c * ‖r - p‖) * (c * ‖a‖)) * ‖a‖ ^ 2 := by
        rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat]
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hα (by norm_num)) hα'
          (norm_nonneg _) (by positivity)) hX3 (norm_nonneg _) (by positivity)
      have hb4 : ‖α ^ 2 • (hessianXi3Deriv p r a).map Complex.ofReal‖ ≤
          (1 + c * ‖r - p‖) ^ 2 * (4 * ‖r - p‖⁻¹ * ‖a‖ ^ 3) := by
        rw [norm_smul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα 2) hX3' (norm_nonneg _)
          (by positivity)
      have htri := norm_add3_le ((hessianXi1Deriv p r a).map Complex.ofReal)
        (α' • (hessianXi2 p r a).map Complex.ofReal +
          α • (hessianXi2Deriv p r a).map Complex.ofReal)
        ((2 * α * α') • (hessianXi3 p r a).map Complex.ofReal +
          α ^ 2 • (hessianXi3Deriv p r a).map Complex.ofReal)
      linarith [norm_add_le (α' • (hessianXi2 p r a).map Complex.ofReal)
        (α • (hessianXi2Deriv p r a).map Complex.ofReal),
        norm_add_le ((2 * α * α') • (hessianXi3 p r a).map Complex.ofReal)
          (α ^ 2 • (hessianXi3Deriv p r a).map Complex.ofReal)]
    rw [channelThirdDeriv_def]; change ‖φ' • _ + φ • _‖ ≤ _
    calc ‖φ' • _ + φ • _‖ ≤ ‖φ' • _‖ + ‖φ • _‖ := norm_add_le _ _
      _ ≤ (3 + c * ‖r - p‖) * (‖a‖ * ‖r - p‖⁻¹) * ((‖ξ‖ / lam) * ‖r - p‖⁻¹ ^ 3) *
            ((9 + 5 * (1 + c * ‖r - p‖) + (1 + c * ‖r - p‖) ^ 2) * ‖a‖ ^ 2) +
          ((‖ξ‖ / lam) * ‖r - p‖⁻¹ ^ 3) *
            ((36 * ‖r - p‖⁻¹ + 20 * ‖r - p‖⁻¹ * (1 + c * ‖r - p‖) +
              4 * ‖r - p‖⁻¹ * (1 + c * ‖r - p‖) ^ 2 + 5 * c + 2 * c * (1 + c * ‖r - p‖)) *
              ‖a‖ ^ 3) := by
          rw [norm_smul, norm_smul]
          exact add_le_add (mul_le_mul hφ' hM (norm_nonneg _) (by positivity))
            (mul_le_mul hφ hM' (norm_nonneg _) (by positivity))
      _ = Q.eval (‖r - p‖⁻¹) * ‖a‖ ^ 3 := by
          simp only [Q, Pα, Pφ', Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          field_simp; ring

private def l2OpOfCLM : (Fin 3 → Fin 3 → ℂ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    6 fun x ↦ l2_opNorm_le_of_mulVec (Matrix.of x) (by positivity) fun v ↦ by
      have hrow : ∀ i : Fin 3, ‖∑ j : Fin 3, x i j * v.ofLp j‖ ≤ 3 * ‖x‖ * ‖v‖ := fun i ↦ by
        calc ‖∑ j : Fin 3, x i j * v.ofLp j‖
            ≤ ∑ j : Fin 3, ‖x i j * v.ofLp j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin 3, ‖x‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]
              exact mul_le_mul ((norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i))
                (PiLp.norm_apply_le v j) (norm_nonneg _) (norm_nonneg _)
          _ = 3 * ‖x‖ * ‖v‖ := by simp; ring
      have hsq : ‖(Matrix.of x).toEuclideanLin v‖ ^ 2 ≤ (6 * ‖x‖ * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin 3, ‖((Matrix.of x).toEuclideanLin v).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin 3, (3 * ‖x‖ * ‖v‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
          _ = 27 * (‖x‖ * ‖v‖) ^ 2 := by simp; ring
          _ ≤ (6 * ‖x‖ * ‖v‖) ^ 2 := by nlinarith [sq_nonneg (‖x‖ * ‖v‖)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma hasDerivAt_shift_l2Op {g : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {g' : Matrix (Fin 3) (Fin 3) ℂ} (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ g (t + s) i j) (g' i j) 0) : HasDerivAt g g' t := by
  have hpi : HasDerivAt (fun s (i j : Fin 3) ↦ g (t + s) i j) (fun i j ↦ g' i j) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (h i j).hasFDerivAt using 1
    ext s; simp
  have h0 : HasDerivAt (fun s ↦ g (t + s)) g' 0 := l2OpOfCLM.hasFDerivAt.comp_hasDerivAt 0 hpi
  have hsub : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp : HasDerivAt (fun u : ℝ ↦ g (t + (u - t))) ((1 : ℝ) • g') t :=
    h0.scomp_of_eq t hsub (sub_self t).symm
  simp only [one_smul] at hcomp
  convert hcomp using 1
  ext u; simp [add_sub_cancel]

private lemma contDiffAt_elementChannel_line (ξ : ℂ) (lam : ℝ)
    (p r₀ Δr : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) (ht₀ : r₀ + t₀ • Δr ≠ p) :
    ContDiffAt ℝ (2 + 1 : ℕ) (fun t : ℝ ↦ elementChannel ξ lam p (r₀ + t • Δr)) t₀ := by
  have hcomp : (fun t : ℝ ↦ elementChannel ξ lam p (r₀ + t • Δr)) =
      l2OpOfCLM ∘ (fun t i j ↦ elementChannel ξ lam p (r₀ + t • Δr) i j) := rfl
  rw [hcomp]
  refine l2OpOfCLM.contDiff.contDiffAt.comp t₀
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_)
  set rLine : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ r₀ + t • Δr
  let dSq : ℝ → ℝ := fun t ↦ ∑ k : Fin 3, ((r₀ - p) k + t * Δr k) ^ 2
  have hdSq_eq : ∀ t : ℝ, dSq t = ‖rLine t - p‖ ^ 2 := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [rLine, Real.norm_eq_abs, sq_abs]; ring
  have hdSq_smooth : ContDiff ℝ ⊤ dSq :=
    ContDiff.sum fun k _ ↦ (contDiff_const.add (contDiff_id.mul contDiff_const)).pow 2
  have hdSq_ne : dSq t₀ ≠ 0 := by
    rw [hdSq_eq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht₀))
  have hd_smooth : ContDiffAt ℝ (2 + 1 : ℕ) (fun t ↦ ‖rLine t - p‖) t₀ := by
    have heq : (fun t ↦ ‖rLine t - p‖) = fun t ↦ Real.sqrt (dSq t) := by
      ext t; rw [hdSq_eq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]; exact (hdSq_smooth.contDiffAt.of_le le_top).sqrt hdSq_ne
  have hdC_smooth : ContDiffAt ℝ (2 + 1 : ℕ) (fun t ↦ ((‖rLine t - p‖ : ℝ) : ℂ)) t₀ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t₀ hd_smooth
  have hdC_ne : ((‖rLine t₀ - p‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht₀))
  have hperpR_smooth : ContDiffAt ℝ (2 + 1 : ℕ) (fun t ↦ perpProjector p (rLine t) i j) t₀ := by
    have heq : (fun t ↦ perpProjector p (rLine t) i j) =
        fun t ↦ (if i = j then (1 : ℝ) else 0) -
          (((r₀ - p) i + t * Δr i) * ((r₀ - p) j + t * Δr j)) / dSq t := by
      ext t; rw [perpProjector_apply, hdSq_eq]; simp [rLine, sub_add_eq_add_sub]
    rw [heq]
    exact contDiffAt_const.sub (ContDiffAt.div
      ((contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).mul
        (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)))
      (hdSq_smooth.contDiffAt.of_le le_top) hdSq_ne)
  have hperp_smooth : ContDiffAt ℝ (2 + 1 : ℕ)
      (fun t ↦ ((perpProjector p (rLine t) i j : ℝ) : ℂ)) t₀ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t₀ hperpR_smooth
  have hfun : (fun t ↦ elementChannel ξ lam p (rLine t) i j) =
      fun t ↦ (ξ / (lam : ℂ)) * ((‖rLine t - p‖ : ℝ) : ℂ)⁻¹ *
        Complex.exp (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) *
          ((‖rLine t - p‖ : ℝ) : ℂ)) *
        ((perpProjector p (rLine t) i j : ℝ) : ℂ) := by
    ext t; simp only [elementChannel_apply, greenScalar_def]; ring
  rw [hfun]
  exact ((contDiffAt_const.mul (hdC_smooth.inv hdC_ne)).mul
    (contDiffAt_const.mul hdC_smooth).cexp).mul hperp_smooth

/-- **Proposition 1**: Second-order Taylor expansion with third-order remainder bound for the
elementwise $3 \times 3$ dyadic Green's channel matrix. If the closed line segment between
$\mathbf{r}_0$ and $\mathbf{r}$ avoids $\mathbf{p}$, there exists $\bar{\mathbf{r}}$ on that
segment such that
$\|\mathcal{R}_m(\bar{\mathbf{r}}, \mathbf{r} - \mathbf{r}_0)\| \le
\mathrm{P}(\|\bar{\mathbf{r}} - \mathbf{p}\|^{-1}) \|\mathbf{r} - \mathbf{r}_0\|^3$
for a nice polynomial $\mathrm{P}$ depending only on $|\xi|$ and $\lambda$. -/
theorem channel_taylor_expansion (ξ : ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ P : Polynomial ℝ, IsNicePolynomial P ∧
      ∀ (p r₀ r : EuclideanSpace ℝ (Fin 3)),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, r₀ + t • (r - r₀) ≠ p) →
        ∃ rBar ∈ segment ℝ r₀ r,
          ‖channelRemainder ξ lam p r₀ r‖ ≤ P.eval (‖rBar - p‖⁻¹) * ‖r - r₀‖ ^ 3 := by
  obtain ⟨Q, hQ, hQ_bound⟩ := l2_opNorm_channelThirdDeriv_le ξ hlam
  refine ⟨(1 / 6 : ℝ) • Q, isNicePolynomial_smul (by norm_num) hQ, fun p r₀ r hseg ↦ ?_⟩
  set Δr : EuclideanSpace ℝ (Fin 3) := r - r₀
  let g : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun t ↦ elementChannel ξ lam p (r₀ + t • Δr)
  have hg_smooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (2 + 1 : ℕ) g (0 + t • (1 : ℝ)) :=
    fun t ht ↦ by simpa using contDiffAt_elementChannel_line ξ lam p r₀ Δr t (hseg t ht)
  have hopen : IsOpen {t : ℝ | r₀ + t • Δr ≠ p} :=
    isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hg1 : ∀ t, r₀ + t • Δr ≠ p →
      HasDerivAt g (channelGradient ξ lam p (r₀ + t • Δr) Δr) t := fun t ht ↦
    hasDerivAt_shift_l2Op t fun i j ↦ by
      simpa [g, add_smul, add_assoc] using entry_hasDerivAt_of_pi
        (hasDerivAt_elementChannel_line ξ lam p (r₀ + t • Δr) Δr ht) i j
  have hg2 : ∀ t, r₀ + t • Δr ≠ p →
      HasDerivAt (fun u ↦ channelGradient ξ lam p (r₀ + u • Δr) Δr)
        ((2 : ℂ) • channelHessian ξ lam p (r₀ + t • Δr) Δr) t := fun t ht ↦
    hasDerivAt_shift_l2Op t fun i j ↦ by
      simpa [add_smul, add_assoc] using entry_hasDerivAt_of_pi
        (hasDerivAt_channelGradient_line ξ lam p (r₀ + t • Δr) Δr ht) i j
  have hg3 : ∀ t, r₀ + t • Δr ≠ p →
      HasDerivAt (fun u ↦ (2 : ℂ) • channelHessian ξ lam p (r₀ + u • Δr) Δr)
        (channelThirdDeriv ξ lam p (r₀ + t • Δr) Δr) t := fun t ht ↦
    hasDerivAt_shift_l2Op t fun i j ↦ by
      simpa [add_smul, add_assoc] using entry_hasDerivAt_of_pi
        (hasDerivAt_channelSecondDeriv_line ξ lam p (r₀ + t • Δr) Δr ht) i j
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      deriv g t = channelGradient ξ lam p (r₀ + t • Δr) Δr :=
    fun t ht ↦ (hg1 t (hseg t ht)).deriv
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      deriv (deriv g) t = (2 : ℂ) • channelHessian ξ lam p (r₀ + t • Δr) Δr := fun t ht ↦
    ((hg2 t (hseg t ht)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds (hseg t ht))
        fun u hu ↦ (hg1 u hu).deriv)).deriv
  have hderiv3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      deriv (deriv (deriv g)) t = channelThirdDeriv ξ lam p (r₀ + t • Δr) Δr := fun t ht ↦
    ((hg3 t (hseg t ht)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds (hseg t ht)) fun u hu ↦
        ((hg2 u hu).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hu)
          fun v hv ↦ (hg1 v hv).deriv)).deriv)).deriv
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv hg_smooth
  have hrem_eq : channelRemainder ξ lam p r₀ r =
      (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 • channelThirdDeriv ξ lam p (r₀ + t • Δr) Δr := by
    have hg0 : g 0 = elementChannel ξ lam p r₀ := by simp [g]
    have hg1_val : g 1 = elementChannel ξ lam p r := by simp [g, Δr]
    have hd1_0 : deriv g 0 = channelGradient ξ lam p r₀ Δr := by
      simpa using hderiv1 0 (Set.left_mem_Icc.mpr zero_le_one)
    have hd2_0 : iteratedDeriv 2 g 0 = (2 : ℂ) • channelHessian ξ lam p r₀ Δr := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa using hderiv2 0 (Set.left_mem_Icc.mpr zero_le_one)
    have hhalf2 : (2 : ℝ)⁻¹ • ((2 : ℂ) • channelHessian ξ lam p r₀ Δr) =
        channelHessian ξ lam p r₀ Δr := by rw [← Complex.coe_smul, smul_smul]; norm_num
    have hint_eq : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedDeriv 3 g t =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • channelThirdDeriv ξ lam p (r₀ + t • Δr) Δr := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hderiv3 t ht]
    simp only [zero_add, smul_eq_mul, mul_one, ← iteratedDeriv_eq_iteratedFDeriv,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, iteratedDeriv_zero, Nat.factorial_one, iteratedDeriv_one,
      Nat.factorial_two, Nat.cast_ofNat] at htaylor
    rw [channelRemainder_def, ← hg1_val, htaylor, hg0, hd1_0, hd2_0, hhalf2, hint_eq, one_div]
    abel
  obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    (show ContinuousOn (fun t : ℝ ↦ ‖(r₀ + t • Δr) - p‖) (Set.Icc 0 1) by fun_prop)
  refine ⟨r₀ + t₀ • Δr, ⟨1 - t₀, t₀, sub_nonneg.mpr ht₀.2, ht₀.1, sub_add_cancel 1 t₀, ?_⟩, ?_⟩
  · ext i; simp [Δr]; ring
  · set M : ℝ := Q.eval (‖(r₀ + t₀ • Δr) - p‖⁻¹) * ‖Δr‖ ^ 3
    have hint_bound : ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 • channelThirdDeriv ξ lam p (r₀ + t • Δr) Δr‖ ≤ (1 / 3 : ℝ) * M := by
      have hnorm_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          ‖(1 - t) ^ 2 • channelThirdDeriv ξ lam p (r₀ + t • Δr) Δr‖ ≤ (1 - t) ^ 2 * M := by
        intro t ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hinv_le : ‖(r₀ + t • Δr) - p‖⁻¹ ≤ ‖(r₀ + t₀ • Δr) - p‖⁻¹ :=
          inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hseg t₀ ht₀))) (ht₀_min ht_icc)
        calc ‖channelThirdDeriv ξ lam p (r₀ + t • Δr) Δr‖
            ≤ Q.eval (‖(r₀ + t • Δr) - p‖⁻¹) * ‖Δr‖ ^ 3 :=
              hQ_bound p (r₀ + t • Δr) Δr (hseg t ht_icc)
          _ ≤ Q.eval (‖(r₀ + t₀ • Δr) - p‖⁻¹) * ‖Δr‖ ^ 3 :=
              mul_le_mul_of_nonneg_right
                (eval_mono_of_isNicePolynomial hQ (by positivity) hinv_le) (by positivity)
      have hcont1 : Continuous (fun t : ℝ ↦ (1 - t) ^ 2 * M) := by fun_prop
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
        zero_le_one (Filter.Eventually.of_forall hnorm_le) (hcont1.intervalIntegrable 0 1)
      have hftc : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = (1 / 3 : ℝ) := by
        have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 3 / 3) ((1 - x) ^ 2) x := fun x _ ↦ by
          have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
            (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
          exact ((hd1.pow 3).neg.div_const 3).congr_deriv (by norm_num)
        have hcont0 : Continuous (fun t : ℝ ↦ (1 - t) ^ 2) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont0.intervalIntegrable 0 1)]
        norm_num
      simpa [intervalIntegral.integral_mul_const, hftc] using h1
    rw [hrem_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ 2 • channelThirdDeriv ξ lam p (r₀ + t • Δr) Δr‖
        ≤ (1 / 2 : ℝ) * ((1 / 3 : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hint_bound (by norm_num)
      _ = ((1 / 6 : ℝ) • Q).eval (‖(r₀ + t₀ • Δr) - p‖⁻¹) * ‖r - r₀‖ ^ 3 := by
          simp only [M, Δr, ← Polynomial.C_mul', Polynomial.eval_mul, Polynomial.eval_C]; ring

/-- Uniform $z_{\min}^{-1}$ specialization of Proposition 1 when both $\mathbf{r}_0$ and
$\mathbf{r}$ lie in the half-space $z \ge z_{\min} > 0$ and the transmitter lies on $z = 0$. -/
theorem channel_taylor_expansion_zMin (ξ : ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ P : Polynomial ℝ, IsNicePolynomial P ∧
      ∀ {zMin : ℝ}, 0 < zMin →
      ∀ (p r₀ r : EuclideanSpace ℝ (Fin 3)),
        p 2 = 0 → zMin ≤ r₀ 2 → zMin ≤ r 2 →
        ‖channelRemainder ξ lam p r₀ r‖ ≤ P.eval zMin⁻¹ * ‖r - r₀‖ ^ 3 := by
  obtain ⟨P, hP, hP_bound⟩ := channel_taylor_expansion ξ hlam
  refine ⟨P, hP, fun {zMin} hzMin p r₀ r hp hr₀ hr ↦ ?_⟩
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, r₀ + t • (r - r₀) ≠ p := by
    intro t ht heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h2
    nlinarith [ht.1, ht.2]
  obtain ⟨rBar, ⟨a, b, ha, hb, hab, rfl⟩, hrBar_bound⟩ := hP_bound p r₀ r hseg
  have hnorm_bar : zMin ≤ ‖(a • r₀ + b • r) - p‖ := by
    calc zMin ≤ (a • r₀ + b • r) 2 - p 2 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      _ ≤ |(a • r₀ + b • r - p) (2 : Fin 3)| := by
          simpa using le_abs_self ((a • r₀ + b • r) 2 - p 2)
      _ ≤ ‖(a • r₀ + b • r) - p‖ := PiLp.norm_apply_le ((a • r₀ + b • r) - p) (2 : Fin 3)
  calc ‖channelRemainder ξ lam p r₀ r‖
      ≤ P.eval (‖(a • r₀ + b • r) - p‖⁻¹) * ‖r - r₀‖ ^ 3 := hrBar_bound
    _ ≤ P.eval zMin⁻¹ * ‖r - r₀‖ ^ 3 :=
        mul_le_mul_of_nonneg_right (eval_mono_of_isNicePolynomial hP (by positivity)
          (inv_anti₀ hzMin hnorm_bar)) (by positivity)

private lemma hessianXi_smul (p r₀ a : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    hessianXi1 p r₀ (s • a) = (s ^ 2) • hessianXi1 p r₀ a ∧
    hessianXi2 p r₀ (s • a) = (s ^ 2) • hessianXi2 p r₀ a ∧
    hessianXi3 p r₀ (s • a) = (s ^ 2) • hessianXi3 p r₀ a := by
  have hD : Matrix.vecMulVec (WithLp.ofLp (s • a)) (WithLp.ofLp (s • a)) =
      (s ^ 2) • Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp a) := by
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hq : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      dotProduct (WithLp.ofLp (s • a)) (M *ᵥ WithLp.ofLp (s • a)) =
        s ^ 2 * dotProduct (WithLp.ofLp a) (M *ᵥ WithLp.ofLp a) := fun M ↦ by
    simp only [dotProduct, Matrix.mulVec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hessianXi1_def, hessianXi1_def, hD, hq, hq]; ext i j; simp; ring
  · rw [hessianXi2_def, hessianXi2_def, hD, hq]; ext i j; simp; ring
  · rw [hessianXi3_def, hessianXi3_def, hq]; ext i j; simp; ring

/-- Formal erratum witness for the omitted $\frac{1}{2}$ factor in the printed Hessian formula:
for $\xi = 1$, $\lambda = 1$, $\mathbf{p} = \mathbf{0}$, $\mathbf{r}_0 = (0, 0, 1)$, and
$\mathbf{r}(t) = (t, 0, 1)$, the unhalved Taylor remainder fails any cubic bound
$K \|\mathbf{r}(t) - \mathbf{r}_0\|^3$ as $t \to 0^+$. -/
theorem exists_channelHessianUnhalved_taylor_counterexample :
    let ξ : ℂ := 1
    let lam : ℝ := 1
    let p : EuclideanSpace ℝ (Fin 3) := 0
    let r₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    ∀ K : ℝ, ∃ r : EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, r₀ + t • (r - r₀) ≠ p) ∧
      ‖elementChannel ξ lam p r -
        (elementChannel ξ lam p r₀ + channelGradient ξ lam p r₀ (r - r₀) +
          channelHessianUnhalved ξ lam p r₀ (r - r₀))‖ > K * ‖r - r₀‖ ^ 3 := by
  intro ξ lam p r₀ K
  obtain ⟨P, hP, hP_bound⟩ := channel_taylor_expansion ξ zero_lt_one
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_three]
  have hr₀_norm : ‖r₀ - p‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [r₀, p, Fin.sum_univ_three]
  have hH00 : (3 / 2 : ℝ) ≤ ‖channelHessian ξ lam p r₀ e₀ 0 0‖ := by
    have hP0 : radialProjector p r₀ = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]] := by
      ext i j; simp only [radialProjector_apply, hr₀_norm, one_pow, div_one, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [r₀, p]
    have hPp0 : perpProjector p r₀ = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
      ext i j; simp only [perpProjector_def, hP0, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> norm_num
    have hxi1 : hessianXi1 p r₀ e₀ 0 0 = -2 := by
      rw [hessianXi1_def, hP0, hPp0]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul, e₀]
      norm_num
    have hxi2 : hessianXi2 p r₀ e₀ 0 0 = -1 := by
      rw [hessianXi2_def, hP0, hPp0]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
        smul_eq_mul, e₀]
      norm_num
    have hxi3 : hessianXi3 p r₀ e₀ 0 0 = 0 := by
      rw [hessianXi3_def, hP0, hPp0]
      simp only [Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
        smul_eq_mul, e₀]
      norm_num
    have hgreen : greenScalar ξ lam p r₀ = 1 := by
      have hexp : Complex.exp (-Complex.I * ((2 * Real.pi / 1 * 1 : ℝ) : ℂ)) = 1 := by
        have harg : -Complex.I * ((2 * Real.pi / 1 * 1 : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      simpa [ξ, lam, greenScalar_def, hr₀_norm] using hexp
    have hval : channelHessian ξ lam p r₀ e₀ 0 0 =
        (-(3 / 2 : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I := by
      rw [channelHessian_apply, hgreen, hr₀_norm, hxi1, hxi2, hxi3]; push_cast; simp [lam]; ring
    rw [hval]
    exact (by simp; norm_num : (3 / 2 : ℝ) ≤
      |((-(3 / 2 : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I).re|).trans (Complex.abs_re_le_norm _)
  have hH_norm : (3 / 2 : ℝ) ≤ ‖channelHessian ξ lam p r₀ e₀‖ :=
    hH00.trans (Matrix.norm_apply_le_l2_opNorm (channelHessian ξ lam p r₀ e₀) 0 0)
  have hH_scale : ∀ s : ℝ, channelHessian ξ lam p r₀ (s • e₀) =
      (s ^ 2 : ℝ) • channelHessian ξ lam p r₀ e₀ := fun s ↦ by
    ext i j
    simp only [channelHessian_apply, (hessianXi_smul p r₀ e₀ s).1,
      (hessianXi_smul p r₀ e₀ s).2.1, (hessianXi_smul p r₀ e₀ s).2.2,
      Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  set C : ℝ := P.eval 1
  have hC_nonneg : 0 ≤ C := eval_nonneg_of_isNicePolynomial hP zero_le_one
  set B : ℝ := max K 0 + C + 1
  have hB_pos : 0 < B := by positivity
  set s : ℝ := min (1 / 2 : ℝ) (1 / B)
  have hs_pos : 0 < s := lt_min (by norm_num) (one_div_pos.mpr hB_pos)
  refine ⟨r₀ + s • e₀, fun t _ heq ↦ ?_, ?_⟩
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq; simp [r₀, e₀, p] at h2
  · have hdiff_eq : r₀ + s • e₀ - r₀ = s • e₀ := add_sub_cancel_left r₀ (s • e₀)
    have hnorm_diff : ‖r₀ + s • e₀ - r₀‖ = s := by
      rw [hdiff_eq, norm_smul, he₀_norm, Real.norm_of_nonneg hs_pos.le, mul_one]
    have hseg_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, r₀ + t • (r₀ + s • e₀ - r₀) ≠ p := fun t _ heq ↦ by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq; simp [r₀, e₀, p] at h2
    obtain ⟨rBar, ⟨a, b, _, _, hab, rfl⟩, hrBar_bound⟩ := hP_bound p r₀ (r₀ + s • e₀) hseg_s
    have hbar_ge : 1 ≤ ‖(a • r₀ + b • (r₀ + s • e₀)) - p‖ := by
      calc (1 : ℝ) = (a • r₀ + b • (r₀ + s • e₀)) 2 - p 2 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hr02 : r₀ 2 = 1 := rfl
            have he02 : e₀ 2 = 0 := rfl
            have hp2 : p 2 = 0 := rfl
            rw [hr02, he02, hp2]; linarith
        _ ≤ |(a • r₀ + b • (r₀ + s • e₀) - p) (2 : Fin 3)| := by
            simpa using le_abs_self ((a • r₀ + b • (r₀ + s • e₀)) 2 - p 2)
        _ ≤ ‖(a • r₀ + b • (r₀ + s • e₀)) - p‖ :=
            PiLp.norm_apply_le ((a • r₀ + b • (r₀ + s • e₀)) - p) (2 : Fin 3)
    have hrem_bound : ‖channelRemainder ξ lam p r₀ (r₀ + s • e₀)‖ ≤ C * s ^ 3 := by
      calc ‖channelRemainder ξ lam p r₀ (r₀ + s • e₀)‖
          ≤ P.eval (‖(a • r₀ + b • (r₀ + s • e₀)) - p‖⁻¹) * ‖r₀ + s • e₀ - r₀‖ ^ 3 :=
            hrBar_bound
        _ ≤ P.eval 1 * s ^ 3 := by
            rw [hnorm_diff]
            exact mul_le_mul_of_nonneg_right (eval_mono_of_isNicePolynomial hP (by positivity)
              (inv_le_one_of_one_le₀ hbar_ge)) (by positivity)
    have hunhalved_eq : elementChannel ξ lam p (r₀ + s • e₀) -
          (elementChannel ξ lam p r₀ + channelGradient ξ lam p r₀ (r₀ + s • e₀ - r₀) +
            channelHessianUnhalved ξ lam p r₀ (r₀ + s • e₀ - r₀)) =
        channelRemainder ξ lam p r₀ (r₀ + s • e₀) -
          channelHessian ξ lam p r₀ (r₀ + s • e₀ - r₀) := by
      rw [channelRemainder_def, channelHessianUnhalved_def]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hhess_norm : (3 / 2 : ℝ) * s ^ 2 ≤
        ‖channelHessian ξ lam p r₀ (r₀ + s • e₀ - r₀)‖ := by
      rw [hdiff_eq, hH_scale, norm_smul, Real.norm_of_nonneg (sq_nonneg s)]
      calc (3 / 2 : ℝ) * s ^ 2 = s ^ 2 * (3 / 2 : ℝ) := by ring
        _ ≤ s ^ 2 * ‖channelHessian ξ lam p r₀ e₀‖ :=
            mul_le_mul_of_nonneg_left hH_norm (sq_nonneg s)
    have hrev : ‖channelHessian ξ lam p r₀ (r₀ + s • e₀ - r₀)‖ -
          ‖channelRemainder ξ lam p r₀ (r₀ + s • e₀)‖ ≤
        ‖channelRemainder ξ lam p r₀ (r₀ + s • e₀) -
          channelHessian ξ lam p r₀ (r₀ + s • e₀ - r₀)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hBs : B * s ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le).trans_eq
        (mul_one_div_cancel hB_pos.ne')
    have hlt : (K + C) * s ^ 3 < (3 / 2 : ℝ) * s ^ 2 := by
      have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
      calc (K + C) * s ^ 3
          ≤ (max K 0 + C) * s ^ 3 :=
            mul_le_mul_of_nonneg_right (add_le_add_left (le_max_left K 0) C) hs3_pos.le
        _ < (max K 0 + C + 1) * s ^ 3 := by nlinarith
        _ = (B * s) * s ^ 2 := by simp [B]; ring
        _ ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right hBs (sq_nonneg s)
        _ < (3 / 2 : ℝ) * s ^ 2 := by nlinarith [sq_pos_of_pos hs_pos]
    rw [hunhalved_eq, hnorm_diff]; linarith

end Papers.arxiv_2502_07318
