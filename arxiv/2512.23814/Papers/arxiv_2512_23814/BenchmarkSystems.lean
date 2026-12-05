module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Filip Bělík, Yanlai Chen, Akil Narayan, "Greedy Rational
Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems",
arXiv:2512.23814 (v1), https://arxiv.org/abs/2512.23814. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2512_23814/README.md. -/

public import PaperLib.Analysis.FractionalCalculus.Substantial
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2512_23814.ErrorEstimator
public import Papers.arxiv_2512_23814.LtiFrequencyDomain

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Parametric PDE and LTI Benchmark Systems and Time-Fractional Heat Operator

Full-order benchmark discretizations, parameter-affine decompositions, spectral and numerical-range
coercivity bounds, reduced-basis error certifications, and fractional-order frequency-domain
analysis for Filip Bělík, Yanlai Chen, and Akil Narayan, *Greedy Rational Approximation for
Frequency-Domain Model Reduction of Parametric LTI Systems* (`arXiv:2512.23814v1`, Section 4):

1. **Centered 2D finite-difference discretization on $\Omega = (-1, 1)^2$**: interior grid nodes
   `LTI.fdInteriorNode`, negative second-derivative matrix `LTI.fdNegSecondDeriv1D` with
   ground-state bound $\mathrm{Re}\langle v, L_m v \rangle \ge 2 \|v\|_2^2$, 2D Laplacian
   `LTI.fdLaplacian2D`, exterior-circle input `LTI.fdExteriorCircleInput`, and uniform-average
   output `LTI.fdAverageOutput`.
2. **Symmetric parabolic benchmark** (`LTI.symmetricParabolicA`): 3-term affine decomposition,
   Hermiticity, and uniform coercivity $\mathrm{Re}(z) \le -\frac{1}{5}$ and sectoriality $(0, 0)$
   over $[0.1, 4] \times [0, 2]$.
3. **Parameterized Penzl benchmark** (`LTI.penzlA`, `LTI.penzlB`, `LTI.penzlC`, `LTI.penzlA1006`,
   `LTI.penzlB1006`, `LTI.penzlC1006`): 4-term affine decomposition, non-Hermiticity, uniform bound
   $\mathrm{Re}(z) \le -1$, sectoriality $(420, 0)$ on $[-20, 20]^3$, resonant minimum singular
   value $\sigma_{\min}(i\omega I - A(p)) = 1$ at $\omega \in \{100 + p_1, 200 + p_2, 400 + p_3\}$,
   and 1006-dimensional ROM error-estimator and $L^2(0, \infty)$ trajectory guarantees.
4. **Vanishing diffusion benchmark** (`LTI.vanishingDiffusionA`): 3-term affine decomposition,
   strict nodewise diffusivity $1 + p_k x_i > \frac{1}{100}$ on $[-0.99, 0.99]^2$, strict
   dissipativity at $p = 0$, and diagonal-similarity Hurwitz stability across $[-0.99, 0.99]^2$.
5. **Time-fractional heat equation** (`LTI.oneSidedLaplace_caputoDeriv_of_zero`,
   `LTI.tendsto_caputoDeriv_id_nhdsWithin_one`, `LTI.unnormalizedCaputoIntegral`,
   `LTI.erratum_caputo_prefactor_counterexample`, `LTI.cpow_I_mul_ofReal`,
   `LTI.fractionalFreqMatrix`, `LTI.four_le_minSingularValue_fractionalHeat2D`): Caputo Laplace
   identity, $\alpha \to 1^-$ limit consistency, imaginary-axis power decomposition, 3-term real
   parameter-affine fractional pencil, and singular-value lower bounds.

## Main declarations

* `LTI.fdInteriorNode`, `LTI.fdInteriorNode_mem_Ioo`, `LTI.fdNegSecondDeriv1D`,
  `LTI.two_mul_norm_sq_le_re_inner_fdNegSecondDeriv1D`, `LTI.fdLaplacian2D`,
  `LTI.re_le_neg_four_of_mem_numericalRange_fdLaplacian2D`, `LTI.fdExteriorCircleInput`,
  `LTI.fdAverageOutput`.
* `LTI.symmetricParabolicA`, `LTI.symmetricParabolicParamSet`,
  `LTI.symmetricParabolicA_eq_affineParametricMatrix`, `LTI.isHermitian_symmetricParabolicA`,
  `LTI.re_le_neg_one_fifth_symmetricParabolicA`,
  `LTI.isParametricStrictlyDissipative_symmetricParabolicA`,
  `LTI.isParametricHurwitz_symmetricParabolicA`, `LTI.isSectorialMatrix_symmetricParabolicA`.
* `LTI.penzlA`, `LTI.penzlB`, `LTI.penzlC`, `LTI.penzlA1006`, `LTI.penzlB1006`, `LTI.penzlC1006`,
  `LTI.penzlA_eq_affineParametricMatrix`, `LTI.not_isHermitian_penzlA`,
  `LTI.re_le_neg_one_of_mem_numericalRange_penzlA`, `LTI.isSectorialMatrix_penzlA`,
  `LTI.minSingularValue_penzlA_eq_one_of_resonant`, `LTI.penzl1006_rom_and_estimator_guarantees`.
* `LTI.vanishingDiffusionA`, `LTI.vanishingDiffusionParamSet`,
  `LTI.vanishingDiffusionA_eq_affineParametricMatrix`,
  `LTI.one_div_100_lt_vanishingDiffusionCoeff`, `LTI.re_le_neg_four_vanishingDiffusionA_zero`,
  `LTI.isParametricHurwitz_vanishingDiffusionA`.
* `LTI.oneSidedLaplace_caputoDeriv_of_zero`, `LTI.tendsto_caputoDeriv_id_nhdsWithin_one`,
  `LTI.unnormalizedCaputoIntegral`, `LTI.unnormalizedCaputoIntegral_eq_mul_caputoDeriv`,
  `LTI.erratum_caputo_prefactor_counterexample`, `LTI.cpow_I_mul_ofReal`,
  `LTI.fractionalFreqMatrix`, `LTI.fractionalFreqMatrix_eq_affineParametricMatrix`,
  `LTI.add_le_minSingularValue_fractionalFreqMatrix`,
  `LTI.four_le_minSingularValue_fractionalHeat2D`.

## Source correspondence

Corresponds to `contents.tex` (`arXiv:2512.23814v1`):
* Section 4.1.1 (lines 450–454): `LTI.fdInteriorNode`, `LTI.fdInteriorNode_mem_Ioo`,
  `LTI.fdNegSecondDeriv1D`, `LTI.two_mul_norm_sq_le_re_inner_fdNegSecondDeriv1D`,
  `LTI.fdLaplacian2D`, `LTI.fdExteriorCircleInput`, `LTI.fdAverageOutput`.
* Section 4.2 (`\label{ssec:symmetric}`, lines 480–501): `LTI.symmetricParabolicA`,
  `LTI.symmetricParabolicA_eq_affineParametricMatrix`, `LTI.isHermitian_symmetricParabolicA`,
  `LTI.re_le_neg_one_fifth_symmetricParabolicA`, `LTI.isSectorialMatrix_symmetricParabolicA`.
* Section 4.3 (`\label{ssec:ppenzl}`, lines 503–543): `LTI.penzlA`, `LTI.penzlB`, `LTI.penzlC`,
  `LTI.penzlA1006`, `LTI.penzlB1006`, `LTI.penzlC1006`, `LTI.penzlA_eq_affineParametricMatrix`,
  `LTI.not_isHermitian_penzlA`, `LTI.re_le_neg_one_of_mem_numericalRange_penzlA`,
  `LTI.isSectorialMatrix_penzlA`, `LTI.minSingularValue_penzlA_eq_one_of_resonant`,
  `LTI.penzl1006_rom_and_estimator_guarantees`.
* Section 4.4 (`\label{ssec:vandiff}`, lines 545–569): `LTI.vanishingDiffusionA`,
  `LTI.vanishingDiffusionA_eq_affineParametricMatrix`,
  `LTI.one_div_100_lt_vanishingDiffusionCoeff`, `LTI.re_le_neg_four_vanishingDiffusionA_zero`,
  `LTI.isParametricHurwitz_vanishingDiffusionA`.
* Section 4.5 (`\label{ssec:fracpde}`, lines 571–605): `LTI.oneSidedLaplace_caputoDeriv_of_zero`,
  `LTI.tendsto_caputoDeriv_id_nhdsWithin_one`, `LTI.unnormalizedCaputoIntegral`,
  `LTI.erratum_caputo_prefactor_counterexample`, `LTI.cpow_I_mul_ofReal`,
  `LTI.fractionalFreqMatrix`, `LTI.fractionalFreqMatrix_eq_affineParametricMatrix`,
  `LTI.add_le_minSingularValue_fractionalFreqMatrix`,
  `LTI.four_le_minSingularValue_fractionalHeat2D`.

## Formalization Notes

* In Section 4.5 (`contents.tex` line 582, `arXiv:2512.23814v1`), the displayed Caputo-type
  fractional derivative uses prefactor $\frac{1}{1 - \alpha}$ rather than $\frac{1}{\Gamma(1 -
  \alpha)}$, while line 584 uses $\mathcal{L}[u_t^\alpha](s) = s^\alpha U(s)$ for $u(0) = 0$.
  `LTI.oneSidedLaplace_caputoDeriv_of_zero` proves $\mathcal{L}[{}^C D_{0^+}^\alpha u](s) =
  s^\alpha \mathcal{L}[u](s)$ for `MeasureTheory.caputoDeriv`, whereas
  `LTI.erratum_caputo_prefactor_counterexample` shows on $u(t) = 1 - e^{-t}$ at $\alpha =
  \frac{1}{2}$ and $s = 1$ that `LTI.unnormalizedCaputoIntegral` has Laplace transform $\sqrt{\pi}
  \neq \frac{1}{2} = 1^{1/2} \mathcal{L}[u](1)$.
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped Kronecker Matrix Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2512_23814

namespace LTI

/-! ### 1. Centered 2D Finite-Difference Discretization on $\Omega = (-1, 1)^2$ -/

/-- Interior grid node $x_i = -1 + (i + 1) \frac{2}{m + 1}$ on $(-1, 1)$. -/
def fdInteriorNode (m : ℕ) (i : Fin m) : ℝ := -1 + ((i.1 : ℝ) + 1) * (2 / ((m : ℝ) + 1))
theorem fdInteriorNode_def (m : ℕ) (i : Fin m) :
    fdInteriorNode m i = -1 + ((i.1 : ℝ) + 1) * (2 / ((m : ℝ) + 1)) := by rfl
/-- Every interior finite-difference node `fdInteriorNode m i` lies strictly inside $(-1, 1)$. -/
theorem fdInteriorNode_mem_Ioo (m : ℕ) (i : Fin m) : fdInteriorNode m i ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [fdInteriorNode_def, Set.mem_Ioo]
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have hi_pos : 0 < ((i.1 : ℝ) + 1) * (2 / ((m : ℝ) + 1)) := by positivity
  have hi_lt : (i.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  have hmul_lt : ((i.1 : ℝ) + 1) * (2 / ((m : ℝ) + 1)) < 2 :=
    (mul_lt_mul_of_pos_right hi_lt (div_pos zero_lt_two hden)).trans_eq (mul_div_cancel₀ 2 hden.ne')
  exact ⟨by linarith, by linarith⟩
/-- Every interior node `fdInteriorNode m i` has absolute value strictly less than `1`. -/
theorem abs_fdInteriorNode_lt_one (m : ℕ) (i : Fin m) : |fdInteriorNode m i| < 1 :=
  abs_lt.mpr (fdInteriorNode_mem_Ioo m i)
/-- Centered 1D negative second-derivative Dirichlet matrix on $(-1, 1)$ with step $2/(m+1)$. -/
def fdNegSecondDeriv1D (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.dirichletLaplacian1D m (2 / ((m : ℝ) + 1))
theorem fdNegSecondDeriv1D_def (m : ℕ) :
    fdNegSecondDeriv1D m = Matrix.dirichletLaplacian1D m (2 / ((m : ℝ) + 1)) := by rfl
@[simp, grind =] theorem fdNegSecondDeriv1D_apply (m : ℕ) (i j : Fin m) :
    fdNegSecondDeriv1D m i j = Matrix.dirichletLaplacian1D m (2 / ((m : ℝ) + 1)) i j := by rfl
/-- `LTI.fdNegSecondDeriv1D m` is symmetric for every `m : ℕ`. -/
theorem isSymm_fdNegSecondDeriv1D (m : ℕ) : (fdNegSecondDeriv1D m).IsSymm := by
  rw [fdNegSecondDeriv1D_def]; exact Matrix.isSymm_dirichletLaplacian1D m _
/-- `LTI.fdNegSecondDeriv1D m` is symmetric positive definite for every `m : ℕ`. -/
theorem posDef_fdNegSecondDeriv1D (m : ℕ) : (fdNegSecondDeriv1D m).PosDef := by
  rw [fdNegSecondDeriv1D_def]
  exact Matrix.posDef_dirichletLaplacian1D m (div_ne_zero two_ne_zero (by positivity))
private lemma isHermitian_map_ofReal {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofReal).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal, hM.apply j i]
private lemma inner_toEuclideanLin_eq_star_dotProduct {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (M : Matrix κ ι ℂ) (x : EuclideanSpace ℂ κ) (y : EuclideanSpace ℂ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
    dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma two_le_fdNegSecondDeriv1D_eig (m : ℕ) (k : Fin m) :
    2 ≤ (1 / (2 / ((m : ℝ) + 1)) ^ 2) * Matrix.poissonTridiagEig m k := by
  have hm1 : 1 ≤ m := by have := k.isLt; omega
  have hD_ge : (2 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm1
  have hD_pos : 0 < (m : ℝ) + 1 := by positivity
  let t : ℝ := 2 / ((m : ℝ) + 1)
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := 0) (y := Real.pi / 4)
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    (sub_nonneg.mpr ((div_le_one hD_pos).mpr hD_ge)) (div_nonneg zero_le_two hD_pos.le) (by ring)
  simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add, Real.sin_pi_div_four] at hconc
  have harg0 : t * (Real.pi / 4) = Real.pi / (2 * ((m : ℝ) + 1)) := by
    dsimp only [t]; field_simp; ring
  have hsec : Real.sqrt 2 / ((m : ℝ) + 1) ≤ Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) := by
    rw [← harg0]; exact (le_of_eq (by ring)).trans hconc
  let θk : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))
  have hθ_le : Real.pi / (2 * ((m : ℝ) + 1)) ≤ θk := div_le_div_of_nonneg_right
    (by nlinarith [Real.pi_pos, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]) (by positivity)
  have hθk_le_half : θk ≤ Real.pi / 2 := by
    dsimp only [θk]; rw [div_le_div_iff₀ (by positivity) two_pos]
    have hk_le : (k.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast le_of_lt (Nat.succ_lt_succ k.isLt)
    nlinarith [Real.pi_pos]
  have hsin_ge : Real.sqrt 2 / ((m : ℝ) + 1) ≤ Real.sin θk := hsec.trans <|
    Real.sin_le_sin_of_le_of_le_pi_div_two
      ((by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0).trans (by positivity)) hθk_le_half hθ_le
  have hmul_ge : Real.sqrt 2 ≤ ((m : ℝ) + 1) * Real.sin θk := by
    have h1 := mul_le_mul_of_nonneg_left hsin_ge hD_pos.le; rwa [mul_div_cancel₀ _ hD_pos.ne'] at h1
  have hsq : 2 ≤ (((m : ℝ) + 1) * Real.sin θk) ^ 2 :=
    (Real.sq_sqrt zero_le_two).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg 2) hmul_ge 2)
  rw [Matrix.poissonTridiagEig_def]; refine hsq.trans_eq ?_; dsimp only [θk]
  field_simp [hD_pos.ne']; ring
/-- **Universal ground-state spectral lower bound for `LTI.fdNegSecondDeriv1D`**:
$2 \|v\|_2^2 \le \mathrm{Re}\langle v, L_m v \rangle_{\mathbb{C}}$ for all `m : ℕ` and `v`. -/
theorem two_mul_norm_sq_le_re_inner_fdNegSecondDeriv1D (m : ℕ) (v : EuclideanSpace ℂ (Fin m)) :
    2 * ‖v‖ ^ 2 ≤ (⟪v, ((fdNegSecondDeriv1D m).map Complex.ofReal).toEuclideanLin v⟫_ℂ).re := by
  let h : ℝ := 2 / ((m : ℝ) + 1)
  let d : Fin m → ℝ := fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig m k
  let Q : Matrix (Fin m) (Fin m) ℂ := (Matrix.dstOneMatrix m).map Complex.ofReal
  have hQ_herm : Q.IsHermitian := isHermitian_map_ofReal (Matrix.isSymm_dstOneMatrix m)
  have hQ_sq : Q * Q = 1 := by
    have hmap := RingHom.map_mul Complex.ofRealHom.mapMatrix
      (Matrix.dstOneMatrix m) (Matrix.dstOneMatrix m)
    change ((Matrix.dstOneMatrix m * Matrix.dstOneMatrix m).map Complex.ofReal) = Q * Q at hmap
    rw [Matrix.dstOneMatrix_mul_self] at hmap
    exact hmap.symm.trans (by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  have hL_eq : (fdNegSecondDeriv1D m).map Complex.ofReal =
      Q * Matrix.diagonal (fun k ↦ (d k : ℂ)) * Q := by
    rw [fdNegSecondDeriv1D_def, Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal]
    have hm1 := RingHom.map_mul Complex.ofRealHom.mapMatrix
      (Matrix.dstOneMatrix m * Matrix.diagonal d) (Matrix.dstOneMatrix m)
    have hm2 := RingHom.map_mul Complex.ofRealHom.mapMatrix
      (Matrix.dstOneMatrix m) (Matrix.diagonal d)
    change ((Matrix.dstOneMatrix m * Matrix.diagonal d * Matrix.dstOneMatrix m).map
      Complex.ofReal) = _
    refine hm1.trans (congrArg (· * Q) (hm2.trans (congrArg (Q * ·) ?_)))
    ext i j; by_cases hij : i = j <;> simp [hij]
  let w : EuclideanSpace ℂ (Fin m) := Q.toEuclideanLin v
  have hQv_adj (M : Matrix (Fin m) (Fin m) ℂ) :
      ⟪v, (Q * M * Q).toEuclideanLin v⟫_ℂ = ⟪w, M.toEuclideanLin w⟫_ℂ := by
    have hmul : (Q * M * Q).toEuclideanLin v = Q.toEuclideanLin (M.toEuclideanLin w) :=
      WithLp.ofLp_injective 2 (by
        change ((Q * M) * Q) *ᵥ v.ofLp = Q *ᵥ (M *ᵥ (Q *ᵥ v.ofLp))
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec])
    rw [hmul, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hQ_herm.eq]
  have hw_norm : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 := hQv_adj 1; have hQQ : Q * 1 * Q = 1 := by rw [Matrix.mul_one, hQ_sq]
    have hone_v : (1 : Matrix (Fin m) (Fin m) ℂ).toEuclideanLin v = v :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
    have hone_w : (1 : Matrix (Fin m) (Fin m) ℂ).toEuclideanLin w = w :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
    rw [hQQ, hone_v, hone_w, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1.symm
  have hdiag_re : (⟪w, (Matrix.diagonal fun k ↦ (d k : ℂ)).toEuclideanLin w⟫_ℂ).re =
      ∑ k : Fin m, d k * ‖w k‖ ^ 2 := by
    rw [inner_toEuclideanLin_eq_star_dotProduct, dotProduct]
    simp_rw [Matrix.mulVec_diagonal]; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnorm : star (w.ofLp k) * w.ofLp k = ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Pi.star_apply, mul_left_comm, hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hL_eq, hQv_adj, hdiag_re, ← hw_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (two_le_fdNegSecondDeriv1D_eig m k) (sq_nonneg _)
private lemma re_inner_kronecker_one_ge {m : ℕ} {L : Matrix (Fin m) (Fin m) ℂ} {c : ℝ}
    (hL : ∀ u : EuclideanSpace ℂ (Fin m), c * ‖u‖ ^ 2 ≤ (⟪u, L.toEuclideanLin u⟫_ℂ).re)
    (v : EuclideanSpace ℂ (Fin m × Fin m)) :
    c * ‖v‖ ^ 2 ≤ (⟪v, (L ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).toEuclideanLin v⟫_ℂ).re := by
  let colSlice (j : Fin m) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ v.ofLp (i, j)
  have hinner : ⟪v, (L ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).toEuclideanLin v⟫_ℂ =
      ∑ j : Fin m, ⟪colSlice j, L.toEuclideanLin (colSlice j)⟫_ℂ := by
    rw [inner_toEuclideanLin_eq_star_dotProduct]; simp_rw [inner_toEuclideanLin_eq_star_dotProduct]
    rw [dotProduct, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, colSlice]
  have hnorm : ‖v‖ ^ 2 = ∑ j : Fin m, ‖colSlice j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ ↦ (EuclideanSpace.norm_sq_eq (colSlice j)).symm
  rw [hinner, Complex.re_sum, hnorm, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hL _
private lemma re_inner_one_kronecker_ge {m : ℕ} {L : Matrix (Fin m) (Fin m) ℂ} {c : ℝ}
    (hL : ∀ u : EuclideanSpace ℂ (Fin m), c * ‖u‖ ^ 2 ≤ (⟪u, L.toEuclideanLin u⟫_ℂ).re)
    (v : EuclideanSpace ℂ (Fin m × Fin m)) :
    c * ‖v‖ ^ 2 ≤ (⟪v, ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ L).toEuclideanLin v⟫_ℂ).re := by
  let rowSlice (i : Fin m) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun j ↦ v.ofLp (i, j)
  have hinner : ⟪v, ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ L).toEuclideanLin v⟫_ℂ =
      ∑ i : Fin m, ⟪rowSlice i, L.toEuclideanLin (rowSlice i)⟫_ℂ := by
    rw [inner_toEuclideanLin_eq_star_dotProduct]; simp_rw [inner_toEuclideanLin_eq_star_dotProduct]
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      rowSlice]
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin m, ‖rowSlice i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ (EuclideanSpace.norm_sq_eq (rowSlice i)).symm
  rw [hinner, Complex.re_sum, hnorm, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hL _
/-- Centered 2D Dirichlet Laplacian $\Delta_h = -(L_m \otimes I_m) - (I_m \otimes L_m)$. -/
def fdLaplacian2D (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  -(((fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) -
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((fdNegSecondDeriv1D m).map Complex.ofReal))
theorem fdLaplacian2D_def (m : ℕ) : fdLaplacian2D m =
    -(((fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) -
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((fdNegSecondDeriv1D m).map Complex.ofReal)) := by rfl
@[simp, grind =] theorem fdLaplacian2D_apply (m : ℕ) (p q : Fin m × Fin m) :
    fdLaplacian2D m p q =
      -((((fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) p q) -
        (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((fdNegSecondDeriv1D m).map Complex.ofReal)) p q) := by
  rfl
/-- `LTI.fdLaplacian2D m` is Hermitian for every `m : ℕ`. -/
theorem isHermitian_fdLaplacian2D (m : ℕ) : (fdLaplacian2D m).IsHermitian := by
  have hL := isHermitian_map_ofReal (isSymm_fdNegSecondDeriv1D m)
  rw [fdLaplacian2D_def, sub_eq_add_neg]
  exact (hL.kronecker Matrix.isHermitian_one).neg.add (Matrix.isHermitian_one.kronecker hL).neg
/-- Every point in `W(fdLaplacian2D m)` satisfies $\mathrm{Re}(z) \le -4$. -/
theorem re_le_neg_four_of_mem_numericalRange_fdLaplacian2D (m : ℕ)
    {z : ℂ} (hz : z ∈ (fdLaplacian2D m).numericalRange) : z.re ≤ -4 := by
  obtain ⟨v, hv, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
  have hx := re_inner_kronecker_one_ge (two_mul_norm_sq_le_re_inner_fdNegSecondDeriv1D m) v
  have hy := re_inner_one_kronecker_ge (two_mul_norm_sq_le_re_inner_fdNegSecondDeriv1D m) v
  rw [hv, one_pow, mul_one] at hx hy
  rw [fdLaplacian2D_def, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply,
    inner_sub_right, inner_neg_right, Complex.sub_re, Complex.neg_re]; linarith
/-- Exterior-circle indicator input matrix on nodes with $x_i^2 + y_j^2 > (\frac{1}{2})^2$. -/
def fdExteriorCircleInput (m : ℕ) : Matrix (Fin m × Fin m) (Fin 1) ℂ :=
  Matrix.of fun p _ ↦
    if (fdInteriorNode m p.1) ^ 2 + (fdInteriorNode m p.2) ^ 2 > (1 / 2 : ℝ) ^ 2 then 1 else 0
theorem fdExteriorCircleInput_def (m : ℕ) : fdExteriorCircleInput m = Matrix.of fun p _ ↦
    if (fdInteriorNode m p.1) ^ 2 + (fdInteriorNode m p.2) ^ 2 > (1 / 2 : ℝ) ^ 2 then 1 else 0 := by
  rfl
@[simp, grind =] theorem fdExteriorCircleInput_apply (m : ℕ) (p : Fin m × Fin m) (k : Fin 1) :
    fdExteriorCircleInput m p k =
      if (fdInteriorNode m p.1) ^ 2 + (fdInteriorNode m p.2) ^ 2 > (1 / 2 : ℝ) ^ 2 then 1 else 0 :=
  by rfl
/-- Discrete uniform-average output matrix with constant weight $(m^2)^{-1}$. -/
def fdAverageOutput (m : ℕ) : Matrix (Fin 1) (Fin m × Fin m) ℂ :=
  Matrix.of fun _ _ ↦ ((m * m : ℕ) : ℂ)⁻¹
theorem fdAverageOutput_def (m : ℕ) :
    fdAverageOutput m = Matrix.of fun _ _ ↦ ((m * m : ℕ) : ℂ)⁻¹ := by rfl
@[simp, grind =] theorem fdAverageOutput_apply (m : ℕ) (r : Fin 1) (p : Fin m × Fin m) :
    fdAverageOutput m r p = ((m * m : ℕ) : ℂ)⁻¹ := by rfl
/-- For `m ≥ 1` (`[NeZero m]`), the entries of `LTI.fdAverageOutput m` sum to `1`. -/
theorem sum_fdAverageOutput_eq_one (m : ℕ) [NeZero m] :
    (∑ p : Fin m × Fin m, fdAverageOutput m 0 p) = 1 := by
  have hm : (m * m : ℕ) ≠ 0 := Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne m)
  simp only [fdAverageOutput_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm)

/-! ### 2. Symmetric Parabolic Benchmark -/

/-- Parameter box $[0.1, 4] \times [0, 2]$ for the symmetric parabolic benchmark. -/
def symmetricParabolicParamSet : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | p 0 ∈ Set.Icc (1 / 10 : ℝ) 4 ∧ p 1 ∈ Set.Icc (0 : ℝ) 2}
theorem symmetricParabolicParamSet_def : symmetricParabolicParamSet =
    {p : Fin 2 → ℝ | p 0 ∈ Set.Icc (1 / 10 : ℝ) 4 ∧ p 1 ∈ Set.Icc (0 : ℝ) 2} := by rfl
@[simp, grind =] theorem mem_symmetricParabolicParamSet_iff {p : Fin 2 → ℝ} :
    p ∈ symmetricParabolicParamSet ↔
      p 0 ∈ Set.Icc (1 / 10 : ℝ) 4 ∧ p 1 ∈ Set.Icc (0 : ℝ) 2 := by rfl
/-- Centered 2D finite-difference matrix discretizing $u_{xx} + p_1 u_{yy} + p_2 u$. -/
def symmetricParabolicA (m : ℕ) (p : Fin 2 → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  -(((fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) -
    (p 0 : ℂ) • ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((fdNegSecondDeriv1D m).map Complex.ofReal)) +
    (p 1 : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)
theorem symmetricParabolicA_def (m : ℕ) (p : Fin 2 → ℝ) : symmetricParabolicA m p =
    -(((fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) -
      (p 0 : ℂ) • ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((fdNegSecondDeriv1D m).map Complex.ofReal)) +
      (p 1 : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) := by rfl
/-- Real scalar coefficient family `(1, p 0, p 1)` for `LTI.symmetricParabolicA`. -/
def symmetricParabolicTheta : Fin 3 → (Fin 2 → ℝ) → ℝ := ![fun _ ↦ 1, fun p ↦ p 0, fun p ↦ p 1]
theorem symmetricParabolicTheta_def :
    symmetricParabolicTheta = ![fun _ ↦ 1, fun p ↦ p 0, fun p ↦ p 1] := by rfl
/-- Parameter-independent component matrices for `LTI.symmetricParabolicA`. -/
def symmetricParabolicMats (m : ℕ) : Fin 3 → Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ![-(((fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)),
    -((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((fdNegSecondDeriv1D m).map Complex.ofReal)),
    (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)]
theorem symmetricParabolicMats_def (m : ℕ) : symmetricParabolicMats m =
    ![-(((fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)),
      -((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((fdNegSecondDeriv1D m).map Complex.ofReal)),
      (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)] := by rfl
/-- Exact 3-term real-coefficient `LTI.affineParametricMatrix` decomposition of
`LTI.symmetricParabolicA`. -/
theorem symmetricParabolicA_eq_affineParametricMatrix (m : ℕ) (p : Fin 2 → ℝ) :
    symmetricParabolicA m p =
      affineParametricMatrix symmetricParabolicTheta (symmetricParabolicMats m) p := by
  rw [affineParametricMatrix_def, Fin.sum_univ_three, symmetricParabolicA_def,
    symmetricParabolicTheta_def, symmetricParabolicMats_def]; simp [sub_eq_add_neg]
/-- `LTI.symmetricParabolicA m p` is Hermitian for every `m` and `p`. -/
theorem isHermitian_symmetricParabolicA (m : ℕ) (p : Fin 2 → ℝ) :
    (symmetricParabolicA m p).IsHermitian := by
  have hL := isHermitian_map_ofReal (isSymm_fdNegSecondDeriv1D m)
  have hsmul (r : ℝ) {M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ} (hM : M.IsHermitian) :
      ((r : ℂ) • M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
  rw [symmetricParabolicA_def, sub_eq_add_neg]
  exact ((hL.kronecker Matrix.isHermitian_one).neg.add
    (hsmul (p 0) (Matrix.isHermitian_one.kronecker hL)).neg).add
      (hsmul (p 1) Matrix.isHermitian_one)
/-- **Uniform numerical-range coercivity of `LTI.symmetricParabolicA`**: for $p_1 \in [0.1, 4]$ and
$p_2 \in [0, 2]$, every $z \in W(\mathrm{symmetricParabolicA}\,m\,p)$ has $\mathrm{Re}(z) \le -1/5$.
-/
theorem re_le_neg_one_fifth_symmetricParabolicA (m : ℕ) {p : Fin 2 → ℝ}
    (hp : p ∈ {p : Fin 2 → ℝ | p 0 ∈ Set.Icc (1 / 10 : ℝ) 4 ∧ p 1 ∈ Set.Icc (0 : ℝ) 2})
    {z : ℂ} (hz : z ∈ (symmetricParabolicA m p).numericalRange) : z.re ≤ -(1 / 5 : ℝ) := by
  obtain ⟨⟨hp0_lo, _⟩, ⟨_, hp1_hi⟩⟩ := hp
  obtain ⟨v, hv, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow]
  have hx := re_inner_kronecker_one_ge (two_mul_norm_sq_le_re_inner_fdNegSecondDeriv1D m) v
  have hy := re_inner_one_kronecker_ge (two_mul_norm_sq_le_re_inner_fdNegSecondDeriv1D m) v
  rw [hv, one_pow, mul_one] at hx hy
  have hone : (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ).toEuclideanLin v = v :=
    WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
  rw [symmetricParabolicA_def, map_add, map_sub, map_neg, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hone, inner_add_right, inner_sub_right, inner_neg_right,
    inner_smul_right, inner_smul_right, hvv, mul_one]
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
/-- `LTI.symmetricParabolicA m` is parametrically strictly dissipative on
`symmetricParabolicParamSet`. -/
theorem isParametricStrictlyDissipative_symmetricParabolicA (m : ℕ) :
    IsParametricStrictlyDissipative (symmetricParabolicA m) symmetricParabolicParamSet := by
  rw [isParametricStrictlyDissipative_iff]; intro p hp
  rw [isStrictlyDissipative_iff]; intro z hz
  linarith [re_le_neg_one_fifth_symmetricParabolicA m hp hz]
/-- `LTI.symmetricParabolicA m` is parametrically Hurwitz-stable on `symmetricParabolicParamSet`. -/
theorem isParametricHurwitz_symmetricParabolicA (m : ℕ) :
    IsParametricHurwitz (symmetricParabolicA m) symmetricParabolicParamSet :=
  (isParametricStrictlyDissipative_symmetricParabolicA m).isParametricHurwitz
/-- `LTI.symmetricParabolicA m p` is sectorial with `(0, 0)` on `symmetricParabolicParamSet`. -/
theorem isSectorialMatrix_symmetricParabolicA (m : ℕ) {p : Fin 2 → ℝ}
    (hp : p ∈ symmetricParabolicParamSet) : (IsSectorialMatrix (symmetricParabolicA m p)) 0 0 := by
  rw [isSectorialMatrix_iff]; intro z hz
  have hre := re_le_neg_one_fifth_symmetricParabolicA m hp hz
  have him := Matrix.forall_mem_numericalRange_im_eq_zero_iff_isHermitian.mpr
    (isHermitian_symmetricParabolicA m p) z hz
  refine ⟨(mem_sectorialCone_iff le_rfl).mpr ⟨by linarith, by simp [him]⟩, ?_⟩
  rw [Set.mem_singleton_iff]; intro h0; have hre0 : z.re = 0 := by simp [h0]
  linarith

/-! ### 3. Parameterized Penzl Benchmark -/

/-- Parameter box $[-20, 20]^3$ for the three-parameter Penzl benchmark. -/
def penzlParamSet : Set (Fin 3 → ℝ) := {p : Fin 3 → ℝ | ∀ k, p k ∈ Set.Icc (-20 : ℝ) 20}
theorem penzlParamSet_def :
    penzlParamSet = {p : Fin 3 → ℝ | ∀ k, p k ∈ Set.Icc (-20 : ℝ) 20} := by rfl
@[simp, grind =] theorem mem_penzlParamSet_iff {p : Fin 3 → ℝ} :
    p ∈ penzlParamSet ↔ ∀ k, p k ∈ Set.Icc (-20 : ℝ) 20 := by rfl
/-- Leading $6 \times 6$ oscillatory block of the Penzl state matrix. -/
def penzlHeadBlock (p : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j ↦
    if i = j then -1
    else if i = 0 ∧ j = 1 then ((100 + p 0 : ℝ) : ℂ)
    else if i = 1 ∧ j = 0 then -((100 + p 0 : ℝ) : ℂ)
    else if i = 2 ∧ j = 3 then ((200 + p 1 : ℝ) : ℂ)
    else if i = 3 ∧ j = 2 then -((200 + p 1 : ℝ) : ℂ)
    else if i = 4 ∧ j = 5 then ((400 + p 2 : ℝ) : ℂ)
    else if i = 5 ∧ j = 4 then -((400 + p 2 : ℝ) : ℂ) else 0
theorem penzlHeadBlock_def (p : Fin 3 → ℝ) : penzlHeadBlock p = Matrix.of fun i j ↦
    if i = j then -1
    else if i = 0 ∧ j = 1 then ((100 + p 0 : ℝ) : ℂ)
    else if i = 1 ∧ j = 0 then -((100 + p 0 : ℝ) : ℂ)
    else if i = 2 ∧ j = 3 then ((200 + p 1 : ℝ) : ℂ)
    else if i = 3 ∧ j = 2 then -((200 + p 1 : ℝ) : ℂ)
    else if i = 4 ∧ j = 5 then ((400 + p 2 : ℝ) : ℂ)
    else if i = 5 ∧ j = 4 then -((400 + p 2 : ℝ) : ℂ) else 0 := by rfl
/-- Parameterized $(6 + N) \times (6 + N)$ Penzl state matrix on `Fin 6 ⊕ Fin N`. -/
def penzlA (N : ℕ) (p : Fin 3 → ℝ) : Matrix (Fin 6 ⊕ Fin N) (Fin 6 ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (penzlHeadBlock p) 0 0
    (Matrix.diagonal fun j : Fin N ↦ -(((j.1 : ℝ) + 1 : ℝ) : ℂ))
theorem penzlA_def (N : ℕ) (p : Fin 3 → ℝ) : penzlA N p = Matrix.fromBlocks (penzlHeadBlock p) 0 0
    (Matrix.diagonal fun j : Fin N ↦ -(((j.1 : ℝ) + 1 : ℝ) : ℂ)) := by rfl
/-- Single-input $(6 + N) \times 1$ Penzl input matrix (`10` on `Fin 6`, `1` on `Fin N`). -/
def penzlB (N : ℕ) : Matrix (Fin 6 ⊕ Fin N) (Fin 1) ℂ :=
  Matrix.of (Sum.elim (fun _ _ ↦ 10) (fun _ _ ↦ 1))
theorem penzlB_def (N : ℕ) : penzlB N = Matrix.of (Sum.elim (fun _ _ ↦ 10) (fun _ _ ↦ 1)) := by rfl
@[simp, grind =] theorem penzlB_inl (N : ℕ) (i : Fin 6) (k : Fin 1) :
    penzlB N (Sum.inl i) k = 10 := by rfl
@[simp, grind =] theorem penzlB_inr (N : ℕ) (j : Fin N) (k : Fin 1) :
    penzlB N (Sum.inr j) k = 1 := by rfl
/-- Single-output $1 \times (6 + N)$ Penzl output matrix $C = B^{\mathsf{T}}$. -/
def penzlC (N : ℕ) : Matrix (Fin 1) (Fin 6 ⊕ Fin N) ℂ := (penzlB N)ᵀ
theorem penzlC_def (N : ℕ) : penzlC N = (penzlB N)ᵀ := by rfl
@[simp, grind =] theorem penzlC_apply (N : ℕ) (k : Fin 1) (x : Fin 6 ⊕ Fin N) :
    penzlC N k x = penzlB N x k := by rfl
/-- Concrete $1006 \times 1006$ Penzl state matrix on `Fin 1006` (`N = 1000`). -/
def penzlA1006 (p : Fin 3 → ℝ) : Matrix (Fin 1006) (Fin 1006) ℂ :=
  (penzlA 1000 p).submatrix (finSumFinEquiv (m := 6) (n := 1000)).symm
    (finSumFinEquiv (m := 6) (n := 1000)).symm
theorem penzlA1006_def (p : Fin 3 → ℝ) : penzlA1006 p =
    (penzlA 1000 p).submatrix (finSumFinEquiv (m := 6) (n := 1000)).symm
      (finSumFinEquiv (m := 6) (n := 1000)).symm := by rfl
/-- Concrete $1006 \times 1$ Penzl input matrix on `Fin 1006` (`N = 1000`). -/
def penzlB1006 : Matrix (Fin 1006) (Fin 1) ℂ :=
  (penzlB 1000).submatrix (finSumFinEquiv (m := 6) (n := 1000)).symm id
theorem penzlB1006_def :
    penzlB1006 = (penzlB 1000).submatrix (finSumFinEquiv (m := 6) (n := 1000)).symm id := by rfl
/-- Concrete $1 \times 1006$ Penzl output matrix on `Fin 1006` (`N = 1000`). -/
def penzlC1006 : Matrix (Fin 1) (Fin 1006) ℂ :=
  (penzlC 1000).submatrix id (finSumFinEquiv (m := 6) (n := 1000)).symm
theorem penzlC1006_def :
    penzlC1006 = (penzlC 1000).submatrix id (finSumFinEquiv (m := 6) (n := 1000)).symm := by rfl
/-- Real scalar coefficient family `(1, p 0, p 1, p 2)` for `LTI.penzlA`. -/
def penzlTheta : Fin 4 → (Fin 3 → ℝ) → ℝ := ![fun _ ↦ 1, fun p ↦ p 0, fun p ↦ p 1, fun p ↦ p 2]
theorem penzlTheta_def : penzlTheta = ![fun _ ↦ 1, fun p ↦ p 0, fun p ↦ p 1, fun p ↦ p 2] := by rfl
/-- Parameter-independent component matrices for `LTI.penzlA N`. -/
def penzlMats (N : ℕ) : Fin 4 → Matrix (Fin 6 ⊕ Fin N) (Fin 6 ⊕ Fin N) ℂ :=
  ![penzlA N 0, Matrix.fromBlocks (Matrix.single 0 1 1 - Matrix.single 1 0 1) 0 0 0,
    Matrix.fromBlocks (Matrix.single 2 3 1 - Matrix.single 3 2 1) 0 0 0,
    Matrix.fromBlocks (Matrix.single 4 5 1 - Matrix.single 5 4 1) 0 0 0]
theorem penzlMats_def (N : ℕ) : penzlMats N =
    ![penzlA N 0, Matrix.fromBlocks (Matrix.single 0 1 1 - Matrix.single 1 0 1) 0 0 0,
      Matrix.fromBlocks (Matrix.single 2 3 1 - Matrix.single 3 2 1) 0 0 0,
      Matrix.fromBlocks (Matrix.single 4 5 1 - Matrix.single 5 4 1) 0 0 0] := by rfl
/-- Exact 4-term real-coefficient `LTI.affineParametricMatrix` decomposition of `LTI.penzlA N p`. -/
theorem penzlA_eq_affineParametricMatrix (N : ℕ) (p : Fin 3 → ℝ) :
    penzlA N p = affineParametricMatrix penzlTheta (penzlMats N) p := by
  ext x y; rw [affineParametricMatrix_apply, Fin.sum_univ_four]
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [penzlA_def, penzlHeadBlock_def, penzlTheta_def, penzlMats_def, Matrix.single] <;> ring
  · simp [penzlA_def, penzlTheta_def, penzlMats_def]
  · simp [penzlA_def, penzlTheta_def, penzlMats_def]
  · by_cases hij : i = j <;> simp [hij, penzlA_def, penzlTheta_def, penzlMats_def]
/-- `LTI.penzlA N p` is non-Hermitian for every `p ∈ LTI.penzlParamSet` and every `N : ℕ`. -/
theorem not_isHermitian_penzlA (N : ℕ) {p : Fin 3 → ℝ} (hp : p ∈ penzlParamSet) :
    ¬ (penzlA N p).IsHermitian := by
  intro hh; have h01 := hh.apply (Sum.inl 0) (Sum.inl 1)
  have hval01 : penzlA N p (Sum.inl 0) (Sum.inl 1) = ((100 + p 0 : ℝ) : ℂ) := by
    simp [penzlA_def, penzlHeadBlock_def]
  have hval10 : penzlA N p (Sum.inl 1) (Sum.inl 0) = -((100 + p 0 : ℝ) : ℂ) := by
    simp [penzlA_def, penzlHeadBlock_def]
  rw [hval10, hval01, star_neg, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_neg] at h01
  linarith [Complex.ofReal_injective h01, (hp 0).1]
private lemma hermitianPart_penzlA (N : ℕ) (p : Fin 3 → ℝ) :
    (hermitianPart (penzlA N p)) = Matrix.diagonal (Sum.elim (fun _ : Fin 6 ↦ (-1 : ℂ))
      (fun j : Fin N ↦ -(((j.1 : ℝ) + 1 : ℝ) : ℂ))) := by
  ext x y; rw [hermitianPart_apply]
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;> simp [penzlA_def, penzlHeadBlock_def] <;> ring
  · simp [penzlA_def]
  · simp [penzlA_def]
  · by_cases hij : i = j
    · subst hij; simp [penzlA_def]; ring
    · simp [penzlA_def, hij, Ne.symm hij]
/-- **Uniform numerical-range bound for `LTI.penzlA`**: every $z \in W(\mathrm{penzlA}\,N\,p)$
satisfies $\mathrm{Re}(z) \le -1$. -/
theorem re_le_neg_one_of_mem_numericalRange_penzlA (N : ℕ) (p : Fin 3 → ℝ)
    {z : ℂ} (hz : z ∈ (penzlA N p).numericalRange) : z.re ≤ -1 := by
  obtain ⟨u, hu, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
  have hre := ((re_inner_hermitianPart_eq (penzlA N p)) u).1
  change (⟪u, (penzlA N p).toEuclideanLin u⟫_ℂ).re =
    (⟪u, (hermitianPart (penzlA N p)).toEuclideanLin u⟫_ℂ).re at hre
  rw [hre, hermitianPart_penzlA, inner_toEuclideanLin_eq_star_dotProduct, dotProduct]
  simp_rw [Matrix.mulVec_diagonal]
  rw [Fintype.sum_sum_type, Complex.add_re, Complex.re_sum, Complex.re_sum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hnorm_sum : (∑ i : Fin 6, ‖u (Sum.inl i)‖ ^ 2) + (∑ j : Fin N, ‖u (Sum.inr j)‖ ^ 2) = 1 := by
    have h1 := (EuclideanSpace.norm_sq_eq u).symm; rwa [hu, one_pow, Fintype.sum_sum_type] at h1
  have hstar_sq (c : ℂ) : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hinl : (∑ i : Fin 6, (star u.ofLp (Sum.inl i) * ((-1 : ℂ) * u.ofLp (Sum.inl i))).re) =
      -(∑ i : Fin 6, ‖u (Sum.inl i)‖ ^ 2) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, neg_one_mul, mul_neg, hstar_sq, Complex.neg_re, Complex.ofReal_re]
  have hinr : (∑ j : Fin N, (star u.ofLp (Sum.inr j) *
        (-(((j.1 : ℝ) + 1 : ℝ) : ℂ) * u.ofLp (Sum.inr j))).re) ≤
      -(∑ j : Fin N, ‖u (Sum.inr j)‖ ^ 2) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hterm : star u.ofLp (Sum.inr j) * (-(((j.1 : ℝ) + 1 : ℝ) : ℂ) * u.ofLp (Sum.inr j)) =
        ((-(((j.1 : ℝ) + 1) * ‖u (Sum.inr j)‖ ^ 2) : ℝ) : ℂ) := by
      rw [Pi.star_apply, mul_left_comm, hstar_sq]; push_cast; ring
    rw [hterm, Complex.ofReal_re]
    nlinarith [sq_nonneg ‖u (Sum.inr j)‖, (Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
  linarith
/-- `LTI.penzlA N` is parametrically strictly dissipative over every set `S : Set (Fin 3 → ℝ)`. -/
theorem isParametricStrictlyDissipative_penzlA (N : ℕ) (S : Set (Fin 3 → ℝ)) :
    IsParametricStrictlyDissipative (penzlA N) S := by
  rw [isParametricStrictlyDissipative_iff]; intro p _
  rw [isStrictlyDissipative_iff]; intro z hz
  linarith [re_le_neg_one_of_mem_numericalRange_penzlA N p hz]
/-- `LTI.penzlA N` is parametrically Hurwitz-stable over every set `S : Set (Fin 3 → ℝ)`. -/
theorem isParametricHurwitz_penzlA (N : ℕ) (S : Set (Fin 3 → ℝ)) :
    IsParametricHurwitz (penzlA N) S :=
  (isParametricStrictlyDissipative_penzlA N S).isParametricHurwitz
private lemma abs_im_skew_pair_le {β : ℝ} (a b : ℂ) :
    |((star a * ((β : ℂ) * b)) + (star b * (-(β : ℂ) * a))).im| ≤ |β| * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have him_eq : ((star a * ((β : ℂ) * b)) + (star b * (-(β : ℂ) * a))).im =
      β * (2 * (star a * b).im) := by
    simp only [Complex.star_def, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im]; ring
  have hab : 2 * |(star a * b).im| ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have h1 := (Complex.abs_im_le_norm (star a * b)).trans_eq (by rw [norm_mul, norm_star])
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  rw [him_eq, abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg β)
/-- For every `p ∈ LTI.penzlParamSet` and `N : ℕ`, `LTI.penzlA N p` is sectorial with `(420, 0)`. -/
theorem isSectorialMatrix_penzlA (N : ℕ) {p : Fin 3 → ℝ} (hp : p ∈ penzlParamSet) :
    (IsSectorialMatrix (penzlA N p)) 420 0 := by
  rw [isSectorialMatrix_iff]; intro z hz
  have hre : z.re ≤ -1 := re_le_neg_one_of_mem_numericalRange_penzlA N p hz
  obtain ⟨u, hu, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
  refine ⟨(mem_sectorialCone_iff (by norm_num)).mpr ⟨by linarith, ?_⟩, ?_⟩
  · rw [sub_zero]
    have hstar_im (c : ℂ) (r : ℝ) : (star c * ((r : ℂ) * c)).im = 0 := by
      have hsq : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_left_comm, hsq, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hinl_mv (i : Fin 6) : (penzlA N p *ᵥ u.ofLp) (Sum.inl i) =
        ∑ j : Fin 6, penzlHeadBlock p i j * u.ofLp (Sum.inl j) := by
      simp [penzlA_def, Matrix.mulVec, dotProduct]
    have him_eq : (⟪u, (penzlA N p).toEuclideanLin u⟫_ℂ).im =
        ((star (u (Sum.inl 0)) * (((100 + p 0 : ℝ) : ℂ) * u (Sum.inl 1)) +
            star (u (Sum.inl 1)) * (-((100 + p 0 : ℝ) : ℂ) * u (Sum.inl 0))) +
          (star (u (Sum.inl 2)) * (((200 + p 1 : ℝ) : ℂ) * u (Sum.inl 3)) +
            star (u (Sum.inl 3)) * (-((200 + p 1 : ℝ) : ℂ) * u (Sum.inl 2))) +
          (star (u (Sum.inl 4)) * (((400 + p 2 : ℝ) : ℂ) * u (Sum.inl 5)) +
            star (u (Sum.inl 5)) * (-((400 + p 2 : ℝ) : ℂ) * u (Sum.inl 4)))).im := by
      rw [inner_toEuclideanLin_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Complex.add_im]
      have hinr0 : (∑ j : Fin N, star u.ofLp (Sum.inr j) *
          (penzlA N p *ᵥ u.ofLp) (Sum.inr j)).im = 0 := by
        rw [Complex.im_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmv : (penzlA N p *ᵥ u.ofLp) (Sum.inr j) =
            ((-((j.1 : ℝ) + 1) : ℝ) : ℂ) * u.ofLp (Sum.inr j) := by
          simp [penzlA_def, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal]
        rw [hmv, Pi.star_apply, hstar_im]
      rw [hinr0, add_zero]
      have h6 : (∑ i : Fin 6, star u.ofLp (Sum.inl i) * (penzlA N p *ᵥ u.ofLp) (Sum.inl i)) =
          (∑ i : Fin 6, star (u (Sum.inl i)) * (((-1 : ℝ) : ℂ) * u (Sum.inl i))) +
            ((star (u (Sum.inl 0)) * (((100 + p 0 : ℝ) : ℂ) * u (Sum.inl 1)) +
                star (u (Sum.inl 1)) * (-((100 + p 0 : ℝ) : ℂ) * u (Sum.inl 0))) +
              (star (u (Sum.inl 2)) * (((200 + p 1 : ℝ) : ℂ) * u (Sum.inl 3)) +
                star (u (Sum.inl 3)) * (-((200 + p 1 : ℝ) : ℂ) * u (Sum.inl 2))) +
              (star (u (Sum.inl 4)) * (((400 + p 2 : ℝ) : ℂ) * u (Sum.inl 5)) +
                star (u (Sum.inl 5)) * (-((400 + p 2 : ℝ) : ℂ) * u (Sum.inl 4)))) := by
        simp_rw [hinl_mv, Fin.sum_univ_six]
        simp only [penzlHeadBlock_def, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          and_self, and_false, false_and, Pi.star_apply]
        push_cast; ring
      have hd0 : (∑ i : Fin 6, star (u (Sum.inl i)) * (((-1 : ℝ) : ℂ) * u (Sum.inl i))).im = 0 := by
        rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ ↦ hstar_im (u (Sum.inl i)) (-1)
      rw [h6, Complex.add_im, hd0, zero_add]
    have hb0 : |100 + p 0| ≤ 420 := abs_le.mpr ⟨by linarith [(hp 0).1], by linarith [(hp 0).2]⟩
    have hb1 : |200 + p 1| ≤ 420 := abs_le.mpr ⟨by linarith [(hp 1).1], by linarith [(hp 1).2]⟩
    have hb2 : |400 + p 2| ≤ 420 := abs_le.mpr ⟨by linarith [(hp 2).1], by linarith [(hp 2).2]⟩
    have hp01 := (abs_im_skew_pair_le (β := 100 + p 0) (u (Sum.inl 0)) (u (Sum.inl 1))).trans
      (mul_le_mul_of_nonneg_right hb0 (by positivity))
    have hp23 := (abs_im_skew_pair_le (β := 200 + p 1) (u (Sum.inl 2)) (u (Sum.inl 3))).trans
      (mul_le_mul_of_nonneg_right hb1 (by positivity))
    have hp45 := (abs_im_skew_pair_le (β := 400 + p 2) (u (Sum.inl 4)) (u (Sum.inl 5))).trans
      (mul_le_mul_of_nonneg_right hb2 (by positivity))
    have hsum6 : ‖u (Sum.inl 0)‖ ^ 2 + ‖u (Sum.inl 1)‖ ^ 2 + ‖u (Sum.inl 2)‖ ^ 2 +
        ‖u (Sum.inl 3)‖ ^ 2 + ‖u (Sum.inl 4)‖ ^ 2 + ‖u (Sum.inl 5)‖ ^ 2 ≤ 1 := by
      have h1 := (EuclideanSpace.norm_sq_eq u).symm
      rw [hu, one_pow, Fintype.sum_sum_type, Fin.sum_univ_six] at h1
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖u (Sum.inr j)‖]
    rw [him_eq, Complex.add_im, Complex.add_im]
    linarith [abs_add_three
      (star (u (Sum.inl 0)) * (((100 + p 0 : ℝ) : ℂ) * u (Sum.inl 1)) +
        star (u (Sum.inl 1)) * (-((100 + p 0 : ℝ) : ℂ) * u (Sum.inl 0))).im
      (star (u (Sum.inl 2)) * (((200 + p 1 : ℝ) : ℂ) * u (Sum.inl 3)) +
        star (u (Sum.inl 3)) * (-((200 + p 1 : ℝ) : ℂ) * u (Sum.inl 2))).im
      (star (u (Sum.inl 4)) * (((400 + p 2 : ℝ) : ℂ) * u (Sum.inl 5)) +
        star (u (Sum.inl 5)) * (-((400 + p 2 : ℝ) : ℂ) * u (Sum.inl 4))).im]
  · rw [Set.mem_singleton_iff]
    intro h0; have hre0 : (⟪u, (penzlA N p).toEuclideanLin u⟫_ℂ).re = 0 := by simp [h0]
    linarith
/-- Uniform lower bound `1 ≤ minSingularValue ((Complex.I * ω) • 1 - penzlA N p)`. -/
theorem one_le_minSingularValue_penzlA (N : ℕ) (p : Fin 3 → ℝ) (ω : ℝ) :
    1 ≤ minSingularValue ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 6 ⊕ Fin N) (Fin 6 ⊕ Fin N) ℂ) -
      penzlA N p) := by
  have : Nonempty (Fin 6 ⊕ Fin N) := ⟨Sum.inl 0⟩
  exact le_minSingularValue_smul_one_sub_of_re_le
    (fun _ hz ↦ re_le_neg_one_of_mem_numericalRange_penzlA N p hz) (by simp)
private lemma penzl_resonant_mode_fixed (N : ℕ) (p : Fin 3 → ℝ) (a b : Fin 6) (ω : ℝ)
    (hhead : ∀ i : Fin 6,
      (Complex.I * (ω : ℂ)) * (if i = a then 1 else if i = b then Complex.I else 0) -
        (∑ j : Fin 6, penzlHeadBlock p i j *
          (if j = a then 1 else if j = b then Complex.I else 0)) =
        (if i = a then 1 else if i = b then Complex.I else 0)) :
    let v : EuclideanSpace ℂ (Fin 6 ⊕ Fin N) :=
      WithLp.toLp 2 (Sum.elim (fun i ↦ if i = a then 1 else if i = b then Complex.I else 0) 0)
    v ≠ 0 ∧ ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 6 ⊕ Fin N) (Fin 6 ⊕ Fin N) ℂ) -
      penzlA N p).toEuclideanLin v = v := by
  intro v; refine ⟨fun h0 ↦ ?_, WithLp.ofLp_injective 2 ?_⟩
  · have ha := congrFun (congrArg WithLp.ofLp h0) (Sum.inl a); simp [v] at ha
  · change (((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 6 ⊕ Fin N) (Fin 6 ⊕ Fin N) ℂ) -
        penzlA N p) *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ext x; rcases x with i | j
    · simpa [v, penzlA_def, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct] using hhead i
    · simp [v, penzlA_def, Matrix.fromBlocks_mulVec]
/-- **Exact resonant minimum singular value of `LTI.penzlA`**: whenever
$\omega \in \{100 + p_1, 200 + p_2, 400 + p_3\}$, $\sigma_{\min}((i\omega) I - A(p)) = 1$. -/
theorem minSingularValue_penzlA_eq_one_of_resonant (N : ℕ) (p : Fin 3 → ℝ) {ω : ℝ}
    (hω : ω ∈ ({100 + p 0, 200 + p 1, 400 + p 2} : Set ℝ)) :
    minSingularValue ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 6 ⊕ Fin N) (Fin 6 ⊕ Fin N) ℂ) -
      penzlA N p) = 1 := by
  set M := (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 6 ⊕ Fin N) (Fin 6 ⊕ Fin N) ℂ) - penzlA N p
  have hex : ∃ v : EuclideanSpace ℂ (Fin 6 ⊕ Fin N), v ≠ 0 ∧ M.toEuclideanLin v = v := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl | rfl
    · refine ⟨_, penzl_resonant_mode_fixed N p 0 1 (100 + p 0) fun i ↦ ?_⟩
      rw [Fin.sum_univ_six, penzlHeadBlock_def]
      fin_cases i <;> dsimp only [Matrix.of_apply, Fin.isValue] <;> norm_num
      · ring
      · linear_combination ((100 : ℂ) + p 0) * Complex.I_mul_I
    · refine ⟨_, penzl_resonant_mode_fixed N p 2 3 (200 + p 1) fun i ↦ ?_⟩
      rw [Fin.sum_univ_six, penzlHeadBlock_def]
      fin_cases i <;> dsimp only [Matrix.of_apply, Fin.isValue] <;> norm_num
      · ring
      · linear_combination ((200 : ℂ) + p 1) * Complex.I_mul_I
    · refine ⟨_, penzl_resonant_mode_fixed N p 4 5 (400 + p 2) fun i ↦ ?_⟩
      rw [Fin.sum_univ_six, penzlHeadBlock_def]
      fin_cases i <;> dsimp only [Matrix.of_apply, Fin.isValue] <;> norm_num
      · ring
      · linear_combination ((400 : ℂ) + p 2) * Complex.I_mul_I
  obtain ⟨v, hv_ne, hMv⟩ := hex
  have hcoerc := (minSingularValue_mul_norm_le M) v; rw [hMv] at hcoerc
  exact le_antisymm
    (le_of_mul_le_mul_right (by simpa only [one_mul] using hcoerc) (norm_pos_iff.mpr hv_ne))
    (one_le_minSingularValue_penzlA N p ω)
private lemma numericalRange_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (e : α ≃ β) :
    (A.submatrix e.symm e.symm).numericalRange = A.numericalRange := by
  refine Subset.antisymm (A.numericalRange_submatrix_subset e.symm.toEmbedding) ?_
  convert (A.submatrix e.symm e.symm).numericalRange_submatrix_subset e.toEmbedding using 2
  ext i j; simp
/-- Every point in `W(penzlA1006 p)` has $\mathrm{Re}(z) \le -1$, so `penzlA1006 p` is strictly
dissipative. -/
theorem isStrictlyDissipative_penzlA1006 (p : Fin 3 → ℝ) :
    (∀ z ∈ (penzlA1006 p).numericalRange, z.re ≤ -1) ∧ (IsStrictlyDissipative (penzlA1006 p)) := by
  have hre : ∀ z ∈ (penzlA1006 p).numericalRange, z.re ≤ -1 := fun z hz ↦ by
    rw [penzlA1006_def,
      numericalRange_submatrix_equiv _ (finSumFinEquiv (m := 6) (n := 1000))] at hz
    exact re_le_neg_one_of_mem_numericalRange_penzlA 1000 p hz
  exact ⟨hre, isStrictlyDissipative_iff.mpr fun z hz ↦ by linarith [hre z hz]⟩
/-- **Concrete 1006-dimensional Penzl ROM and error-estimator guarantees**: on $S = [-1000, 1000]
\times [-20, 20]^3$ for `(penzlA1006, penzlB1006, penzlC1006)`, $1 \le \sigma_{\inf}(M, S)$ and
$\sigma_{\max}(M(\cdot))$ is bounded above on $S$, instantiating both
`RBM.errorEstimator_norm_equivalence_chain` and
`LTI.norm_toLp_outputTrajectory_sub_galerkin_of_col_le`. -/
theorem penzl1006_rom_and_estimator_guarantees {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {Φ : Matrix (Fin 1006) ρ ℂ} (hΦ : Φᴴ * Φ = 1) (wTilde : EuclideanSpace ℂ ρ)
    {q : ℝ × (Fin 3 → ℝ)}
    (hq : q ∈ {q : ℝ × (Fin 3 → ℝ) |
      q.1 ∈ Set.Icc (-1000 : ℝ) 1000 ∧ ∀ k, q.2 k ∈ Set.Icc (-20 : ℝ) 20})
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ (ω : ℝ) (k : Fin 1),
      ‖WithLp.toLp 2 ((stateTransfer (penzlA1006 q.2) penzlB1006 (Complex.I * (ω : ℂ))).col k -
        Φ *ᵥ ((Φᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 1006) (Fin 1006) ℂ) -
          penzlA1006 q.2) * Φ)⁻¹ *ᵥ (Φᴴ *ᵥ penzlB1006.col k)))‖ ≤ ε)
    {u : ℝ → EuclideanSpace ℂ (Fin 1)} (hu : MemLp u 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    let S : Set (ℝ × (Fin 3 → ℝ)) :=
      {q | q.1 ∈ Set.Icc (-1000 : ℝ) 1000 ∧ ∀ k, q.2 k ∈ Set.Icc (-20 : ℝ) 20}
    let M : ℝ × (Fin 3 → ℝ) → Matrix (Fin 1006) (Fin 1006) ℂ :=
      fun r ↦ (Complex.I * (r.1 : ℂ)) • (1 : Matrix (Fin 1006) (Fin 1006) ℂ) - penzlA1006 r.2
    let b : ℝ × (Fin 3 → ℝ) → EuclideanSpace ℂ (Fin 1006) :=
      fun _ ↦ WithLp.toLp 2 (penzlB1006.col 0)
    let hHurwFull : (IsHurwitzMatrix (penzlA1006 q.2)) :=
      (isStrictlyDissipative_penzlA1006 q.2).2.isHurwitzMatrix
    let hHurwRed : IsHurwitzMatrix (galerkinProjA Φ (penzlA1006 q.2)) := by
      rw [galerkinProjA_def]
      exact (isStrictlyDissipative_penzlA1006 q.2).2.isHurwitzMatrix_galerkin hΦ
    (1 ≤ RBM.sigmaInf M S ∧ BddAbove ((fun r ↦ (maxSingularValue (M r))) '' S)) ∧
      ((IsUnit (M q) ∧ 0 < (maxSingularValue (M q)) ∧ 0 < RBM.sigmaSup M S) ∧
        (RBM.sigmaInf M S / RBM.sigmaSup M S) * RBM.errorEstimator (M q) (b q) Φ wTilde ≤
          ‖RBM.romResidual (M q) (b q) Φ wTilde‖ / (maxSingularValue (M q)) ∧
        ‖RBM.romResidual (M q) (b q) Φ wTilde‖ / (maxSingularValue (M q)) =
          ‖RBM.romResidual (M q) (b q) Φ wTilde‖ / ‖M q‖ ∧
        ‖RBM.romResidual (M q) (b q) Φ wTilde‖ / ‖M q‖ ≤ ‖RBM.romError (M q) (b q) Φ wTilde‖ ∧
        ‖RBM.romError (M q) (b q) Φ wTilde‖ ≤ RBM.errorEstimator (M q) (b q) Φ wTilde) ∧
      ‖(memLp_outputTrajectory_sub hHurwFull hHurwRed penzlB1006 penzlC1006
          (galerkinProjB Φ penzlB1006) (galerkinProjC Φ penzlC1006) hu).toLp
        (fun t ↦ outputTrajectory (penzlA1006 q.2) penzlB1006 penzlC1006 u t -
          outputTrajectory (galerkinProjA Φ (penzlA1006 q.2))
            (galerkinProjB Φ penzlB1006) (galerkinProjC Φ penzlC1006) u t)‖ ≤
        ε * Real.sqrt (Fintype.card (Fin 1)) * ‖penzlC1006‖ * ‖hu.toLp u‖ := by
  intro S M b hHurwFull hHurwRed
  have h1_le_inf : 1 ≤ RBM.sigmaInf M S := by
    rw [RBM.sigmaInf_def]; refine le_csInf ⟨(minSingularValue (M q)), q, hq, rfl⟩ ?_
    rintro _ ⟨r, -, rfl⟩
    exact le_minSingularValue_smul_one_sub_of_re_le
      (isStrictlyDissipative_penzlA1006 r.2).1 (by simp)
  have h_bdd : BddAbove ((fun r ↦ (maxSingularValue (M r))) '' S) := by
    let e := (finSumFinEquiv (m := 6) (n := 1000)).symm
    let mats1006 : Fin 4 → Matrix (Fin 1006) (Fin 1006) ℂ :=
      fun j ↦ (penzlMats 1000 j).submatrix e e
    have haff (p : Fin 3 → ℝ) : penzlA1006 p = affineParametricMatrix penzlTheta mats1006 p := by
      ext i j; simp [penzlA1006_def, penzlA_eq_affineParametricMatrix, mats1006, e]
    refine ⟨1000 * ‖(1 : Matrix (Fin 1006) (Fin 1006) ℂ)‖ +
        (‖mats1006 0‖ + 20 * ‖mats1006 1‖ + 20 * ‖mats1006 2‖ + 20 * ‖mats1006 3‖), ?_⟩
    rintro _ ⟨r, hr, rfl⟩; dsimp only [M]
    rw [maxSingularValue_def, haff r.2, affineParametricMatrix_def, Fin.sum_univ_four]
    have hr1 : |r.1| ≤ 1000 := abs_le.mpr hr.1; have hp0 : |r.2 0| ≤ 20 := abs_le.mpr (hr.2 0)
    have hp1 : |r.2 1| ≤ 20 := abs_le.mpr (hr.2 1); have hp2 : |r.2 2| ≤ 20 := abs_le.mpr (hr.2 2)
    have hIω : ‖(Complex.I * (r.1 : ℂ)) • (1 : Matrix (Fin 1006) (Fin 1006) ℂ)‖ ≤
        1000 * ‖(1 : Matrix (Fin 1006) (Fin 1006) ℂ)‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
    have hsm (k : Fin 3) (j : Fin 4) : ‖((r.2 k : ℂ) • mats1006 j)‖ ≤ 20 * ‖mats1006 j‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      fin_cases k <;> exact mul_le_mul_of_nonneg_right (by assumption) (norm_nonneg _)
    have ht0 : (penzlTheta 0 r.2 : ℂ) • mats1006 0 = mats1006 0 := by simp [penzlTheta_def]
    have ht1 : (penzlTheta 1 r.2 : ℂ) = (r.2 0 : ℂ) := rfl
    have ht2 : (penzlTheta 2 r.2 : ℂ) = (r.2 1 : ℂ) := rfl
    have ht3 : (penzlTheta 3 r.2 : ℂ) = (r.2 2 : ℂ) := rfl
    rw [ht0, ht1, ht2, ht3]
    linarith [norm_sub_le ((Complex.I * (r.1 : ℂ)) • (1 : Matrix (Fin 1006) (Fin 1006) ℂ))
        (mats1006 0 + (r.2 0 : ℂ) • mats1006 1 + (r.2 1 : ℂ) • mats1006 2 +
          (r.2 2 : ℂ) • mats1006 3), hIω, hsm 0 1, hsm 1 2, hsm 2 3,
      norm_add_le (mats1006 0 + (r.2 0 : ℂ) • mats1006 1 + (r.2 1 : ℂ) • mats1006 2)
        ((r.2 2 : ℂ) • mats1006 3),
      norm_add_le (mats1006 0 + (r.2 0 : ℂ) • mats1006 1) ((r.2 1 : ℂ) • mats1006 2),
      norm_add_le (mats1006 0) ((r.2 0 : ℂ) • mats1006 1)]
  exact ⟨⟨h1_le_inf, h_bdd⟩,
    RBM.errorEstimator_norm_equivalence_chain (b := b) hq (by linarith) h_bdd Φ wTilde,
    norm_toLp_outputTrajectory_sub_galerkin_of_col_le (isStrictlyDissipative_penzlA1006 q.2).2
      penzlB1006 penzlC1006 hΦ hε herr hu⟩

/-! ### 4. Vanishing Diffusion Benchmark -/

/-- Parameter box $[-0.99, 0.99]^2$ for the vanishing diffusion benchmark. -/
def vanishingDiffusionParamSet : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | ∀ k, p k ∈ Set.Icc (-(99 / 100 : ℝ)) (99 / 100)}
theorem vanishingDiffusionParamSet_def : vanishingDiffusionParamSet =
    {p : Fin 2 → ℝ | ∀ k, p k ∈ Set.Icc (-(99 / 100 : ℝ)) (99 / 100)} := by rfl
@[simp, grind =] theorem mem_vanishingDiffusionParamSet_iff {p : Fin 2 → ℝ} :
    p ∈ vanishingDiffusionParamSet ↔ ∀ k, p k ∈ Set.Icc (-(99 / 100 : ℝ)) (99 / 100) := by rfl
/-- Centered 2D matrix discretizing $(1 + p_1 x_i) u_{xx} + (1 + p_2 y_j) u_{yy}$. -/
def vanishingDiffusionA (m : ℕ) (p : Fin 2 → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  -(((Matrix.diagonal fun i ↦ ((1 + p 0 * fdInteriorNode m i : ℝ) : ℂ)) *
      (fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) -
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ
      ((Matrix.diagonal fun j ↦ ((1 + p 1 * fdInteriorNode m j : ℝ) : ℂ)) *
        (fdNegSecondDeriv1D m).map Complex.ofReal))
theorem vanishingDiffusionA_def (m : ℕ) (p : Fin 2 → ℝ) : vanishingDiffusionA m p =
    -(((Matrix.diagonal fun i ↦ ((1 + p 0 * fdInteriorNode m i : ℝ) : ℂ)) *
        (fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) -
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ
        ((Matrix.diagonal fun j ↦ ((1 + p 1 * fdInteriorNode m j : ℝ) : ℂ)) *
          (fdNegSecondDeriv1D m).map Complex.ofReal)) := by rfl
/-- Real scalar coefficient family `(1, p 0, p 1)` for `LTI.vanishingDiffusionA`. -/
def vanishingDiffusionTheta : Fin 3 → (Fin 2 → ℝ) → ℝ := ![fun _ ↦ 1, fun p ↦ p 0, fun p ↦ p 1]
theorem vanishingDiffusionTheta_def :
    vanishingDiffusionTheta = ![fun _ ↦ 1, fun p ↦ p 0, fun p ↦ p 1] := by rfl
/-- Parameter-independent component matrices for `LTI.vanishingDiffusionA`. -/
def vanishingDiffusionMats (m : ℕ) : Fin 3 → Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ![fdLaplacian2D m,
    -(((Matrix.diagonal fun i ↦ (fdInteriorNode m i : ℂ)) *
        (fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)),
    -((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((Matrix.diagonal fun j ↦ (fdInteriorNode m j : ℂ)) *
        (fdNegSecondDeriv1D m).map Complex.ofReal))]
theorem vanishingDiffusionMats_def (m : ℕ) : vanishingDiffusionMats m =
    ![fdLaplacian2D m,
      -(((Matrix.diagonal fun i ↦ (fdInteriorNode m i : ℂ)) *
          (fdNegSecondDeriv1D m).map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)),
      -((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ((Matrix.diagonal fun j ↦ (fdInteriorNode m j : ℂ)) *
          (fdNegSecondDeriv1D m).map Complex.ofReal))] := by rfl
/-- Exact 3-term real-coefficient `LTI.affineParametricMatrix` decomposition of
`LTI.vanishingDiffusionA`. -/
theorem vanishingDiffusionA_eq_affineParametricMatrix (m : ℕ) (p : Fin 2 → ℝ) :
    vanishingDiffusionA m p =
      affineParametricMatrix vanishingDiffusionTheta (vanishingDiffusionMats m) p := by
  have hdiag (r : ℝ) : (Matrix.diagonal fun i : Fin m ↦ ((1 + r * fdInteriorNode m i : ℝ) : ℂ)) =
      1 + (r : ℂ) • Matrix.diagonal fun i ↦ (fdInteriorNode m i : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [affineParametricMatrix_def, Fin.sum_univ_three, vanishingDiffusionA_def, hdiag (p 0),
    hdiag (p 1), Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_kronecker,
    Matrix.smul_kronecker, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.kronecker_add,
    Matrix.kronecker_smul, vanishingDiffusionTheta_def, vanishingDiffusionMats_def,
    fdLaplacian2D_def]
  simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_smul, Matrix.cons_val_one,
    Matrix.cons_val, smul_neg]; abel
/-- Strict nodewise diffusivity lower bound $\frac{1}{100} < 1 + p_k x_i$ on $[-0.99, 0.99]^2$. -/
theorem one_div_100_lt_vanishingDiffusionCoeff (m : ℕ) {p : Fin 2 → ℝ}
    (hp : p ∈ vanishingDiffusionParamSet) (k : Fin 2) (i : Fin m) :
    1 / 100 < 1 + p k * fdInteriorNode m i := by
  rcases eq_or_ne (p k) 0 with h0 | hne
  · rw [h0, zero_mul]; norm_num
  · have hpk : |p k| ≤ 99 / 100 := abs_le.mpr (hp k)
    have hprod : |p k * fdInteriorNode m i| < 99 / 100 := by
      rw [abs_mul]
      exact (mul_lt_mul_of_pos_left (abs_fdInteriorNode_lt_one m i) (abs_pos.mpr hne)).trans_le
        (by rwa [mul_one])
    linarith [(abs_lt.mp hprod).1]
/-- At `p = 0`, `LTI.vanishingDiffusionA m 0` equals `LTI.fdLaplacian2D m`, has numerical range in
$\{\mathrm{Re}(z) \le -4\}$, and is strictly dissipative. -/
theorem re_le_neg_four_vanishingDiffusionA_zero (m : ℕ) :
    vanishingDiffusionA m 0 = fdLaplacian2D m ∧
      (∀ z ∈ (vanishingDiffusionA m 0).numericalRange, z.re ≤ -4) ∧
      (IsStrictlyDissipative (vanishingDiffusionA m 0)) := by
  have heq : vanishingDiffusionA m 0 = fdLaplacian2D m := by
    rw [vanishingDiffusionA_eq_affineParametricMatrix, affineParametricMatrix_def,
      Fin.sum_univ_three, vanishingDiffusionTheta_def, vanishingDiffusionMats_def]; simp
  refine ⟨heq, fun z hz ↦ re_le_neg_four_of_mem_numericalRange_fdLaplacian2D m (heq ▸ hz), ?_⟩
  rw [isStrictlyDissipative_iff]; intro z hz
  linarith [re_le_neg_four_of_mem_numericalRange_fdLaplacian2D m (heq ▸ hz)]
private lemma sqrt_diag_identities {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 1 / 100 < d i) :
    let S : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ)
    let R : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ)
    R * S = 1 ∧ S * R = 1 ∧ R * (Matrix.diagonal fun i ↦ (d i : ℂ)) = S := by
  intro S R
  have hne (i : Fin m) : (Real.sqrt (d i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [hd i])).ne'
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> by_cases hij : i = j
  · subst hij; simp [R, S, inv_mul_cancel₀ (hne i)]
  · simp [R, S, hij]
  · subst hij; simp [R, S, mul_inv_cancel₀ (hne i)]
  · simp [R, S, hij]
  · subst hij
    have hsq : (d i : ℂ) = (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [hd i])]
    simp [R, S, hsq, inv_mul_cancel_left₀ (hne i)]
  · simp [R, S, hij]
private lemma two_div_100_le_re_inner_sqrt_conj_fdNegSecondDeriv1D (m : ℕ) {d : Fin m → ℝ}
    (hd : ∀ i, 1 / 100 < d i) (u : EuclideanSpace ℂ (Fin m)) : (2 / 100 : ℝ) * ‖u‖ ^ 2 ≤
      (⟪u, ((Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ)) *
        (fdNegSecondDeriv1D m).map Complex.ofReal *
        (Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ))).toEuclideanLin u⟫_ℂ).re := by
  let S : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ)
  have hS_herm : S.IsHermitian := by ext i j; by_cases hij : i = j <;> simp [S, hij, eq_comm]
  let w : EuclideanSpace ℂ (Fin m) := S.toEuclideanLin u
  have hadj : ⟪u, (S * (fdNegSecondDeriv1D m).map Complex.ofReal * S).toEuclideanLin u⟫_ℂ =
      ⟪w, ((fdNegSecondDeriv1D m).map Complex.ofReal).toEuclideanLin w⟫_ℂ := by
    have hmul : (S * (fdNegSecondDeriv1D m).map Complex.ofReal * S).toEuclideanLin u =
        S.toEuclideanLin (((fdNegSecondDeriv1D m).map Complex.ofReal).toEuclideanLin w) :=
      WithLp.ofLp_injective 2 (by
        change ((S * _) * S) *ᵥ u.ofLp = S *ᵥ (_ *ᵥ (S *ᵥ u.ofLp))
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec])
    rw [hmul, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hS_herm.eq]
  have hw_sq : (1 / 100 : ℝ) * ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi : w i = (Real.sqrt (d i) : ℂ) * u i := by
      change (S *ᵥ u.ofLp) i = _; simp [S, Matrix.mulVec_diagonal]
    rw [hwi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith [hd i])]
    exact mul_le_mul_of_nonneg_right (hd i).le (sq_nonneg _)
  rw [hadj]; linarith [two_mul_norm_sq_le_re_inner_fdNegSecondDeriv1D m w]
/-- **Parametric Hurwitz stability of `LTI.vanishingDiffusionA`**: across $[-0.99, 0.99]^2$ for
every `m : ℕ`, every complex eigenvalue satisfies $\mathrm{Re}(\mu) \le -\frac{1}{25} < 0$. -/
theorem isParametricHurwitz_vanishingDiffusionA (m : ℕ) :
    IsParametricHurwitz (vanishingDiffusionA m) vanishingDiffusionParamSet := by
  rw [isParametricHurwitz_iff]; intro p hp; rw [isHurwitzMatrix_iff]; intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  have hnot_inj : ¬ Function.Injective
      (vanishingDiffusionA m p - μ • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)).mulVecLin :=
    mt Matrix.mulVec_injective_iff_isUnit.mp fun h ↦ hμ (by simpa [neg_sub] using h.neg)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hv_ker
  let d₀ : Fin m → ℝ := fun i ↦ 1 + p 0 * fdInteriorNode m i
  let d₁ : Fin m → ℝ := fun j ↦ 1 + p 1 * fdInteriorNode m j
  have hd₀ (i : Fin m) : 1 / 100 < d₀ i := one_div_100_lt_vanishingDiffusionCoeff m hp 0 i
  have hd₁ (j : Fin m) : 1 / 100 < d₁ j := one_div_100_lt_vanishingDiffusionCoeff m hp 1 j
  let S₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (d₀ i) : ℂ)
  let R₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (d₀ i))⁻¹ : ℂ)
  let S₁ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (d₁ j) : ℂ)
  let R₁ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun j ↦ ((Real.sqrt (d₁ j))⁻¹ : ℂ)
  obtain ⟨hR₀S₀, hS₀R₀, hR₀D₀⟩ := sqrt_diag_identities hd₀
  obtain ⟨hR₁S₁, hS₁R₁, hR₁D₁⟩ := sqrt_diag_identities hd₁
  let Lc := (fdNegSecondDeriv1D m).map Complex.ofReal; let R := R₀ ⊗ₖ R₁; let S := S₀ ⊗ₖ S₁
  have hSR : S * R = 1 := by
    dsimp only [S, R]; rw [← Matrix.mul_kronecker_mul, hS₀R₀, hS₁R₁, Matrix.one_kronecker_one]
  let H : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
    -((S₀ * Lc * S₀) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) -
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (S₁ * Lc * S₁))
  have hsim : R * vanishingDiffusionA m p * S = H := by
    rw [vanishingDiffusionA_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]
    congr 2
    · dsimp only [R, S]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_assoc R₀, hR₀D₀, Matrix.mul_one, hR₁S₁]
    · dsimp only [R, S]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hR₀S₀, ← Matrix.mul_assoc R₁, hR₁D₁]
  let w := R *ᵥ v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne <| by
    calc v = (S * R) *ᵥ v := by rw [hSR, Matrix.one_mulVec]
      _ = S *ᵥ w := (Matrix.mulVec_mulVec v S R).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hHw : H *ᵥ w = μ • w := by
    rw [← hsim]
    calc (R * vanishingDiffusionA m p * S) *ᵥ (R *ᵥ v)
        = R *ᵥ (vanishingDiffusionA m p *ᵥ ((S * R) *ᵥ v)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = R *ᵥ (μ • v) := by rw [hSR, Matrix.one_mulVec, hv_ker]
      _ = μ • w := Matrix.mulVec_smul R μ v
  obtain ⟨u, hu, hμ_eq⟩ :=
    Matrix.mem_numericalRange_iff.mp (Matrix.mem_numericalRange_of_mulVec_eq_smul hHw hw_ne)
  have hx := re_inner_kronecker_one_ge
    (two_div_100_le_re_inner_sqrt_conj_fdNegSecondDeriv1D m hd₀) u
  have hy := re_inner_one_kronecker_ge
    (two_div_100_le_re_inner_sqrt_conj_fdNegSecondDeriv1D m hd₁) u
  rw [hu, one_pow, mul_one] at hx hy; rw [← hμ_eq]; dsimp only [H]
  rw [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, inner_sub_right,
    inner_neg_right, Complex.sub_re, Complex.neg_re]; linarith

/-! ### 5. Time-Fractional Heat Equation -/

/-- **Unilateral Laplace transform of `MeasureTheory.caputoDeriv` with zero initial state**:
$\mathcal{L}[{}^C D_{0^+}^\alpha u](s) = s^\alpha \mathcal{L}[u](s)$ for $\alpha < 1$,
$\mathrm{Re}(s) > 0$, and $u(0) = 0$. -/
theorem oneSidedLaplace_caputoDeriv_of_zero {α : ℝ} {s : ℂ} {u : ℝ → ℂ}
    (hα : α < 1) (hs : 0 < s.re) (hu0 : u 0 = 0) (hdiff : ∀ t > 0, DifferentiableAt ℝ u t)
    (htend : Filter.Tendsto u (𝓝[>] 0) (𝓝 0))
    (hu : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * u t) (Set.Ioi 0))
    (hu' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv u t) (Set.Ioi 0)) :
    PaleyWiener.oneSidedLaplace (MeasureTheory.caputoDeriv α 0 u) s =
      s ^ (α : ℂ) * PaleyWiener.oneSidedLaplace u s := by
  have hsub := MeasureTheory.oneSidedLaplace_caputoSubstantialDeriv (lam := 0) (z := s) (g := u)
    hα (by simpa using hs) hdiff (hu0 ▸ htend) hu hu'
  have hfn : MeasureTheory.caputoSubstantialDeriv α 0 u = MeasureTheory.caputoDeriv α 0 u :=
    funext (MeasureTheory.caputoSubstantialDeriv_lam_zero α u)
  rwa [hfn, add_zero, hu0, mul_zero, sub_zero] at hsub
/-- **Limit consistency as $\alpha \to 1^-$ on linear profiles**: for $t > 0$,
${}^C D_{0^+}^\alpha (r \mapsto r)(t) \to 1$ as $\alpha \to 1^-$. -/
theorem tendsto_caputoDeriv_id_nhdsWithin_one {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun α : ℝ ↦ MeasureTheory.caputoDeriv α 0 (fun r : ℝ ↦ (r : ℂ)) t)
      (𝓝[<] 1) (𝓝 1) := by
  have hderiv : deriv (fun r : ℝ ↦ (r : ℂ)) = fun _ ↦ (1 : ℂ) :=
    funext fun r ↦ (Complex.ofRealCLM.hasDerivAt (x := r)).deriv
  have hev : (fun α : ℝ ↦ MeasureTheory.caputoDeriv α 0 (fun r : ℝ ↦ (r : ℂ)) t) =ᶠ[𝓝[<] 1]
      fun α : ℝ ↦ ((t ^ (1 - α) / Real.Gamma (2 - α) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : α < 1)
    rw [MeasureTheory.caputoDeriv_def, hderiv,
      MeasureTheory.riemannLiouvilleIntegral_const (by linarith) ht.le (1 : ℂ),
      sub_zero, show 1 - α + 1 = 2 - α by ring, Complex.real_smul, mul_one]
  have hcont_num : ContinuousAt (fun α : ℝ ↦ t ^ (1 - α)) 1 :=
    continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl ht.ne')
  have hcont_den : ContinuousAt (fun α : ℝ ↦ Real.Gamma (2 - α)) 1 :=
    ((Real.differentiableAt_Gamma fun m ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith).continuousAt).comp
      (continuousAt_const.sub continuousAt_id)
  have hG1 : Real.Gamma (2 - 1) = 1 := by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one]
  have hcont : ContinuousAt (fun α : ℝ ↦ ((t ^ (1 - α) / Real.Gamma (2 - α) : ℝ) : ℂ)) 1 :=
    Complex.continuous_ofReal.continuousAt.comp (hcont_num.div hcont_den (by rw [hG1]; norm_num))
  have hval : (((t ^ ((1 : ℝ) - 1) / Real.Gamma (2 - 1) : ℝ)) : ℂ) = 1 := by simp [hG1]
  rw [← hval]; exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
/-- Un-Gamma-normalized Caputo-type integral
$\frac{1}{1 - \alpha} \int_0^t \frac{u'(r)}{(t - r)^\alpha}\,\mathrm{d}r$. -/
def unnormalizedCaputoIntegral (α : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((1 / (1 - α) : ℝ) : ℂ) * ∫ r in Set.Ioo 0 t, deriv u r / ((t - r : ℝ) : ℂ) ^ (α : ℂ)
theorem unnormalizedCaputoIntegral_def (α : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    unnormalizedCaputoIntegral α u t =
      ((1 / (1 - α) : ℝ) : ℂ) * ∫ r in Set.Ioo 0 t, deriv u r / ((t - r : ℝ) : ℂ) ^ (α : ℂ) := by
  rfl
/-- For $\alpha < 1$, `unnormalizedCaputoIntegral α u t` equals $\frac{\Gamma(1 - \alpha)}{1 -
\alpha}$ times `MeasureTheory.caputoDeriv α 0 u t`. -/
theorem unnormalizedCaputoIntegral_eq_mul_caputoDeriv {α : ℝ} (hα1 : α < 1) (u : ℝ → ℂ) (t : ℝ) :
    unnormalizedCaputoIntegral α u t =
      ((Real.Gamma (1 - α) / (1 - α) : ℝ) : ℂ) * MeasureTheory.caputoDeriv α 0 u t := by
  have hG_ne : (Real.Gamma (1 - α) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  rw [unnormalizedCaputoIntegral_def, MeasureTheory.caputoDeriv_def,
    MeasureTheory.riemannLiouvilleIntegral_def]
  have hcongr : (∫ r in Set.Ioo 0 t, ((t - r) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv u r) =
      (Real.Gamma (1 - α) : ℂ)⁻¹ * ∫ r in Set.Ioo 0 t, deriv u r / ((t - r : ℝ) : ℂ) ^ (α : ℂ) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hpow : (((t - r) ^ (1 - α - 1) : ℝ) : ℂ) = (((t - r : ℝ) : ℂ) ^ (α : ℂ))⁻¹ := by
      rw [show 1 - α - 1 = -α by ring, Complex.ofReal_cpow (sub_pos.mpr hr.2).le,
        Complex.ofReal_neg, Complex.cpow_neg]
    rw [Complex.real_smul, Complex.ofReal_div, hpow, div_eq_mul_inv]; ring
  rw [hcongr, ← mul_assoc]; congr 1; push_cast; field_simp [hG_ne]
/-- **Counterexample for un-Gamma-normalized Caputo prefactor**: on $u(t) = 1 - e^{-t}$ at
$\alpha = 1/2$ and $s = 1$, $\mathcal{L}[{}^C D_{0^+}^{1/2} u](1) = 1^{1/2} \mathcal{L}[u](1) =
1/2$, whereas $\mathcal{L}[\mathrm{unnormalizedCaputoIntegral}\,(1/2)\,u](1) = \sqrt{\pi} \neq 1/2$.
-/
theorem erratum_caputo_prefactor_counterexample :
    let u : ℝ → ℂ := fun t : ℝ ↦ 1 - Complex.exp (-(t : ℂ))
    u 0 = 0 ∧ PaleyWiener.oneSidedLaplace u 1 = 1 / 2 ∧
      PaleyWiener.oneSidedLaplace (MeasureTheory.caputoDeriv (1 / 2) 0 u) 1 =
        (1 : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * PaleyWiener.oneSidedLaplace u 1 ∧
      PaleyWiener.oneSidedLaplace (unnormalizedCaputoIntegral (1 / 2) u) 1 =
        (Real.sqrt Real.pi : ℂ) ∧
      PaleyWiener.oneSidedLaplace (unnormalizedCaputoIntegral (1 / 2) u) 1 ≠
        (1 : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * PaleyWiener.oneSidedLaplace u 1 := by
  dsimp only; let u : ℝ → ℂ := fun t : ℝ ↦ 1 - Complex.exp (-(t : ℂ))
  have hu0 : u 0 = 0 := by simp [u]
  have hhasDeriv (t : ℝ) : HasDerivAt u (Complex.exp (-(t : ℂ))) t := by
    have hd : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(r : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).neg.cexp
    exact ((hasDerivAt_const t (1 : ℂ)).fun_sub hd).congr_deriv (by ring)
  have hderiv : deriv u = fun t : ℝ ↦ Complex.exp (-(t : ℂ)) := funext fun t ↦ (hhasDeriv t).deriv
  have hint_exp (w : ℂ) (hw : 0 < w.re) :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ))) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0
  have hi1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * 1) (Set.Ioi 0) := by
    simpa using hint_exp 1 (by norm_num)
  have hi2 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * (Complex.exp (-(1 : ℂ) * (t : ℂ)) * 1))
      (Set.Ioi 0) := (hint_exp 2 (by norm_num)).congr_fun (fun t _ ↦ by
    dsimp only; rw [mul_one, ← Complex.exp_add]; congr 1; ring) measurableSet_Ioi
  have hu_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * u t) (Set.Ioi 0) :=
    (hi1.sub hi2).congr_fun (fun t _ ↦ by dsimp [u]; rw [neg_one_mul]; ring) measurableSet_Ioi
  have hu'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * deriv u t)
      (Set.Ioi 0) := (hint_exp 2 (by norm_num)).congr_fun (fun t _ ↦ by
    dsimp only; rw [hderiv, ← Complex.exp_add]; congr 1; ring) measurableSet_Ioi
  have hLu : PaleyWiener.oneSidedLaplace u 1 = 1 / 2 := by
    have h1 := MeasureTheory.oneSidedLaplace_const_one (z := 1) (by norm_num)
    have h2 := MeasureTheory.oneSidedLaplace_exp_neg_mul 1 (fun _ ↦ (1 : ℂ)) 1
    rw [show (1 : ℂ) + 1 = 2 by norm_num,
      MeasureTheory.oneSidedLaplace_const_one (z := 2) (by norm_num)] at h2
    have hpt : ∀ t : ℝ, Complex.exp (-(1 : ℂ) * (t : ℂ)) * u t =
        Complex.exp (-(1 : ℂ) * (t : ℂ)) * 1 -
          Complex.exp (-(1 : ℂ) * (t : ℂ)) * (Complex.exp (-(1 : ℂ) * (t : ℂ)) * 1) :=
      fun t ↦ by dsimp [u]; rw [neg_one_mul]; ring
    rw [PaleyWiener.oneSidedLaplace_def]; simp_rw [hpt]
    rw [integral_sub hi1 hi2, ← PaleyWiener.oneSidedLaplace_def,
      ← PaleyWiener.oneSidedLaplace_def, h1, h2]; norm_num
  have hcont : Continuous u :=
    continuous_const.sub (Complex.continuous_exp.comp Complex.continuous_ofReal.neg)
  have hcap : PaleyWiener.oneSidedLaplace (MeasureTheory.caputoDeriv (1 / 2) 0 u) 1 =
      (1 : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * PaleyWiener.oneSidedLaplace u 1 :=
    oneSidedLaplace_caputoDeriv_of_zero (by norm_num) (by norm_num) hu0
      (fun t _ ↦ (hhasDeriv t).differentiableAt)
      (by simpa [hu0] using (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto)
      hu_int hu'_int
  have hunnorm_fn : unnormalizedCaputoIntegral (1 / 2) u =
      (((2 * Real.sqrt Real.pi : ℝ) : ℂ)) • MeasureTheory.caputoDeriv (1 / 2) 0 u := by
    ext t; rw [unnormalizedCaputoIntegral_eq_mul_caputoDeriv (by norm_num), Pi.smul_apply,
      smul_eq_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    congr 1; push_cast; ring
  have hunnorm_L : PaleyWiener.oneSidedLaplace (unnormalizedCaputoIntegral (1 / 2) u) 1 =
      (Real.sqrt Real.pi : ℂ) := by
    rw [hunnorm_fn, PaleyWiener.oneSidedLaplace_smul, hcap, Complex.one_cpow, one_mul, hLu]
    push_cast; ring
  have hne : PaleyWiener.oneSidedLaplace (unnormalizedCaputoIntegral (1 / 2) u) 1 ≠
      (1 : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * PaleyWiener.oneSidedLaplace u 1 := by
    rw [hunnorm_L, Complex.one_cpow, one_mul, hLu]; intro heq
    have hreal : Real.sqrt Real.pi = 1 / 2 := by
      have hre := congrArg Complex.re heq; norm_num at hre; exact hre
    have hsq := congrArg (· ^ 2) hreal; rw [Real.sq_sqrt Real.pi_pos.le] at hsq
    linarith [Real.pi_gt_three]
  exact ⟨hu0, hLu, hcap, hunnorm_L, hne⟩
/-- **Imaginary-axis fractional power decomposition**: for $\omega \in \mathbb{R}$ and $\alpha > 0$,
$(i\omega)^\alpha = |\omega|^\alpha \big(\cos(\frac{\alpha \pi}{2}) + i\,\mathrm{sign}(\omega)
\sin(\frac{\alpha \pi}{2})\big)$. -/
theorem cpow_I_mul_ofReal (ω : ℝ) {α : ℝ} (hα : 0 < α) :
    (Complex.I * (ω : ℂ)) ^ (α : ℂ) = ((|ω| ^ α : ℝ) : ℂ) *
      (Real.cos (α * Real.pi / 2) +
        Complex.I * (Real.sign ω : ℂ) * Real.sin (α * Real.pi / 2)) := by
  rcases lt_trichotomy ω 0 with hneg | rfl | hpos
  · have hw_pos : 0 < -ω := neg_pos.mpr hneg
    have hne : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hneg.ne)
    have hrew : Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
    rw [Complex.cpow_def_of_ne_zero hne, hrew,
      Complex.log_ofReal_mul hw_pos (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.log_neg_I, add_mul, Complex.exp_add, abs_of_neg hneg, Real.sign_of_neg hneg]
    have hexp1 : Complex.exp ((Real.log (-ω) : ℂ) * (α : ℂ)) = (((-ω) ^ α : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hw_pos, Complex.ofReal_exp, Complex.ofReal_mul]
    have hexp2 : Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I * (α : ℂ)) =
        Real.cos (α * Real.pi / 2) + Complex.I * ((-1 : ℝ) : ℂ) * Real.sin (α * Real.pi / 2) := by
      rw [show -(Real.pi / 2 : ℂ) * Complex.I * (α : ℂ) =
          ((-(α * Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp1, hexp2]
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα.ne'), Real.zero_rpow hα.ne']
  · have hne : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
    rw [Complex.cpow_def_of_ne_zero hne, mul_comm Complex.I (ω : ℂ),
      Complex.log_ofReal_mul hpos Complex.I_ne_zero, Complex.log_I, add_mul, Complex.exp_add,
      abs_of_pos hpos, Real.sign_of_pos hpos]
    have hexp1 : Complex.exp ((Real.log ω : ℂ) * (α : ℂ)) = ((ω ^ α : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp, Complex.ofReal_mul]
    have hexp2 : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I * (α : ℂ)) =
        Real.cos (α * Real.pi / 2) + Complex.I * ((1 : ℝ) : ℂ) * Real.sin (α * Real.pi / 2) := by
      rw [show (Real.pi / 2 : ℂ) * Complex.I * (α : ℂ) =
          ((α * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hexp1, hexp2]
/-- Fractional frequency-domain pencil matrix $(i\omega)^\alpha I - A$ at $P = (\omega, \alpha)$. -/
def fractionalFreqMatrix {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (P : ℝ × ℝ) :
    Matrix ι ι ℂ := (Complex.I * (P.1 : ℂ)) ^ (P.2 : ℂ) • (1 : Matrix ι ι ℂ) - A
theorem fractionalFreqMatrix_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (P : ℝ × ℝ) :
    fractionalFreqMatrix A P = (Complex.I * (P.1 : ℂ)) ^ (P.2 : ℂ) • (1 : Matrix ι ι ℂ) - A := by
  rfl
@[simp, grind =] theorem fractionalFreqMatrix_apply {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℂ) (P : ℝ × ℝ) (i j : ι) : fractionalFreqMatrix A P i j =
      (Complex.I * (P.1 : ℂ)) ^ (P.2 : ℂ) * (1 : Matrix ι ι ℂ) i j - A i j := by
  simp [fractionalFreqMatrix_def]
/-- Real scalar coefficient family over `Fin 3` for `LTI.fractionalFreqMatrix`. -/
def fractionalFreqTheta : Fin 3 → ℝ × ℝ → ℝ :=
  ![fun P ↦ |P.1| ^ P.2 * Real.cos (P.2 * Real.pi / 2),
    fun P ↦ |P.1| ^ P.2 * Real.sin (P.2 * Real.pi / 2) * Real.sign P.1, fun _ ↦ -1]
theorem fractionalFreqTheta_def : fractionalFreqTheta =
    ![fun P ↦ |P.1| ^ P.2 * Real.cos (P.2 * Real.pi / 2),
      fun P ↦ |P.1| ^ P.2 * Real.sin (P.2 * Real.pi / 2) * Real.sign P.1, fun _ ↦ -1] := by rfl
/-- Parameter-independent matrix triple `(1, I • 1, A)` for `LTI.fractionalFreqMatrix`. -/
def fractionalFreqMats {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) : Fin 3 → Matrix ι ι ℂ :=
  ![1, Complex.I • 1, A]
theorem fractionalFreqMats_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) :
    fractionalFreqMats A = ![1, Complex.I • 1, A] := by rfl
/-- For $P_2 = \alpha > 0$, `LTI.fractionalFreqMatrix A P` equals a 3-term real-coefficient
`LTI.affineParametricMatrix`. -/
theorem fractionalFreqMatrix_eq_affineParametricMatrix {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℂ) {P : ℝ × ℝ} (hα : 0 < P.2) :
    fractionalFreqMatrix A P =
      affineParametricMatrix fractionalFreqTheta (fractionalFreqMats A) P := by
  rw [fractionalFreqMatrix_def, cpow_I_mul_ofReal P.1 hα, affineParametricMatrix_def,
    Fin.sum_univ_three, fractionalFreqTheta_def, fractionalFreqMats_def]; ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]; push_cast; ring
/-- **Minimum singular value lower bound for `LTI.fractionalFreqMatrix`**: on `[Nonempty ι]`, if
$\mathrm{Re}(z) \le -\mu$ on $W(A)$ and $0 < \alpha \le 1$, then
$\mu \le |\omega|^\alpha \cos(\frac{\alpha \pi}{2}) + \mu \le
\sigma_{\min}((i\omega)^\alpha I - A)$. -/
theorem add_le_minSingularValue_fractionalFreqMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} {μ : ℝ} (hA : ∀ z ∈ A.numericalRange, z.re ≤ -μ)
    (ω : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    μ ≤ |ω| ^ α * Real.cos (α * Real.pi / 2) + μ ∧
      |ω| ^ α * Real.cos (α * Real.pi / 2) + μ ≤
        minSingularValue (fractionalFreqMatrix A (ω, α)) := by
  have hcos_nn : 0 ≤ Real.cos (α * Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hterm_nn : 0 ≤ |ω| ^ α * Real.cos (α * Real.pi / 2) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) α) hcos_nn
  refine ⟨by linarith, ?_⟩
  set s : ℂ := (Complex.I * (ω : ℂ)) ^ (α : ℂ)
  have hs_re : s.re = |ω| ^ α * Real.cos (α * Real.pi / 2) := by
    dsimp only [s]; rw [cpow_I_mul_ofReal ω hα0]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, Complex.mul_im]; ring
  let A' : Matrix ι ι ℂ := A - (s.re : ℂ) • 1
  have hA' : ∀ w ∈ A'.numericalRange, w.re ≤ -(s.re + μ) := by
    intro w hw; obtain ⟨u, hu, rfl⟩ := Matrix.mem_numericalRange_iff.mp hw
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
    have hone : (1 : Matrix ι ι ℂ).toEuclideanLin u = u :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
    dsimp only [A']; rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone,
      inner_sub_right, inner_smul_right, huu, mul_one, Complex.sub_re, Complex.ofReal_re]
    linarith [hA _ (Matrix.mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩)]
  have hpencil : fractionalFreqMatrix A (ω, α) =
      (Complex.I * (s.im : ℂ)) • (1 : Matrix ι ι ℂ) - A' := by
    have hs_eq : s = (s.re : ℂ) + Complex.I * (s.im : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im s]
      ring
    ext i j; by_cases hij : i = j
    · subst hij; simp only [fractionalFreqMatrix_apply, A', Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      change s - A i i = Complex.I * (s.im : ℂ) - (A i i - (s.re : ℂ))
      conv_lhs => rw [hs_eq]
      ring
    · simp only [fractionalFreqMatrix_apply, A', Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]; ring
  rw [← hs_re, hpencil]; exact le_minSingularValue_smul_one_sub_of_re_le hA' (by simp)
/-- **Time-fractional 2D heat equation stability bound**: for `m ≥ 1` (`[NeZero m]`), `ω : ℝ`, and
$\alpha \in [\frac{1}{20}, 1]$, $4 \le |\omega|^\alpha \cos(\frac{\alpha \pi}{2}) + 4 \le
\sigma_{\min}((i\omega)^\alpha I - \Delta_h)$. -/
theorem four_le_minSingularValue_fractionalHeat2D (m : ℕ) [NeZero m] (ω : ℝ) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 20 : ℝ) 1) :
    4 ≤ |ω| ^ α * Real.cos (α * Real.pi / 2) + 4 ∧
      |ω| ^ α * Real.cos (α * Real.pi / 2) + 4 ≤
        minSingularValue (fractionalFreqMatrix (fdLaplacian2D m) (ω, α)) ∧
      4 ≤ minSingularValue (fractionalFreqMatrix (fdLaplacian2D m) (ω, α)) := by
  obtain ⟨h1, h2⟩ := add_le_minSingularValue_fractionalFreqMatrix
    (fun _ hz ↦ re_le_neg_four_of_mem_numericalRange_fdLaplacian2D m hz) ω
    (by linarith [hα.1]) hα.2
  exact ⟨h1, h2, h1.trans h2⟩

end LTI
end Papers.arxiv_2512_23814
end
