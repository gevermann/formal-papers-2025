module

/-
Source paper attribution (adapted work):
Title: Generalized rational Prony and Bernoulli methods
Creators: Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, Péter Kovács
Source: arXiv:2510.03510 (2025-10-03 staged source; metadata offline),
  https://arxiv.org/abs/2510.03510
Copyright: Copyright © 2025 Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor,
  and Péter Kovács (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
Modifications: Adapted into an AI-generated Lean 4 formalization with module documentation.
Non-endorsement: The original authors do not endorse this formalization or its modifications.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem

/-!
# Reproducing Kernel Parameter Recovery and Finite Legendre RKHS

Formalizes Section 5.3 ("Recovering the parameters of reproducing kernels") of Dózsa, Voigt,
Szabó, Bokor, and Kovács, *Generalized rational Prony and Bernoulli methods* (`arXiv:2510.03510`):

1. **Compact-domain RKHS Prony signals and evaluation schemes**: existence of strict norm bounds
   on compact subsets `S ⊆ ℂ`, finite linear combinations of reproducing kernel sections
   `rkhsPronySignal`, and exact evaluation of the `ℂ`-linear inner-product functional
   `f ↦ ⟪p m, f⟫_ℂ` on `rkhsPronySignal`.
2. **Finite-dimensional Legendre polynomial RKHS on `[-1, 1]`**: the orthonormal Legendre
   system `legendreOrthonormal`, the Hilbert space `LegendrePolySpace N` of complex polynomials
   of degree at most `N` equipped with the $L^2([-1, 1])$ inner product and genuine
   `RKHS ℂ (LegendrePolySpace N) (Set.Icc (-1 : ℝ) 1) ℂ` instance, its `OrthonormalBasis`,
   the reproducing kernel formula `kernel_legendrePolySpace_eq`, and scaled-monomial testing.
3. **Christoffel–Darboux closed form**: exact closed form for the truncated Legendre kernel
   `∑ k < N + 1, legendreOrthonormal k x * legendreOrthonormal k y`.
4. **Benchmark construction ($N = 512, M = 30$)**: equidistant nodes `benchmarkNodes` in
   `[-0.9, -0.7]`, injectivity, exact moment evaluation at $C = 2$, and linear independence of
   the corresponding kernel sections in `LegendrePolySpace 512`.

## Main declarations

* `Papers.arxiv_2510_03510.exists_bound_of_isCompact`,
  `Papers.arxiv_2510_03510.rkhsPronySignal`, `Papers.arxiv_2510_03510.rkhsPronySignal_def`,
  `Papers.arxiv_2510_03510.rkhsPronySignal_apply`,
  `Papers.arxiv_2510_03510.rkhsPronySignal_mem_sampleSubspace`,
  `Papers.arxiv_2510_03510.rkhsEvalFunctional`,
  `Papers.arxiv_2510_03510.rkhsEvalFunctional_apply`,
  `Papers.arxiv_2510_03510.eval_rkhsPronySignal_inner`,
  `Papers.arxiv_2510_03510.eval_rkhsPronySignal_inner_real`,
  `Papers.arxiv_2510_03510.rkhsEvalFunctional_kerFun`,
  `Papers.arxiv_2510_03510.rkhsEvalFunctional_rkhsPronySignal`,
  `Papers.arxiv_2510_03510.rkhsEvalFunctional_rkhsPronySignal_real`.
* `Papers.arxiv_2510_03510.legendreOrthonormal`,
  `Papers.arxiv_2510_03510.legendreOrthonormal_def`,
  `Papers.arxiv_2510_03510.legendreOrthonormal_apply`,
  `Papers.arxiv_2510_03510.continuous_legendreOrthonormal`,
  `Papers.arxiv_2510_03510.integral_legendreOrthonormal_mul`.
* `Papers.arxiv_2510_03510.LegendrePolySpace`, `Papers.arxiv_2510_03510.legendrePolyEquiv`,
  `Papers.arxiv_2510_03510.legendrePolySpace_inner_def`,
  `Papers.arxiv_2510_03510.legendrePolySpace_apply`,
  `Papers.arxiv_2510_03510.finrank_legendrePolySpace`,
  `Papers.arxiv_2510_03510.finrank_legendrePolySpace_ne`,
  `Papers.arxiv_2510_03510.legendreBasisVec`, `Papers.arxiv_2510_03510.legendreBasisVec_apply`,
  `Papers.arxiv_2510_03510.orthonormal_legendreBasisVec`,
  `Papers.arxiv_2510_03510.legendreOrthonormalBasis`,
  `Papers.arxiv_2510_03510.coe_legendreOrthonormalBasis`,
  `Papers.arxiv_2510_03510.kernel_legendrePolySpace_eq`,
  `Papers.arxiv_2510_03510.monomialDiv_mem_legendrePolySpace`,
  `Papers.arxiv_2510_03510.monomialVec`, `Papers.arxiv_2510_03510.monomialVec_apply`,
  `Papers.arxiv_2510_03510.eval_legendrePolySpace_signal`.
* `Papers.arxiv_2510_03510.christoffelDarboux_legendre`,
  `Papers.arxiv_2510_03510.christoffelDarboux_legendrePolySpace_kernel`.
* `Papers.arxiv_2510_03510.benchmarkNodes`, `Papers.arxiv_2510_03510.benchmarkNodes_val`,
  `Papers.arxiv_2510_03510.benchmarkNodes_injective`,
  `Papers.arxiv_2510_03510.eval_legendrePolySpace_benchmark`,
  `Papers.arxiv_2510_03510.norm_eval_legendrePolySpace_benchmark_le`,
  `Papers.arxiv_2510_03510.linearIndependent_kerFun_of_injective`,
  `Papers.arxiv_2510_03510.linearIndependent_kerFun_benchmarkNodes`.

## Source correspondence

* `arxiv_version.tex` (Section 5.3, lines 886–955):
  - Eq. `\eqref{eq:rkhsPronySig}`: `Papers.arxiv_2510_03510.rkhsPronySignal`,
    `Papers.arxiv_2510_03510.rkhsPronySignal_apply`.
  - Line 903: `Papers.arxiv_2510_03510.exists_bound_of_isCompact`.
  - Eq. `\eqref{eq:rkhseval}` and line 929: `Papers.arxiv_2510_03510.rkhsEvalFunctional`,
    `Papers.arxiv_2510_03510.eval_rkhsPronySignal_inner`,
    `Papers.arxiv_2510_03510.eval_rkhsPronySignal_inner_real`,
    `Papers.arxiv_2510_03510.rkhsEvalFunctional_kerFun`,
    `Papers.arxiv_2510_03510.rkhsEvalFunctional_rkhsPronySignal`,
    `Papers.arxiv_2510_03510.rkhsEvalFunctional_rkhsPronySignal_real`.
  - Eq. `\eqref{eq:finiteKer}` and lines 915–921: `Papers.arxiv_2510_03510.legendreOrthonormal`,
    `Papers.arxiv_2510_03510.integral_legendreOrthonormal_mul`,
    `Papers.arxiv_2510_03510.LegendrePolySpace`,
    `Papers.arxiv_2510_03510.legendreOrthonormalBasis`,
    `Papers.arxiv_2510_03510.finrank_legendrePolySpace`,
    `Papers.arxiv_2510_03510.finrank_legendrePolySpace_ne`,
    `Papers.arxiv_2510_03510.kernel_legendrePolySpace_eq`,
    `Papers.arxiv_2510_03510.monomialVec`,
    `Papers.arxiv_2510_03510.eval_legendrePolySpace_signal`,
    `Papers.arxiv_2510_03510.christoffelDarboux_legendre`,
    `Papers.arxiv_2510_03510.christoffelDarboux_legendrePolySpace_kernel`.
  - Lines 922–931: `Papers.arxiv_2510_03510.benchmarkNodes`,
    `Papers.arxiv_2510_03510.benchmarkNodes_injective`,
    `Papers.arxiv_2510_03510.eval_legendrePolySpace_benchmark`,
    `Papers.arxiv_2510_03510.norm_eval_legendrePolySpace_benchmark_le`,
    `Papers.arxiv_2510_03510.linearIndependent_kerFun_benchmarkNodes`.

## Formalization Notes

* In `arXiv:2510.03510` (Section 5.3, line 890), the reproducing kernel signature is printed as
  `K : \mathfrak{H} \times \mathfrak{H} \to \mathbb{C}` rather than
  `K : \mathcal{X} \times \mathcal{X} \to \mathbb{C}`.
* At line 906, `\mathcal{F}_m f := \langle f, p_m \rangle_{\mathfrak{H}}` places `f` in the first
  slot while using `\langle K_y, f \rangle_{\mathfrak{H}} = f(y)` (linear in the second slot) at
  line 894 and pulling `c_k` out `\mathbb{C}`-linearly without conjugation at line 929. To remain
  `\mathbb{C}`-linear in `f`, we define `\mathcal{F}_m f := \langle p_m, f \rangle_{\mathfrak{H}}`,
  yielding `\sum c_k \overline{(\lambda_k / C)^m}` in general and `\sum c_k (\lambda_k / C)^m`
  when `\lambda_k` and `C` are real.
* At line 915, the span of `\pi_0, \ldots, \pi_N` (polynomials of degree at most `N`) is referred
  to as an `N`-dimensional RKHS; its dimension is `N + 1` (`finrank_legendrePolySpace`), and the
  summation index in Eq. `\eqref{eq:finiteKer}` (line 918) is printed as `n = 0` on `\pi_k`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_03510

open ComplexConjugate MeasureTheory
open scoped InnerProductSpace

/-! ### 1. General Compact-Domain RKHS Evaluation Scheme -/

section CompactRKHS

/-- Every compact subset `S ⊆ ℂ` admits a strictly positive strict norm bound `C > 0`. -/
theorem exists_bound_of_isCompact {S : Set ℂ} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ‖x‖ < C := by
  obtain ⟨C, hC_pos, hC_sub⟩ := hS.isBounded.subset_ball_lt 0 0
  exact ⟨C, hC_pos, fun x hx ↦ by simpa [Metric.mem_ball, dist_zero_right] using hC_sub hx⟩

section EvalFunctional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Continuous `ℂ`-linear inner-product functional `f ↦ ⟪p m, f⟫_ℂ` generated by `p : ℕ → H`. -/
def rkhsEvalFunctional (p : ℕ → H) (m : ℕ) : H →L[ℂ] ℂ :=
  innerSL ℂ (p m)

/-- Evaluation formula for `Papers.arxiv_2510_03510.rkhsEvalFunctional`. -/
@[simp]
theorem rkhsEvalFunctional_apply (p : ℕ → H) (m : ℕ) (f : H) :
    rkhsEvalFunctional p m f = ⟪p m, f⟫_ℂ :=
  rfl

end EvalFunctional

section Signals

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Finite linear combination of scalar reproducing kernel sections
`∑ k : Fin M, c k • RKHS.kerFun H (poles k) 1` in a complex RKHS `H` on `X`. -/
def rkhsPronySignal {M : ℕ} (c : Fin M → ℂ) (poles : Fin M → X) : H :=
  ∑ k : Fin M, c k • RKHS.kerFun H (poles k) 1

/-- Definitional formula for `Papers.arxiv_2510_03510.rkhsPronySignal`. -/
theorem rkhsPronySignal_def {M : ℕ} (c : Fin M → ℂ) (poles : Fin M → X) :
    rkhsPronySignal (H := H) c poles = ∑ k : Fin M, c k • RKHS.kerFun H (poles k) 1 :=
  rfl

/-- Pointwise evaluation of a reproducing-kernel Prony signal `rkhsPronySignal c poles` at `x`:
`f x = ∑ k, c k * RKHS.kernel H x (poles k) 1`. -/
@[simp]
theorem rkhsPronySignal_apply {M : ℕ} (c : Fin M → ℂ) (poles : Fin M → X) (x : X) :
    rkhsPronySignal (H := H) c poles x = ∑ k : Fin M, c k * RKHS.kernel H x (poles k) 1 := by
  rw [rkhsPronySignal_def, ← RKHS.eval_apply]
  simp only [map_sum, map_smul, RKHS.eval_apply, RKHS.kerFun_apply, smul_eq_mul]

/-- Every `rkhsPronySignal c poles` belongs to the finite-sample kernel span
`RKHS.sampleSubspace H poles`. -/
theorem rkhsPronySignal_mem_sampleSubspace {M : ℕ} (c : Fin M → ℂ) (poles : Fin M → X) :
    rkhsPronySignal (H := H) c poles ∈ RKHS.sampleSubspace H poles := by
  rw [rkhsPronySignal_def]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (RKHS.kerFun_one_mem_sampleSubspace poles k)

end Signals

variable {S : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [RKHS ℂ H S ℂ]

/-- Applying `f ↦ ⟪p m, f⟫_ℂ` to `rkhsPronySignal c poles` when `(p m) x = ((x : ℂ) / C) ^ m`
yields `∑ k, c k * starRingEnd ℂ (((poles k : ℂ) / C) ^ m)`. -/
theorem eval_rkhsPronySignal_inner {M : ℕ} (c : Fin M → ℂ) (poles : Fin M → S)
    (p : ℕ → H) (C : ℂ) (hp : ∀ m (x : S), (p m) x = ((x : ℂ) / C) ^ m) (m : ℕ) :
    ⟪p m, rkhsPronySignal (H := H) c poles⟫_ℂ =
      ∑ k : Fin M, c k * starRingEnd ℂ (((poles k : ℂ) / C) ^ m) := by
  rw [rkhsPronySignal_def, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply, one_mul, hp m (poles k)]

/-- Real-pole specialization of `Papers.arxiv_2510_03510.eval_rkhsPronySignal_inner`: when every
node in `poles` has zero imaginary part and `C : ℝ`, conjugation vanishes and `⟪p m, rkhsPronySignal
c poles⟫_ℂ`
equals `∑ k, c k * (((poles k : ℂ) / (C : ℂ)) ^ m)`. -/
theorem eval_rkhsPronySignal_inner_real {M : ℕ} (c : Fin M → ℂ) (poles : Fin M → S)
    (p : ℕ → H) (C : ℝ) (hp : ∀ m (x : S), (p m) x = ((x : ℂ) / (C : ℂ)) ^ m)
    (him : ∀ k : Fin M, ((poles k : ℂ)).im = 0) (m : ℕ) :
    ⟪p m, rkhsPronySignal (H := H) c poles⟫_ℂ =
      ∑ k : Fin M, c k * ((poles k : ℂ) / (C : ℂ)) ^ m := by
  rw [eval_rkhsPronySignal_inner c poles p (C : ℂ) hp m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hreal : (poles k : ℂ) = (((poles k : ℂ).re : ℝ) : ℂ) :=
    Complex.ext rfl (him k)
  rw [hreal, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.conj_ofReal]

/-- Evaluating `rkhsEvalFunctional p m` on a single reproducing kernel section
`RKHS.kerFun H x 1` when `(p m) x = ((x : ℂ) / C) ^ m` yields
`starRingEnd ℂ ((x.1 / C) ^ m)`. -/
theorem rkhsEvalFunctional_kerFun (p : ℕ → H) (C : ℂ)
    (hp : ∀ m (x : S), (p m) x = ((x : ℂ) / C) ^ m) (m : ℕ) (x : S) :
    rkhsEvalFunctional p m (RKHS.kerFun H x 1) = starRingEnd ℂ ((x.1 / C) ^ m) := by
  rw [rkhsEvalFunctional_apply, RKHS.inner_kerFun, RCLike.inner_apply, one_mul, hp m x]

/-- Applying `rkhsEvalFunctional p m` to `rkhsPronySignal c poles` when
`(p m) x = ((x : ℂ) / C) ^ m` yields `∑ k, c k * starRingEnd ℂ ((poles k).1 / C) ^ m`. -/
theorem rkhsEvalFunctional_rkhsPronySignal {M : ℕ} (c : Fin M → ℂ) (poles : Fin M → S)
    (p : ℕ → H) (C : ℂ) (hp : ∀ m (x : S), (p m) x = ((x : ℂ) / C) ^ m) (m : ℕ) :
    rkhsEvalFunctional p m (rkhsPronySignal (H := H) c poles) =
      ∑ k : Fin M, c k * starRingEnd ℂ ((poles k).1 / C) ^ m := by
  rw [rkhsEvalFunctional_apply, eval_rkhsPronySignal_inner c poles p C hp m]
  simp only [map_pow]

/-- Real-pole specialization of `rkhsEvalFunctional_rkhsPronySignal`: when every node in `poles`
has zero imaginary part and `C : ℝ`, `rkhsEvalFunctional p m (rkhsPronySignal c poles)` equals
`∑ k, c k * (((poles k).1 : ℂ) / (C : ℂ)) ^ m`. -/
theorem rkhsEvalFunctional_rkhsPronySignal_real {M : ℕ} (c : Fin M → ℂ) (poles : Fin M → S)
    (p : ℕ → H) (C : ℝ) (hp : ∀ m (x : S), (p m) x = ((x : ℂ) / (C : ℂ)) ^ m)
    (him : ∀ k : Fin M, ((poles k : ℂ)).im = 0) (m : ℕ) :
    rkhsEvalFunctional p m (rkhsPronySignal (H := H) c poles) =
      ∑ k : Fin M, c k * (((poles k).1 : ℂ) / (C : ℂ)) ^ m := by
  rw [rkhsEvalFunctional_apply]
  exact eval_rkhsPronySignal_inner_real c poles p C hp him m

end CompactRKHS

/-! ### 2. Finite-Dimensional Legendre Polynomial RKHS on `[-1, 1]` -/

section LegendreOrthonormal

/-- The `k`-th $L^2([-1, 1])$-orthonormal Legendre polynomial function
`π_k(x) = √((2k + 1) / 2) P_k(x)`. -/
def legendreOrthonormal (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((2 * (k : ℝ) + 1) / 2) * (Polynomial.legendre k).eval x

/-- Definitional formula for `Papers.arxiv_2510_03510.legendreOrthonormal`. -/
theorem legendreOrthonormal_def (k : ℕ) :
    legendreOrthonormal k =
      fun x ↦ Real.sqrt ((2 * (k : ℝ) + 1) / 2) * (Polynomial.legendre k).eval x :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2510_03510.legendreOrthonormal`. -/
@[simp]
theorem legendreOrthonormal_apply (k : ℕ) (x : ℝ) :
    legendreOrthonormal k x =
      Real.sqrt ((2 * (k : ℝ) + 1) / 2) * (Polynomial.legendre k).eval x :=
  rfl

/-- Every `legendreOrthonormal k` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_legendreOrthonormal (k : ℕ) : Continuous (legendreOrthonormal k) :=
  continuous_const.mul (Polynomial.legendre k).continuous

/-- $L^2([-1, 1])$-orthonormality of `Papers.arxiv_2510_03510.legendreOrthonormal`. -/
theorem integral_legendreOrthonormal_mul (m k : ℕ) :
    ∫ t in (-1 : ℝ)..1, legendreOrthonormal m t * legendreOrthonormal k t =
      if m = k then 1 else 0 := by
  rw [show (fun t : ℝ ↦ legendreOrthonormal m t * legendreOrthonormal k t) =
      fun t ↦ (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (k : ℝ) + 1) / 2)) *
        ((Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t) by
        ext t; simp only [legendreOrthonormal_apply]; ring,
    intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  split_ifs with hmk
  · subst hmk
    have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) / 2 := by positivity
    rw [Real.mul_self_sqrt hpos.le]
    have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  · simp

end LegendreOrthonormal

section LegendreSpace

/-- Complex polynomial space of degree at most `N`, equipped with the genuine $L^2([-1, 1])$
inner product `⟪u, v⟫_ℂ = ∫ t in (-1 : ℝ)..1, star (u(t)) * v(t)`. -/
@[ext]
structure LegendrePolySpace (N : ℕ) where
  /-- Underlying complex polynomial of degree strictly less than `N + 1`. -/
  poly : Polynomial.degreeLT ℂ (N + 1)

/-- Zero polynomial in `LegendrePolySpace N`. -/
instance (N : ℕ) : Zero (LegendrePolySpace N) := ⟨⟨0⟩⟩
/-- Addition in `LegendrePolySpace N`. -/
instance (N : ℕ) : Add (LegendrePolySpace N) := ⟨fun u v ↦ ⟨u.poly + v.poly⟩⟩
/-- Negation in `LegendrePolySpace N`. -/
instance (N : ℕ) : Neg (LegendrePolySpace N) := ⟨fun u ↦ ⟨-u.poly⟩⟩
/-- Subtraction in `LegendrePolySpace N`. -/
instance (N : ℕ) : Sub (LegendrePolySpace N) := ⟨fun u v ↦ ⟨u.poly - v.poly⟩⟩
/-- Natural-number scalar multiplication in `LegendrePolySpace N`. -/
instance (N : ℕ) : SMul ℕ (LegendrePolySpace N) := ⟨fun n u ↦ ⟨n • u.poly⟩⟩
/-- Integer scalar multiplication in `LegendrePolySpace N`. -/
instance (N : ℕ) : SMul ℤ (LegendrePolySpace N) := ⟨fun n u ↦ ⟨n • u.poly⟩⟩
/-- Complex scalar multiplication in `LegendrePolySpace N`. -/
instance (N : ℕ) : SMul ℂ (LegendrePolySpace N) := ⟨fun a u ↦ ⟨a • u.poly⟩⟩

/-- Additive commutative group structure on `LegendrePolySpace N`. -/
instance (N : ℕ) : AddCommGroup (LegendrePolySpace N) where
  add_assoc u v w := by ext1; exact add_assoc u.poly v.poly w.poly
  zero_add u := by ext1; exact zero_add u.poly
  add_zero u := by ext1; exact add_zero u.poly
  nsmul := (· • ·)
  nsmul_zero u := by ext1; exact zero_nsmul u.poly
  nsmul_succ n u := by ext1; exact succ_nsmul u.poly n
  zsmul := (· • ·)
  zsmul_zero' u := by ext1; exact zero_zsmul u.poly
  zsmul_succ' n u := by
    ext1
    exact (inferInstance : AddCommGroup (Polynomial.degreeLT ℂ (N + 1))).zsmul_succ' n u.poly
  zsmul_neg' n u := by
    ext1
    exact (inferInstance : AddCommGroup (Polynomial.degreeLT ℂ (N + 1))).zsmul_neg' n u.poly
  neg_add_cancel u := by ext1; exact neg_add_cancel u.poly
  add_comm u v := by ext1; exact add_comm u.poly v.poly
  sub_eq_add_neg u v := by ext1; exact sub_eq_add_neg u.poly v.poly

/-- Complex vector space structure on `LegendrePolySpace N`. -/
instance (N : ℕ) : Module ℂ (LegendrePolySpace N) where
  one_smul u := by ext1; exact one_smul ℂ u.poly
  mul_smul a b u := by ext1; exact mul_smul a b u.poly
  smul_zero a := by ext1; exact smul_zero a
  smul_add a u v := by ext1; exact smul_add a u.poly v.poly
  add_smul a b u := by ext1; exact add_smul a b u.poly
  zero_smul u := by ext1; exact zero_smul ℂ u.poly

private lemma legendrePolySpace_poly_add {N : ℕ} (u v : LegendrePolySpace N) :
    (u + v).poly = u.poly + v.poly := rfl

private lemma legendrePolySpace_poly_smul {N : ℕ} (a : ℂ) (u : LegendrePolySpace N) :
    (a • u).poly = a • u.poly := rfl

/-- Linear equivalence between `LegendrePolySpace N` and `Polynomial.degreeLT ℂ (N + 1)`. -/
def legendrePolyEquiv (N : ℕ) : LegendrePolySpace N ≃ₗ[ℂ] Polynomial.degreeLT ℂ (N + 1) where
  toFun := LegendrePolySpace.poly
  invFun p := ⟨p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `LegendrePolySpace N` is finite-dimensional over `ℂ`. -/
instance (N : ℕ) : FiniteDimensional ℂ (LegendrePolySpace N) :=
  Module.Finite.equiv ((legendrePolyEquiv N).trans (Polynomial.degreeLTEquiv ℂ (N + 1))).symm

/-- Dimension of `LegendrePolySpace N` over `ℂ` equals `N + 1`. -/
theorem finrank_legendrePolySpace (N : ℕ) :
    Module.finrank ℂ (LegendrePolySpace N) = N + 1 := by
  rw [((legendrePolyEquiv N).trans (Polynomial.degreeLTEquiv ℂ (N + 1))).finrank_eq,
    Module.finrank_fin_fun]

/-- Dimension of `LegendrePolySpace N` over `ℂ` is `N + 1`, hence never `N`. -/
theorem finrank_legendrePolySpace_ne (N : ℕ) :
    Module.finrank ℂ (LegendrePolySpace N) ≠ N := by
  rw [finrank_legendrePolySpace]
  omega

/-- Genuine $L^2([-1, 1])$ inner product on `LegendrePolySpace N`. -/
instance instInnerLegendrePolySpace (N : ℕ) : Inner ℂ (LegendrePolySpace N) where
  inner u v :=
    ∫ t in (-1 : ℝ)..1, star (u.poly.1.eval (t : ℂ)) * v.poly.1.eval (t : ℂ)

/-- Definitional formula for the $L^2([-1, 1])$ inner product on `LegendrePolySpace N`. -/
theorem legendrePolySpace_inner_def (N : ℕ) (u v : LegendrePolySpace N) :
    ⟪u, v⟫_ℂ = ∫ t in (-1 : ℝ)..1, star (u.poly.1.eval (t : ℂ)) * v.poly.1.eval (t : ℂ) :=
  rfl

private lemma continuous_eval_ofReal (p : Polynomial ℂ) :
    Continuous (fun t : ℝ ↦ p.eval (t : ℂ)) :=
  p.continuous.comp Complex.continuous_ofReal

private lemma intervalIntegrable_poly_mul {p q : Polynomial ℂ} :
    IntervalIntegrable (fun t : ℝ ↦ star (p.eval (t : ℂ)) * q.eval (t : ℂ)) volume (-1) 1 :=
  ((continuous_star.comp (continuous_eval_ofReal p)).mul
    (continuous_eval_ofReal q)).intervalIntegrable (-1) 1

private lemma eq_zero_of_eval_Icc_eq_zero {N : ℕ} {p : Polynomial ℂ}
    (hp : p ∈ Polynomial.degreeLT ℂ (N + 1))
    (hzero : ∀ x : Set.Icc (-1 : ℝ) 1, p.eval (x.1 : ℂ) = 0) : p = 0 := by
  let nodes : Fin (N + 1) → ℂ := fun k ↦ (((k.1 : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ)
  have hinj : Function.Injective nodes := by
    intro i j hij
    have hre : (i.1 : ℝ) / ((N : ℝ) + 1) = (j.1 : ℝ) / ((N : ℝ) + 1) :=
      Complex.ofReal_injective hij
    have hpos : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hnat : (i.1 : ℝ) = (j.1 : ℝ) := (div_left_inj₀ hpos).mp hre
    exact Fin.ext (Nat.cast_injective hnat)
  have heval : ∀ k : Fin (N + 1), p.eval (nodes k) = 0 := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk1 : (k.1 : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (Nat.le_of_lt k.2)
    have hmem : ((k.1 : ℝ) / ((N : ℝ) + 1)) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg hk0 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)],
        (div_le_one (by positivity)).mpr hk1⟩
    exact hzero ⟨_, hmem⟩
  by_cases hp0 : p = 0
  · exact hp0
  · have hdeg : p.natDegree < Fintype.card (Fin (N + 1)) := by
      rw [Fintype.card_fin]
      exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp)
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj heval hdeg

/-- $L^2([-1, 1])$ normed additive commutative group structure on `LegendrePolySpace N`. -/
instance (N : ℕ) : NormedAddCommGroup (LegendrePolySpace N) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (LegendrePolySpace N) _ _ _
    { inner := inner ℂ
      conj_inner_symm := fun u v ↦ by
        change starRingEnd ℂ ⟪v, u⟫_ℂ = ⟪u, v⟫_ℂ
        rw [legendrePolySpace_inner_def, legendrePolySpace_inner_def,
          intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num), ← integral_conj]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        simp only [map_mul, Complex.star_def, starRingEnd_self_apply, mul_comm]
      re_inner_nonneg := fun u ↦ by
        change 0 ≤ (⟪u, u⟫_ℂ).re
        rw [legendrePolySpace_inner_def,
          show (fun t : ℝ ↦ star (u.poly.1.eval (t : ℂ)) * u.poly.1.eval (t : ℂ)) =
            fun t : ℝ ↦ ((‖u.poly.1.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) by
              ext t
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow],
          intervalIntegral.integral_ofReal, Complex.ofReal_re]
        exact intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ sq_nonneg _
      definite := fun u hu ↦ by
        have hu' : ⟪u, u⟫_ℂ = 0 := hu
        have hre : ∫ t in (-1 : ℝ)..1, ‖u.poly.1.eval (t : ℂ)‖ ^ 2 = 0 := by
          have h0 := congrArg Complex.re hu'
          rw [legendrePolySpace_inner_def,
            show (fun t : ℝ ↦ star (u.poly.1.eval (t : ℂ)) * u.poly.1.eval (t : ℂ)) =
              fun t : ℝ ↦ ((‖u.poly.1.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) by
                ext t
                rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  Complex.ofReal_pow],
            intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.zero_re] at h0
          exact h0
        ext1
        apply Subtype.ext
        refine eq_zero_of_eval_Icc_eq_zero u.poly.2 fun x ↦ ?_
        by_contra hx
        have hpos : 0 < ∫ t in (-1 : ℝ)..1, ‖u.poly.1.eval (t : ℂ)‖ ^ 2 :=
          intervalIntegral.integral_pos (by norm_num)
            ((continuous_eval_ofReal u.poly.1).norm.pow 2).continuousOn
            (fun t _ ↦ sq_nonneg _)
            ⟨x.1, x.2, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hx)⟩
        linarith
      add_left := fun u v w ↦ by
        change ⟪u + v, w⟫_ℂ = ⟪u, w⟫_ℂ + ⟪v, w⟫_ℂ
        simp only [legendrePolySpace_inner_def, legendrePolySpace_poly_add, Submodule.coe_add,
          Polynomial.eval_add, star_add, add_mul]
        exact intervalIntegral.integral_add intervalIntegrable_poly_mul intervalIntegrable_poly_mul
      smul_left := fun u v r ↦ by
        change ⟪r • u, v⟫_ℂ = starRingEnd ℂ r * ⟪u, v⟫_ℂ
        simp only [legendrePolySpace_inner_def, legendrePolySpace_poly_smul, Submodule.coe_smul,
          Polynomial.eval_smul, smul_eq_mul, star_mul', mul_assoc, RCLike.star_def]
        exact intervalIntegral.integral_const_mul _ _ }

/-- $L^2([-1, 1])$ complex inner product space structure on `LegendrePolySpace N`. -/
instance (N : ℕ) : InnerProductSpace ℂ (LegendrePolySpace N) :=
  InnerProductSpace.ofCore _

/-- Completeness of the finite-dimensional Hilbert space `LegendrePolySpace N`. -/
instance (N : ℕ) : CompleteSpace (LegendrePolySpace N) :=
  FiniteDimensional.completeSpace ℂ (LegendrePolySpace N)

/-- Genuine reproducing kernel Hilbert space structure on `LegendrePolySpace N` over
`Set.Icc (-1 : ℝ) 1` via polynomial evaluation `u ↦ fun x ↦ u.poly.1.eval (x.1 : ℂ)`. -/
instance instRKHSLegendrePolySpace (N : ℕ) :
    RKHS ℂ (LegendrePolySpace N) (Set.Icc (-1 : ℝ) 1) ℂ where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    ({ toFun := fun u : LegendrePolySpace N ↦ u.poly.1.eval (x.1 : ℂ)
       map_add' := fun u v ↦ by simp [legendrePolySpace_poly_add]
       map_smul' := fun a u ↦ by simp [legendrePolySpace_poly_smul] } :
        LegendrePolySpace N →ₗ[ℂ] ℂ).toContinuousLinearMap
  coeCLM_injective u v huv := by
    have hsub : u.poly - v.poly = 0 := Subtype.ext <|
      eq_zero_of_eval_Icc_eq_zero (u.poly - v.poly).2 fun x ↦ by
        have hx := congrFun huv x
        simp only [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk] at hx
        simp only [Submodule.coe_sub, Polynomial.eval_sub, hx, sub_self]
    ext1
    exact sub_eq_zero.mp hsub

/-- Pointwise evaluation of an element of `LegendrePolySpace N` on `[-1, 1]`. -/
theorem legendrePolySpace_apply {N : ℕ} (u : LegendrePolySpace N) (x : Set.Icc (-1 : ℝ) 1) :
    u x = u.poly.1.eval (x.1 : ℂ) := by
  rfl

/-- The `k`-th orthonormal Legendre polynomial as a vector in `LegendrePolySpace N` for
`k : Fin (N + 1)`. -/
def legendreBasisVec (N : ℕ) (k : Fin (N + 1)) : LegendrePolySpace N :=
  ⟨⟨Polynomial.C (Real.sqrt ((2 * (k.1 : ℝ) + 1) / 2) : ℂ) *
      (Polynomial.legendre k.1).map Complex.ofRealHom,
    Polynomial.mem_degreeLT.mpr <| by
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
        Polynomial.degree_legendre]
      calc
        (Polynomial.C (Real.sqrt ((2 * (k.1 : ℝ) + 1) / 2) : ℂ)).degree + (k.1 : WithBot ℕ)
            ≤ 0 + (k.1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le le_rfl
        _ < ((N + 1 : ℕ) : WithBot ℕ) := by
            rw [zero_add]; exact WithBot.coe_lt_coe.mpr k.2⟩⟩

private lemma legendreBasisVec_eval (N : ℕ) (j : Fin (N + 1)) (t : ℝ) :
    (legendreBasisVec N j).poly.1.eval (t : ℂ) = (legendreOrthonormal j.1 t : ℂ) := by
  change (Polynomial.C (Real.sqrt ((2 * (j.1 : ℝ) + 1) / 2) : ℂ) *
    (Polynomial.legendre j.1).map Complex.ofRealHom).eval (t : ℂ) =
    (legendreOrthonormal j.1 t : ℂ)
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    show (t : ℂ) = Complex.ofRealHom t from rfl,
    Polynomial.eval_map, Polynomial.eval₂_hom, legendreOrthonormal_apply,
    Complex.ofRealHom_eq_coe, Complex.ofReal_mul]

/-- Pointwise evaluation of `legendreBasisVec N k` agrees with `legendreOrthonormal k.1`. -/
@[simp]
theorem legendreBasisVec_apply (N : ℕ) (k : Fin (N + 1)) (x : Set.Icc (-1 : ℝ) 1) :
    legendreBasisVec N k x = (legendreOrthonormal k.1 x.1 : ℂ) := by
  rw [legendrePolySpace_apply, legendreBasisVec_eval]

/-- The vectors `legendreBasisVec N k` (`k : Fin (N + 1)`) form an orthonormal family in
`LegendrePolySpace N`. -/
theorem orthonormal_legendreBasisVec (N : ℕ) : Orthonormal ℂ (legendreBasisVec N) := by
  rw [orthonormal_iff_ite]
  intro m k
  rw [legendrePolySpace_inner_def]
  have heq : (fun t : ℝ ↦
      star ((legendreBasisVec N m).poly.1.eval (t : ℂ)) *
        (legendreBasisVec N k).poly.1.eval (t : ℂ)) =
      fun t : ℝ ↦ ((legendreOrthonormal m.1 t * legendreOrthonormal k.1 t : ℝ) : ℂ) := by
    ext t
    rw [legendreBasisVec_eval, legendreBasisVec_eval, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
  rw [heq, intervalIntegral.integral_ofReal, integral_legendreOrthonormal_mul m.1 k.1]
  simp only [Fin.ext_iff]
  split_ifs <;> simp

/-- Orthonormal basis of `LegendrePolySpace N` formed by the normalized Legendre polynomials
`legendreBasisVec N k` (`k : Fin (N + 1)`). -/
def legendreOrthonormalBasis (N : ℕ) :
    OrthonormalBasis (Fin (N + 1)) ℂ (LegendrePolySpace N) :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_legendreBasisVec N)
    (by rw [Fintype.card_fin, finrank_legendrePolySpace])).toOrthonormalBasis
    (by simpa using orthonormal_legendreBasisVec N)

/-- Coercion of `legendreOrthonormalBasis N` to `Fin (N + 1) → LegendrePolySpace N`. -/
@[simp]
theorem coe_legendreOrthonormalBasis (N : ℕ) :
    ⇑(legendreOrthonormalBasis N) = legendreBasisVec N := by
  rw [legendreOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

/-- Explicit reproducing kernel formula for `LegendrePolySpace N`:
`RKHS.kernel (LegendrePolySpace N) x y 1` equals
`∑ k, legendreOrthonormal k.1 x.1 * legendreOrthonormal k.1 y.1`. -/
theorem kernel_legendrePolySpace_eq (N : ℕ) (x y : Set.Icc (-1 : ℝ) 1) :
    RKHS.kernel (LegendrePolySpace N) x y 1 =
      ∑ k : Fin (N + 1), (legendreOrthonormal k.1 x.1 * legendreOrthonormal k.1 y.1 : ℂ) := by
  let b := legendreOrthonormalBasis N
  rw [← RKHS.kerFun_apply]
  have h1 : RKHS.kerFun (LegendrePolySpace N) y 1 x =
      ⟪RKHS.kerFun (LegendrePolySpace N) x 1, RKHS.kerFun (LegendrePolySpace N) y 1⟫_ℂ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, RingHom.map_one, mul_one]
  rw [h1, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hb : b k = legendreBasisVec N k := congrFun (coe_legendreOrthonormalBasis N) k
  rw [hb, RKHS.kerFun_inner, RKHS.inner_kerFun, RCLike.inner_apply, RCLike.inner_apply,
    RingHom.map_one, mul_one, one_mul, legendreBasisVec_apply, legendreBasisVec_apply,
    Complex.conj_ofReal]

/-- The scaled monomial `(C C⁻¹ * X) ^ m` lies in `Polynomial.degreeLT ℂ (N + 1)` for `m ≤ N`. -/
theorem monomialDiv_mem_legendrePolySpace (N : ℕ) (C : ℂ) {m : ℕ} (hm : m ≤ N) :
    (Polynomial.C C⁻¹ * Polynomial.X) ^ m ∈ Polynomial.degreeLT ℂ (N + 1) := by
  rw [Polynomial.mem_degreeLT]
  have hdeg1 : (Polynomial.C C⁻¹ * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans <| by
      simpa using add_le_add (Polynomial.degree_C_le (a := C⁻¹)) (Polynomial.degree_X_le (R := ℂ))
  have hdegm : ((Polynomial.C C⁻¹ * Polynomial.X) ^ m).degree ≤ (m : WithBot ℕ) :=
    (Polynomial.degree_pow_le _ m).trans (by simpa using nsmul_le_nsmul_right hdeg1 m)
  exact hdegm.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hm))

/-- The scaled monomial `x ↦ ((x.1 : ℂ) / C) ^ m` as an element of `LegendrePolySpace N` for
`m ≤ N`. -/
def monomialVec (N : ℕ) (C : ℂ) (m : ℕ) (hm : m ≤ N) : LegendrePolySpace N :=
  ⟨⟨(Polynomial.C C⁻¹ * Polynomial.X) ^ m, monomialDiv_mem_legendrePolySpace N C hm⟩⟩

/-- Pointwise evaluation of `monomialVec N C m hm` at `x ∈ [-1, 1]` equals `((x.1 : ℂ) / C) ^ m`. -/
@[simp]
theorem monomialVec_apply (N : ℕ) (C : ℂ) (m : ℕ) (hm : m ≤ N) (x : Set.Icc (-1 : ℝ) 1) :
    monomialVec N C m hm x = ((x.1 : ℂ) / C) ^ m := by
  rw [legendrePolySpace_apply]
  change ((Polynomial.C C⁻¹ * Polynomial.X) ^ m).eval (x.1 : ℂ) = ((x.1 : ℂ) / C) ^ m
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    div_eq_inv_mul]

/-- Evaluating the Prony signal `rkhsPronySignal c poles` in `LegendrePolySpace N` against
`monomialVec N (C : ℂ) m hm` recovers `∑ k, c k * (((poles k).1 : ℂ) / (C : ℂ)) ^ m`. -/
theorem eval_legendrePolySpace_signal {N M : ℕ} (c : Fin M → ℂ)
    (poles : Fin M → Set.Icc (-1 : ℝ) 1) (C : ℝ) (m : ℕ) (hm : m ≤ N) :
    ⟪monomialVec N (C : ℂ) m hm,
        rkhsPronySignal (H := LegendrePolySpace N) c poles⟫_ℂ =
      ∑ k : Fin M, c k * (((poles k).1 : ℂ) / (C : ℂ)) ^ m := by
  rw [rkhsPronySignal_def, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply, one_mul,
    monomialVec_apply, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.conj_ofReal]

end LegendreSpace

/-! ### 3. Christoffel–Darboux Closed Form -/

section ChristoffelDarboux

/-- **Christoffel–Darboux formula** for the orthonormal Legendre polynomial kernel:
for every `N : ℕ` and `x, y : ℝ`,
`(x - y) * ∑ k < N + 1, legendreOrthonormal k x * legendreOrthonormal k y`
equals `((N + 1) / 2) * (P_{N+1}(x) P_N(y) - P_N(x) P_{N+1}(y))`. -/
theorem christoffelDarboux_legendre (N : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range (N + 1), legendreOrthonormal k x * legendreOrthonormal k y =
      (((N : ℝ) + 1) / 2) *
        ((Polynomial.legendre (N + 1)).eval x * (Polynomial.legendre N).eval y -
          (Polynomial.legendre N).eval x * (Polynomial.legendre (N + 1)).eval y) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, legendreOrthonormal_apply,
      Nat.cast_zero, mul_zero, Polynomial.legendre_zero, Polynomial.eval_one, mul_one,
      Polynomial.legendre_one, Polynomial.eval_X]
    have hsq : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 :=
      Real.mul_self_sqrt (by norm_num)
    linear_combination (x - y) * hsq
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hsq : legendreOrthonormal (N + 1) x * legendreOrthonormal (N + 1) y =
        ((2 * ((N : ℝ) + 1) + 1) / 2) *
          ((Polynomial.legendre (N + 1)).eval x * (Polynomial.legendre (N + 1)).eval y) := by
      simp only [legendreOrthonormal_apply, Nat.cast_add, Nat.cast_one]
      have hpos : (0 : ℝ) ≤ (2 * ((N : ℝ) + 1) + 1) / 2 := by positivity
      calc
        (Real.sqrt ((2 * ((N : ℝ) + 1) + 1) / 2) * (Polynomial.legendre (N + 1)).eval x) *
            (Real.sqrt ((2 * ((N : ℝ) + 1) + 1) / 2) * (Polynomial.legendre (N + 1)).eval y) =
          (Real.sqrt ((2 * ((N : ℝ) + 1) + 1) / 2) *
            Real.sqrt ((2 * ((N : ℝ) + 1) + 1) / 2)) *
            ((Polynomial.legendre (N + 1)).eval x * (Polynomial.legendre (N + 1)).eval y) := by
          ring
        _ = ((2 * ((N : ℝ) + 1) + 1) / 2) *
            ((Polynomial.legendre (N + 1)).eval x * (Polynomial.legendre (N + 1)).eval y) := by
          rw [Real.mul_self_sqrt hpos]
    have hrec (t : ℝ) :
        ((N : ℝ) + 2) * (Polynomial.legendre (N + 2)).eval t -
          (2 * (N : ℝ) + 3) * t * (Polynomial.legendre (N + 1)).eval t +
          ((N : ℝ) + 1) * (Polynomial.legendre N).eval t = 0 := by
      simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] using
        congrArg (Polynomial.eval t) (Polynomial.legendre_three_term_recurrence N)
    rw [hsq]
    push_cast
    linear_combination
      (-(Polynomial.legendre (N + 1)).eval y / 2) * hrec x +
      ((Polynomial.legendre (N + 1)).eval x / 2) * hrec y

/-- **Christoffel–Darboux kernel identity** for `LegendrePolySpace N`:
`((x : ℝ) - (y : ℝ)) * RKHS.kernel (LegendrePolySpace N) x y 1` equals
`((N + 1) / 2) * (P_{N+1}(x) P_N(y) - P_N(x) P_{N+1}(y))`. -/
theorem christoffelDarboux_legendrePolySpace_kernel (N : ℕ) (x y : Set.Icc (-1 : ℝ) 1) :
    ((x : ℝ) - (y : ℝ)) * RKHS.kernel (LegendrePolySpace N) x y 1 =
      ((((N + 1 : ℝ) / 2 : ℝ) *
        (Polynomial.eval x.1 (Polynomial.legendre (N + 1)) *
            Polynomial.eval y.1 (Polynomial.legendre N) -
          Polynomial.eval x.1 (Polynomial.legendre N) *
            Polynomial.eval y.1 (Polynomial.legendre (N + 1))) : ℝ) : ℂ) := by
  rw [kernel_legendrePolySpace_eq]
  have hsum :
      (∑ k : Fin (N + 1), (legendreOrthonormal k.1 x.1 * legendreOrthonormal k.1 y.1 : ℂ)) =
        ((∑ k ∈ Finset.range (N + 1),
          legendreOrthonormal k x.1 * legendreOrthonormal k y.1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
    simp only [Complex.ofReal_mul]
  rw [hsum, ← Complex.ofReal_sub, ← Complex.ofReal_mul, christoffelDarboux_legendre N x.1 y.1]

end ChristoffelDarboux

/-! ### 4. Benchmark Construction ($N = 512, M = 30$) -/

section Benchmark

/-- The `30` equidistant benchmark nodes in `[-0.9, -0.7] ⊆ [-1, 1]`,
`λ_k = -0.9 + 0.2 * (k / 29)` for `k : Fin 30`. -/
def benchmarkNodes (k : Fin 30) : Set.Icc (-1 : ℝ) 1 :=
  ⟨-0.9 + 0.2 * (k.1 : ℝ) / 29, by
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk1 : (k.1 : ℝ) ≤ 29 := by exact_mod_cast Nat.le_of_lt_succ k.2
    constructor <;> linarith⟩

/-- Explicit coordinate formula for `Papers.arxiv_2510_03510.benchmarkNodes`. -/
theorem benchmarkNodes_val (k : Fin 30) :
    (benchmarkNodes k).1 = -0.9 + 0.2 * (k.1 : ℝ) / 29 :=
  rfl

/-- The `30` benchmark nodes `benchmarkNodes` are pairwise distinct. -/
theorem benchmarkNodes_injective : Function.Injective benchmarkNodes := by
  intro i j hij
  have hval : (-0.9 : ℝ) + 0.2 * (i.1 : ℝ) / 29 = -0.9 + 0.2 * (j.1 : ℝ) / 29 :=
    congrArg Subtype.val hij
  have hnat : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hnat)

/-- Exact moment evaluation formula on the 30-node benchmark (`N = 512`, `M = 30`, `C = 2`):
`⟪monomialVec 512 2 m hm, rkhsPronySignal c benchmarkNodes⟫_ℂ` equals
`∑ k, c k * ((benchmarkNodes k).1 / 2 : ℂ) ^ m`. -/
theorem eval_legendrePolySpace_benchmark (c : Fin 30 → ℂ) (m : ℕ) (hm : m ≤ 512) :
    ⟪monomialVec 512 2 m hm,
        rkhsPronySignal (H := LegendrePolySpace 512) c benchmarkNodes⟫_ℂ =
      ∑ k : Fin 30, c k * ((benchmarkNodes k).1 / 2 : ℂ) ^ m := by
  simpa only [Complex.ofReal_ofNat, Complex.ofReal_div] using
    eval_legendrePolySpace_signal (N := 512) c benchmarkNodes (2 : ℝ) m hm

/-- Geometric decay bound on the 30-node benchmark (`N = 512`, `M = 30`, `C = 2`):
since `|(benchmarkNodes k).1 / 2| ≤ 9 / 20` for all `k : Fin 30`, the moment norm satisfies
`‖⟪monomialVec 512 2 m hm, rkhsPronySignal c benchmarkNodes⟫_ℂ‖ ≤ (∑ k, ‖c k‖) * (9 / 20)^m`. -/
theorem norm_eval_legendrePolySpace_benchmark_le (c : Fin 30 → ℂ) (m : ℕ) (hm : m ≤ 512) :
    ‖⟪monomialVec 512 2 m hm,
        rkhsPronySignal (H := LegendrePolySpace 512) c benchmarkNodes⟫_ℂ‖ ≤
      (∑ k : Fin 30, ‖c k‖) * (9 / 20 : ℝ) ^ m := by
  rw [eval_legendrePolySpace_benchmark c m hm]
  have hterm (k : Fin 30) :
      ‖c k * ((benchmarkNodes k).1 / 2 : ℂ) ^ m‖ ≤ ‖c k‖ * (9 / 20 : ℝ) ^ m := by
    rw [norm_mul, norm_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs]
    have hnode : |(benchmarkNodes k).1 / 2| ≤ (9 / 20 : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      have hk1 : (k.1 : ℝ) ≤ 29 := by exact_mod_cast Nat.le_of_lt_succ k.2
      rw [benchmarkNodes_val, abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hnode m) (norm_nonneg (c k))
  calc
    ‖∑ k : Fin 30, c k * ((benchmarkNodes k).1 / 2 : ℂ) ^ m‖
        ≤ ∑ k : Fin 30, ‖c k * ((benchmarkNodes k).1 / 2 : ℂ) ^ m‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin 30, ‖c k‖ * (9 / 20 : ℝ) ^ m :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin 30, ‖c k‖) * (9 / 20 : ℝ) ^ m := by rw [← Finset.sum_mul]

/-- Any injective tuple of at most `N + 1` nodes in `[-1, 1]` yields `ℂ`-linearly independent
reproducing kernel sections in `LegendrePolySpace N`. -/
theorem linearIndependent_kerFun_of_injective {N M : ℕ} (hMN : M ≤ N + 1)
    {nodes : Fin M → Set.Icc (-1 : ℝ) 1} (hinj : Function.Injective nodes) :
    LinearIndependent ℂ (fun k : Fin M ↦ RKHS.kerFun (LegendrePolySpace N) (nodes k) 1) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let qPoly : Polynomial ℂ :=
    ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C ((nodes i).1 : ℂ))
  have hqMem : qPoly ∈ Polynomial.degreeLT ℂ (N + 1) := by
    rw [Polynomial.mem_degreeLT]
    have hdeg_le : qPoly.degree ≤ ((Finset.univ.erase j).card : WithBot ℕ) := by
      have hterm (i : Fin M) : (Polynomial.X - Polynomial.C ((nodes i).1 : ℂ)).degree ≤ 1 := by
        simp
      calc
        qPoly.degree ≤ ∑ i ∈ Finset.univ.erase j,
            (Polynomial.X - Polynomial.C ((nodes i).1 : ℂ)).degree := Polynomial.degree_prod_le _ _
        _ ≤ (Finset.univ.erase j).card • (1 : WithBot ℕ) :=
            Finset.sum_le_card_nsmul _ _ 1 (fun i _ ↦ hterm i)
        _ = ((Finset.univ.erase j).card : WithBot ℕ) := by simp
    have hcard : (Finset.univ.erase j).card < N + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      omega
    exact hdeg_le.trans_lt (WithBot.coe_lt_coe.mpr hcard)
  let u : LegendrePolySpace N := ⟨qPoly, hqMem⟩
  have hzero : ⟪∑ k : Fin M, a k • RKHS.kerFun (LegendrePolySpace N) (nodes k) 1, u⟫_ℂ = 0 := by
    rw [ha, inner_zero_left]
  rw [sum_inner] at hzero
  have hterm_eq (k : Fin M) :
      ⟪a k • RKHS.kerFun (LegendrePolySpace N) (nodes k) 1, u⟫_ℂ =
        starRingEnd ℂ (a k) * qPoly.eval ((nodes k).1 : ℂ) := by
    rw [inner_smul_left, RKHS.kerFun_inner, RCLike.inner_apply, RingHom.map_one, mul_one,
      legendrePolySpace_apply]
  simp_rw [hterm_eq] at hzero
  have hcollapse :
      ∑ k : Fin M, starRingEnd ℂ (a k) * qPoly.eval ((nodes k).1 : ℂ) =
        starRingEnd ℂ (a j) * qPoly.eval ((nodes j).1 : ℂ) := by
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
    have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    have hq0 : qPoly.eval ((nodes k).1 : ℂ) = 0 := by
      simp only [qPoly, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hq0, mul_zero]
  rw [hcollapse] at hzero
  have hqne : qPoly.eval ((nodes j).1 : ℂ) ≠ 0 := by
    simp only [qPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_ne_zero_iff]
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    exact sub_ne_zero.mpr fun heq ↦
      hij (hinj (Subtype.ext (Complex.ofReal_injective heq.symm)))
  exact (starRingEnd ℂ).injective
    (by simpa using (mul_eq_zero.mp hzero).resolve_right hqne)

/-- The `30` kernel sections at `benchmarkNodes` are `ℂ`-linearly independent in
`LegendrePolySpace 512`. -/
theorem linearIndependent_kerFun_benchmarkNodes :
    LinearIndependent ℂ
      (fun k : Fin 30 ↦ RKHS.kerFun (LegendrePolySpace 512) (benchmarkNodes k) 1) :=
  linearIndependent_kerFun_of_injective (N := 512) (M := 30) (by omega) benchmarkNodes_injective

/-- Concrete non-degenerate joint witness on the `N = 512, M = 30, C = 2` Legendre RKHS
benchmark (`c k = k + 1`, `m = 1`): `finrank = 513 ≠ 512`, `benchmarkNodes` are injective with
linearly independent kernel sections, `rkhsEvalFunctional` matches
`eval_legendrePolySpace_benchmark`, and the exponential decay bound holds. -/
theorem legendrePolySpace_benchmark_witness :
    let c : Fin 30 → ℂ := fun k ↦ ((k.1 + 1 : ℕ) : ℂ)
    Module.finrank ℂ (LegendrePolySpace 512) = 513 ∧
      Function.Injective benchmarkNodes ∧
      LinearIndependent ℂ
        (fun k : Fin 30 ↦ RKHS.kerFun (LegendrePolySpace 512) (benchmarkNodes k) 1) ∧
      rkhsEvalFunctional (fun m ↦ if hm : m ≤ 512 then monomialVec 512 2 m hm else 0) 1
          (rkhsPronySignal (H := LegendrePolySpace 512) c benchmarkNodes) =
        ∑ k : Fin 30, c k * ((benchmarkNodes k).1 / 2 : ℂ) ^ 1 ∧
      ‖⟪monomialVec 512 2 1 (by omega),
          rkhsPronySignal (H := LegendrePolySpace 512) c benchmarkNodes⟫_ℂ‖ ≤
        (∑ k : Fin 30, ‖c k‖) * (9 / 20 : ℝ) ^ 1 :=
  ⟨finrank_legendrePolySpace 512, benchmarkNodes_injective,
    linearIndependent_kerFun_benchmarkNodes,
    by simpa using eval_legendrePolySpace_benchmark _ 1 (by omega),
    norm_eval_legendrePolySpace_benchmark_le _ 1 (by omega)⟩

end Benchmark

end Papers.arxiv_2510_03510
