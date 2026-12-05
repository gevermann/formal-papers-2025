module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gauss–Legendre Spectral Quadrature, Collocation Formulations, and Integral Grönwall Bounds

Gauss–Legendre nodes, weights, Lagrange interpolation, discrete and continuous inner products,
sharp `L²` interpolation stability, rescaled discrete Volterra operators, weak and nodal spectral
collocation formulations, and continuous integral Grönwall inequalities on `[0, 1]` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2510_05801.spectralVolterraOp`, `Papers.arxiv_2510_05801.discreteVolterraOp`,
  `Papers.arxiv_2510_05801.discreteVolterraOp_eq_evalInterval`: continuous Volterra operator `T`
  and rescaled `(N + 1)`-point Gauss–Legendre discretization `T^N`.
* `Papers.arxiv_2510_05801.glNode`, `Papers.arxiv_2510_05801.glWeight`,
  `Papers.arxiv_2510_05801.lagrangeBasis_eval_zero_ne_zero`,
  `Papers.arxiv_2510_05801.not_forall_lagrangeBasis_mem_zeroSubspace`,
  `Papers.arxiv_2510_05801.spectralInterp`, `Papers.arxiv_2510_05801.glLebesgueConst`:
  Gauss–Legendre nodes and weights on `[0, 1]`, nonvanishing of Lagrange basis polynomials at `0`,
  degree-`N` Lagrange interpolation `I^N`, and the Lebesgue constant on `[0, 1]`.
* `Papers.arxiv_2510_05801.contInner`, `Papers.arxiv_2510_05801.discInner`,
  `Papers.arxiv_2510_05801.discInner_eq_contInner_of_degree_le`,
  `Papers.arxiv_2510_05801.discInner_lagrangeBasis`: continuous and discrete inner products,
  exactness up to total degree `2N + 1`, and discrete orthogonality of the Lagrange basis.
* `Papers.arxiv_2510_05801.integral_sq_spectralInterp`,
  `Papers.arxiv_2510_05801.l2NormSq_spectralInterp_le`,
  `Papers.arxiv_2510_05801.l2Norm_spectralInterp_le`: sharp `L²` stability of Gauss–Legendre
  Lagrange interpolation without Lebesgue-constant amplification.
* `Papers.arxiv_2510_05801.IsSpectralCollocationSol`,
  `Papers.arxiv_2510_05801.IsSpectralCollocationZeroSol`,
  `Papers.arxiv_2510_05801.isSpectralCollocationSol_iff_nodal`,
  `Papers.arxiv_2510_05801.eval_eq_spectralInterp_of_isSpectralCollocationSol`: weak formulations
  on `ℙ_N` and on `V_N = {v ∈ ℙ_N : v(0) = 0}`, equivalence with nodal collocation, and global
  Lagrange reconstruction.
* `Papers.arxiv_2510_05801.l2Norm_add_le_of_continuousOn`,
  `Papers.arxiv_2510_05801.integral_gronwall_Icc`,
  `Papers.arxiv_2510_05801.integral_gronwall_sup`,
  `Papers.arxiv_2510_05801.integral_gronwall_l2`: `L²` triangle inequality and pointwise, `L∞`,
  and `L²` continuous integral Grönwall inequalities on `[0, 1]`.

## Source correspondence

* `main.tex` (`arXiv:2510.05801v1`, Section 3.3):
  * `\eqref{eqn:SpectralCollocationScheme}`, `\eqref{eqn:SpectralCollocationLegendreNodes}`:
    `Papers.arxiv_2510_05801.spectralVolterraOp`, `Papers.arxiv_2510_05801.glNode`,
    `Papers.arxiv_2510_05801.glWeight`, `Papers.arxiv_2510_05801.spectralInterp`.
  * `\eqref{eqn:DiscreteInnerProduct}`, `\eqref{eqn:DiscreteContinuousInner}`:
    `Papers.arxiv_2510_05801.contInner`, `Papers.arxiv_2510_05801.discInner`,
    `Papers.arxiv_2510_05801.discInner_eq_contInner_of_degree_le`,
    `Papers.arxiv_2510_05801.discInner_lagrangeBasis`.
  * `\eqref{eqn:OperatorTN}`, `\eqref{eqn:SpectralCollocationSchemeWeak}`:
    `Papers.arxiv_2510_05801.discreteVolterraOp`,
    `Papers.arxiv_2510_05801.IsSpectralCollocationSol`,
    `Papers.arxiv_2510_05801.IsSpectralCollocationZeroSol`,
    `Papers.arxiv_2510_05801.isSpectralCollocationSol_iff_nodal`.
  * Proof of `\label{thm:SpectralCollocationScheme}` (Grönwall steps):
    `Papers.arxiv_2510_05801.integral_gronwall_Icc`,
    `Papers.arxiv_2510_05801.integral_gronwall_sup`,
    `Papers.arxiv_2510_05801.integral_gronwall_l2`.

## Formalization Notes

* In `arXiv:2510.05801v1`, Section 3.3 (`main.tex` line 702) states that the `(N + 1)`-point
  Gauss–Legendre Lagrange basis `{L_n^N}_{n=0}^N` spans `V_N = {v ∈ ℙ_N[0, 1] : v(0) = 0}`.
  Because every rescaled Gauss–Legendre node lies strictly inside `(0, 1)`,
  `Papers.arxiv_2510_05801.lagrangeBasis_eval_zero_ne_zero` shows `L_n^N(0) ≠ 0` for all
  `0 ≤ n ≤ N` (`Papers.arxiv_2510_05801.not_forall_lagrangeBasis_mem_zeroSubspace`), so `{L_n^N}`
  spans `ℙ_N` of dimension `N + 1` rather than the `N`-dimensional subspace `V_N`. Both the
  full-space weak formulation `IsSpectralCollocationSol` and the homogeneous-subspace weak
  formulation `IsSpectralCollocationZeroSol` are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2510_05801

open scoped Polynomial

/-! ### Volterra operator, Gauss–Legendre nodes, interpolation, and inner products -/

/-- Continuous nonlinear Volterra operator `(T x)(t) = ∫ s in 0..t, G t s * f s (x s)`. -/
noncomputable def spectralVolterraOp (G f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, G t s * f s (x s)

theorem spectralVolterraOp_def (G f : ℝ → ℝ → ℝ) :
    spectralVolterraOp G f = fun x t ↦ ∫ s in (0 : ℝ)..t, G t s * f s (x s) := rfl

@[simp, grind =] theorem spectralVolterraOp_apply (G f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    spectralVolterraOp G f x t = ∫ s in (0 : ℝ)..t, G t s * f s (x s) := rfl

/-- The `n`-th node of the `(N + 1)`-point Gauss–Legendre rule on `[0, 1]`. -/
noncomputable def glNode (N : ℕ) (n : Fin (N + 1)) : ℝ := Quadrature.gaussLegendreUnitNodes N n

theorem glNode_def (N : ℕ) : glNode N = Quadrature.gaussLegendreUnitNodes N := rfl

@[simp, grind =] theorem glNode_apply (N : ℕ) (n : Fin (N + 1)) :
    glNode N n = Quadrature.gaussLegendreUnitNodes N n := rfl

/-- The `n`-th weight of the `(N + 1)`-point Gauss–Legendre rule on `[0, 1]`. -/
noncomputable def glWeight (N : ℕ) (n : Fin (N + 1)) : ℝ :=
  (Quadrature.gaussLegendreUnitRule N).weights n

theorem glWeight_def (N : ℕ) : glWeight N = (Quadrature.gaussLegendreUnitRule N).weights := rfl

@[simp, grind =] theorem glWeight_apply (N : ℕ) (n : Fin (N + 1)) :
    glWeight N n = (Quadrature.gaussLegendreUnitRule N).weights n := rfl

/-- The Gauss–Legendre nodes `glNode N` are pairwise distinct. -/
theorem injective_glNode (N : ℕ) : Function.Injective (glNode N) :=
  Quadrature.injective_gaussLegendreUnitNodes N

/-- Every Gauss–Legendre node lies in `(0, 1)`. -/
theorem glNode_mem_Ioo (N : ℕ) (n : Fin (N + 1)) : glNode N n ∈ Set.Ioo (0 : ℝ) 1 :=
  Quadrature.gaussLegendreUnitNodes_mem_Ioo N n

/-- Every Gauss–Legendre node lies in `[0, 1]`. -/
theorem glNode_mem_Icc (N : ℕ) (n : Fin (N + 1)) : glNode N n ∈ Set.Icc (0 : ℝ) 1 :=
  Quadrature.gaussLegendreUnitNodes_mem_Icc N n

/-- Every Gauss–Legendre weight is strictly positive. -/
theorem glWeight_pos (N : ℕ) (n : Fin (N + 1)) : 0 < glWeight N n :=
  Quadrature.isPositive_gaussLegendreUnitRule N n

/-- The Gauss–Legendre weights on `[0, 1]` sum to `1`. -/
theorem sum_glWeight (N : ℕ) : ∑ n : Fin (N + 1), glWeight N n = 1 :=
  (Quadrature.isExactOfDegree_gaussLegendreUnitRule N).sum_weights

/-- Every Gauss–Legendre Lagrange basis polynomial on `[0, 1]` is nonzero at `0`, since all
Gauss–Legendre nodes lie strictly inside `(0, 1)`. -/
theorem lagrangeBasis_eval_zero_ne_zero (N : ℕ) (n : Fin (N + 1)) :
    (Lagrange.basis Finset.univ (glNode N) n).eval 0 ≠ 0 := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ mul_ne_zero ?_ ?_
  · exact inv_ne_zero (sub_ne_zero.mpr
      ((injective_glNode N).ne (Finset.mem_erase.mp hi).1.symm))
  · exact sub_ne_zero.mpr (glNode_mem_Ioo N i).1.ne

/-- Not all Gauss–Legendre Lagrange basis polynomials vanish at `0`; hence the family
`{L_n^N}_{n=0}^N` does not lie in the homogeneous subspace `{v ∈ ℝ[X] : v.eval 0 = 0}`. -/
theorem not_forall_lagrangeBasis_mem_zeroSubspace (N : ℕ) :
    ¬ ∀ n : Fin (N + 1), (Lagrange.basis Finset.univ (glNode N) n).eval 0 = 0 :=
  fun h ↦ lagrangeBasis_eval_zero_ne_zero N 0 (h 0)

/-- Degree-`N` Lagrange interpolation operator on the `(N + 1)`-point Gauss–Legendre nodes. -/
noncomputable def spectralInterp (N : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Lagrange.nodalReconstruct (glNode N) (fun j ↦ y (glNode N j)) t

theorem spectralInterp_def (N : ℕ) (y : ℝ → ℝ) :
    spectralInterp N y = Lagrange.nodalReconstruct (glNode N) (fun j ↦ y (glNode N j)) := rfl

@[simp, grind =] theorem spectralInterp_apply (N : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    spectralInterp N y t = Lagrange.nodalReconstruct (glNode N) (fun j ↦ y (glNode N j)) t := rfl

/-- `spectralInterp N y` interpolates `y` at every Gauss–Legendre node `glNode N n`. -/
theorem spectralInterp_node (N : ℕ) (y : ℝ → ℝ) (n : Fin (N + 1)) :
    spectralInterp N y (glNode N n) = y (glNode N n) :=
  Lagrange.nodalReconstruct_node (injective_glNode N) (fun j ↦ y (glNode N j)) n

/-- `spectralInterp N` reproduces every polynomial of degree at most `N`. -/
theorem spectralInterp_poly (N : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N) (t : ℝ) :
    spectralInterp N (fun s ↦ p.eval s) t = p.eval t :=
  Lagrange.nodalReconstruct_eval_poly (injective_glNode N) hp t

/-- `spectralInterp N` preserves pointwise subtraction. -/
theorem spectralInterp_sub (N : ℕ) (x y : ℝ → ℝ) (t : ℝ) :
    spectralInterp N (fun s ↦ x s - y s) t = spectralInterp N x t - spectralInterp N y t := by
  simp only [spectralInterp_apply, Lagrange.nodalReconstruct_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]

/-- `spectralInterp N y` is continuous on `ℝ`. -/
theorem continuous_spectralInterp (N : ℕ) (y : ℝ → ℝ) : Continuous (spectralInterp N y) :=
  (Lagrange.contDiff_nodalReconstruct (glNode N) (fun j ↦ y (glNode N j)) 0).continuous

/-- The Lagrange interpolant polynomial on the `(N + 1)`-point Gauss–Legendre nodes has degree at
most `N`. -/
theorem natDegree_interpolate_glNode_le (N : ℕ) (v : Fin (N + 1) → ℝ) :
    (Lagrange.interpolate Finset.univ (glNode N) v).natDegree ≤ N := by
  let p : ℝ[X] := Lagrange.interpolate Finset.univ (glNode N) v
  have hlt : p.degree < (Finset.univ : Finset (Fin (N + 1))).card :=
    Lagrange.degree_interpolate_lt _ (injective_glNode N).injOn
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  rcases eq_or_ne p 0 with h0 | hne
  · change p.natDegree ≤ N; rw [h0]; simp
  · rw [Polynomial.degree_eq_natDegree hne] at hlt
    exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)

/-- Every Gauss–Legendre interpolant `spectralInterp N y` is represented by a polynomial of
degree at most `N`. -/
theorem exists_poly_spectralInterp (N : ℕ) (y : ℝ → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ t : ℝ, p.eval t = spectralInterp N y t :=
  ⟨Lagrange.interpolate Finset.univ (glNode N) (fun j ↦ y (glNode N j)),
    natDegree_interpolate_glNode_le N _, fun t ↦ by
      simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, spectralInterp_apply,
        Lagrange.nodalReconstruct_apply, smul_eq_mul, mul_comm]⟩

/-- Lebesgue constant `sup_{t ∈ [0, 1]} ∑ j, |L_j^N(t)|` of the Gauss–Legendre nodes on `[0, 1]`. -/
noncomputable def glLebesgueConst (N : ℕ) : ℝ :=
  sSup ((Lagrange.lebesgueSum (glNode N)) '' Set.Icc (0 : ℝ) 1)

theorem glLebesgueConst_def (N : ℕ) :
    glLebesgueConst N = sSup ((Lagrange.lebesgueSum (glNode N)) '' Set.Icc (0 : ℝ) 1) := rfl

/-- The pointwise Lebesgue sum on `[0, 1]` is bounded by `glLebesgueConst N`. -/
theorem lebesgueSum_le_glLebesgueConst (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Lagrange.lebesgueSum (glNode N) t ≤ glLebesgueConst N :=
  le_csSup (isCompact_Icc.image (Lagrange.continuous_lebesgueSum (glNode N))).bddAbove ⟨t, ht, rfl⟩

/-- The Gauss–Legendre Lebesgue constant is at least `1`. -/
theorem one_le_glLebesgueConst (N : ℕ) : 1 ≤ glLebesgueConst N :=
  (Lagrange.one_le_lebesgueSum (injective_glNode N) 0).trans
    (lebesgueSum_le_glLebesgueConst N (Set.left_mem_Icc.mpr zero_le_one))

/-- Continuous `L²` inner product `(x, y) = ∫ t in 0..1, x t * y t` on `[0, 1]`. -/
noncomputable def contInner (x y : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, x t * y t

theorem contInner_def : contInner = fun x y ↦ ∫ t in (0 : ℝ)..1, x t * y t := rfl

@[simp, grind =] theorem contInner_apply (x y : ℝ → ℝ) :
    contInner x y = ∫ t in (0 : ℝ)..1, x t * y t := rfl

/-- Discrete `(N + 1)`-point Gauss–Legendre inner product `∑ n, x(t_n) * y(t_n) * w_n`. -/
noncomputable def discInner (N : ℕ) (x y : ℝ → ℝ) : ℝ :=
  ∑ n : Fin (N + 1), x (glNode N n) * y (glNode N n) * glWeight N n

theorem discInner_def (N : ℕ) :
    discInner N = fun x y ↦ ∑ n : Fin (N + 1), x (glNode N n) * y (glNode N n) * glWeight N n := rfl

@[simp, grind =] theorem discInner_apply (N : ℕ) (x y : ℝ → ℝ) :
    discInner N x y = ∑ n : Fin (N + 1), x (glNode N n) * y (glNode N n) * glWeight N n := rfl

/-- **Exactness of the discrete Gauss–Legendre inner product**: for polynomials `p, q : ℝ[X]`
with `p.natDegree + q.natDegree ≤ 2 * N + 1`, `discInner N` agrees with `contInner`. -/
theorem discInner_eq_contInner_of_degree_le (N : ℕ) {p q : ℝ[X]}
    (hdeg : p.natDegree + q.natDegree ≤ 2 * N + 1) :
    discInner N (fun t ↦ p.eval t) (fun t ↦ q.eval t) =
      contInner (fun t ↦ p.eval t) (fun t ↦ q.eval t) := by
  have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule N (p * q)
    (Polynomial.natDegree_mul_le.trans hdeg)
  simp only [Quadrature.UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes,
    smul_eq_mul, Polynomial.eval_mul] at hexact
  rw [discInner_apply, contInner_apply, ← hexact]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [glNode_apply, glWeight_apply]; ring

/-- Evaluating `discInner N g` against the `i`-th Gauss–Legendre Lagrange basis polynomial
extracts the weighted nodal value `g (glNode N i) * glWeight N i`. -/
theorem discInner_lagrangeBasis_right (N : ℕ) (g : ℝ → ℝ) (i : Fin (N + 1)) :
    discInner N g (fun t ↦ (Lagrange.basis Finset.univ (glNode N) i).eval t) =
      g (glNode N i) * glWeight N i := by
  rw [discInner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Lagrange.eval_basis_self (injective_glNode N).injOn (Finset.mem_univ i), mul_one]
  have hzero : ∑ n ∈ Finset.univ.erase i,
      g (glNode N n) * (Lagrange.basis Finset.univ (glNode N) i).eval (glNode N n) *
        glWeight N n = 0 := Finset.sum_eq_zero fun n hn ↦ by
    rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hn).1.symm (Finset.mem_univ n)]; ring
  rw [hzero, add_zero]

/-- **Discrete orthogonality of the Lagrange basis**: `(L_i^N, L_j^N)_N = δ_{ij} w_i`. -/
theorem discInner_lagrangeBasis (N : ℕ) (i j : Fin (N + 1)) :
    discInner N (fun t ↦ (Lagrange.basis Finset.univ (glNode N) i).eval t)
      (fun t ↦ (Lagrange.basis Finset.univ (glNode N) j).eval t) =
      if i = j then glWeight N i else 0 := by
  rw [discInner_lagrangeBasis_right]
  split_ifs with hij
  · subst hij; rw [Lagrange.eval_basis_self (injective_glNode N).injOn (Finset.mem_univ i), one_mul]
  · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), zero_mul]

/-- Exact `L²` norm squared identity for Gauss–Legendre Lagrange interpolation:
`∫ t in 0..1, (spectralInterp N g t)² = ∑ j, glWeight N j * (g (glNode N j))²`. -/
theorem integral_sq_spectralInterp (N : ℕ) (g : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, (spectralInterp N g t) ^ 2 =
      ∑ j : Fin (N + 1), glWeight N j * (g (glNode N j)) ^ 2 := by
  obtain ⟨p, hp_deg, hp_eval⟩ := exists_poly_spectralInterp N g
  have hinner := discInner_eq_contInner_of_degree_le N (p := p) (q := p) (by omega)
  rw [discInner_apply, contInner_apply] at hinner
  have hlhs : ∫ t in (0 : ℝ)..1, (spectralInterp N g t) ^ 2 =
      ∫ t in (0 : ℝ)..1, p.eval t * p.eval t :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [← hp_eval t, sq]
  rw [hlhs, ← hinner]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hp_eval (glNode N j), spectralInterp_node]; ring

/-- Sharp `L²` squared stability of Gauss–Legendre Lagrange interpolation: if `|g(t_j)| ≤ B`
at every Gauss–Legendre node, then `∫ t in 0..1, (spectralInterp N g t)² ≤ B²`. -/
theorem l2NormSq_spectralInterp_le (N : ℕ) {g : ℝ → ℝ} {B : ℝ}
    (hg : ∀ j : Fin (N + 1), |g (glNode N j)| ≤ B) :
    ∫ t in (0 : ℝ)..1, (spectralInterp N g t) ^ 2 ≤ B ^ 2 := by
  rw [integral_sq_spectralInterp]
  calc ∑ j : Fin (N + 1), glWeight N j * (g (glNode N j)) ^ 2
      ≤ ∑ j : Fin (N + 1), glWeight N j * B ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg j) 2) (glWeight_pos N j).le
    _ = (∑ j : Fin (N + 1), glWeight N j) * B ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = B ^ 2 := by rw [sum_glWeight, one_mul]

/-- Sharp `L²` stability of Gauss–Legendre Lagrange interpolation without a Lebesgue constant:
if `|g(t_j)| ≤ B` at every Gauss–Legendre node (`0 ≤ B`), then
`√(∫ t in 0..1, (spectralInterp N g t)²) ≤ B`. -/
theorem l2Norm_spectralInterp_le (N : ℕ) {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ j : Fin (N + 1), |g (glNode N j)| ≤ B) :
    Real.sqrt (∫ t in (0 : ℝ)..1, (spectralInterp N g t) ^ 2) ≤ B :=
  (Real.sqrt_le_sqrt (l2NormSq_spectralInterp_le N hg)).trans_eq (Real.sqrt_sq hB)

/-- Rescaled `(N + 1)`-point Gauss–Legendre discrete Volterra operator `T^N` on `[0, t]`. -/
noncomputable def discreteVolterraOp (N : ℕ) (G f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), G t (t * glNode N i) * f (t * glNode N i) (x (t * glNode N i)) *
    (t * glWeight N i)

theorem discreteVolterraOp_def (N : ℕ) (G f : ℝ → ℝ → ℝ) :
    discreteVolterraOp N G f = fun x t ↦ ∑ i : Fin (N + 1),
      G t (t * glNode N i) * f (t * glNode N i) (x (t * glNode N i)) * (t * glWeight N i) := rfl

@[simp, grind =] theorem discreteVolterraOp_apply (N : ℕ) (G f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    discreteVolterraOp N G f x t = ∑ i : Fin (N + 1),
      G t (t * glNode N i) * f (t * glNode N i) (x (t * glNode N i)) * (t * glWeight N i) := rfl

/-- `discreteVolterraOp N` coincides with affine evaluation of `gaussLegendreUnitRule N`
on `[0, t]`. -/
theorem discreteVolterraOp_eq_evalInterval (N : ℕ) (G f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    discreteVolterraOp N G f x t =
      (Quadrature.gaussLegendreUnitRule N).evalInterval 0 t (fun s ↦ G t s * f s (x s)) := by
  rw [discreteVolterraOp_apply, Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Quadrature.gaussLegendreUnitRule_nodes, zero_add, smul_eq_mul, glNode_apply, glWeight_apply]
  ring

/-- Weak formulation of the `(N + 1)`-point Gauss–Legendre spectral collocation scheme:
`xN.natDegree ≤ N` and `(xN, v)_N = (T^N xN, v)_N` for every `v ∈ ℝ[X]` of degree at most `N`. -/
def IsSpectralCollocationSol (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) : Prop :=
  xN.natDegree ≤ N ∧ ∀ v : ℝ[X], v.natDegree ≤ N →
    discInner N (fun t ↦ xN.eval t) (fun t ↦ v.eval t) =
      discInner N (discreteVolterraOp N G f (fun t ↦ xN.eval t)) (fun t ↦ v.eval t)

theorem isSpectralCollocationSol_def (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) :
    IsSpectralCollocationSol N G f xN = (xN.natDegree ≤ N ∧ ∀ v : ℝ[X], v.natDegree ≤ N →
      discInner N (fun t ↦ xN.eval t) (fun t ↦ v.eval t) =
        discInner N (discreteVolterraOp N G f (fun t ↦ xN.eval t)) (fun t ↦ v.eval t)) := rfl

@[simp, grind =] theorem isSpectralCollocationSol_iff (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) :
    IsSpectralCollocationSol N G f xN ↔ xN.natDegree ≤ N ∧ ∀ v : ℝ[X], v.natDegree ≤ N →
      discInner N (fun t ↦ xN.eval t) (fun t ↦ v.eval t) =
        discInner N (discreteVolterraOp N G f (fun t ↦ xN.eval t)) (fun t ↦ v.eval t) := Iff.rfl

/-- Weak formulation of the `(N + 1)`-point Gauss–Legendre spectral collocation scheme on the
homogeneous space `V_N = {v ∈ ℝ[X] : v.natDegree ≤ N ∧ v(0) = 0}`:
`xN ∈ V_N` and `(xN, v)_N = (T^N xN, v)_N` for every `v ∈ V_N`. -/
def IsSpectralCollocationZeroSol (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) : Prop :=
  xN.natDegree ≤ N ∧ xN.eval 0 = 0 ∧ ∀ v : ℝ[X], v.natDegree ≤ N → v.eval 0 = 0 →
    discInner N (fun t ↦ xN.eval t) (fun t ↦ v.eval t) =
      discInner N (discreteVolterraOp N G f (fun t ↦ xN.eval t)) (fun t ↦ v.eval t)

theorem isSpectralCollocationZeroSol_def (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) :
    IsSpectralCollocationZeroSol N G f xN =
      (xN.natDegree ≤ N ∧ xN.eval 0 = 0 ∧ ∀ v : ℝ[X], v.natDegree ≤ N → v.eval 0 = 0 →
        discInner N (fun t ↦ xN.eval t) (fun t ↦ v.eval t) =
          discInner N (discreteVolterraOp N G f (fun t ↦ xN.eval t)) (fun t ↦ v.eval t)) := rfl

@[simp, grind =] theorem isSpectralCollocationZeroSol_iff (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) :
    IsSpectralCollocationZeroSol N G f xN ↔
      xN.natDegree ≤ N ∧ xN.eval 0 = 0 ∧ ∀ v : ℝ[X], v.natDegree ≤ N → v.eval 0 = 0 →
        discInner N (fun t ↦ xN.eval t) (fun t ↦ v.eval t) =
          discInner N (discreteVolterraOp N G f (fun t ↦ xN.eval t)) (fun t ↦ v.eval t) := Iff.rfl

/-- **Equivalence of weak and nodal spectral collocation**: `xN` satisfies the weak discrete
formulation iff `xN.natDegree ≤ N` and `xN(t_n) = (T^N xN)(t_n)` at every `t_n = glNode N n`. -/
theorem isSpectralCollocationSol_iff_nodal (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) :
    IsSpectralCollocationSol N G f xN ↔ xN.natDegree ≤ N ∧ ∀ n : Fin (N + 1),
      xN.eval (glNode N n) = discreteVolterraOp N G f (fun t ↦ xN.eval t) (glNode N n) := by
  rw [isSpectralCollocationSol_iff]
  refine ⟨fun ⟨hdeg, hweak⟩ ↦ ⟨hdeg, fun n ↦ ?_⟩, fun ⟨hdeg, hnodal⟩ ↦ ⟨hdeg, fun v _ ↦ ?_⟩⟩
  · have hd := Lagrange.natDegree_basis (injective_glNode N).injOn (Finset.mem_univ n)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
    have hEq := hweak (Lagrange.basis Finset.univ (glNode N) n) hd.le
    rw [discInner_lagrangeBasis_right, discInner_lagrangeBasis_right] at hEq
    exact mul_right_cancel₀ (glWeight_pos N n).ne' hEq
  · rw [discInner_apply, discInner_apply]
    exact Finset.sum_congr rfl fun n _ ↦
      congrArg (fun z ↦ z * v.eval (glNode N n) * glWeight N n) (hnodal n)

/-- Every spectral collocation solution `xN` equals the Gauss–Legendre Lagrange interpolant of
`discreteVolterraOp N G f xN` everywhere on `ℝ`. -/
theorem eval_eq_spectralInterp_of_isSpectralCollocationSol {N : ℕ} {G f : ℝ → ℝ → ℝ} {xN : ℝ[X]}
    (hsol : IsSpectralCollocationSol N G f xN) (t : ℝ) :
    xN.eval t = spectralInterp N (discreteVolterraOp N G f (fun s ↦ xN.eval s)) t := by
  obtain ⟨hdeg, hnodal⟩ := (isSpectralCollocationSol_iff_nodal N G f xN).mp hsol
  rw [← spectralInterp_poly N hdeg t, spectralInterp_apply, spectralInterp_apply,
    Lagrange.nodalReconstruct_apply, Lagrange.nodalReconstruct_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg ((Lagrange.basis Finset.univ (glNode N) j).eval t • ·) (hnodal j)

/-! ### Continuous integral Grönwall inequalities and `L²` helpers on `[0, 1]` -/

private noncomputable def unitClamp (s : ℝ) : ℝ := max 0 (min 1 s)

private theorem unitClamp_mem (s : ℝ) : unitClamp s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem unitClamp_id {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : unitClamp s = s := by
  simp [unitClamp, min_eq_right hs.2, max_eq_right hs.1]

private theorem continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem integral_mul_sq_le_of_continuousOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, f t * g t) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, (f t) ^ 2) * ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
  set A : ℝ := ∫ t in (0 : ℝ)..1, (f t) ^ 2
  set B : ℝ := ∫ t in (0 : ℝ)..1, f t * g t
  set C : ℝ := ∫ t in (0 : ℝ)..1, (g t) ^ 2
  have hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) MeasureTheory.volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun t ↦ f t * g t) MeasureTheory.volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) MeasureTheory.volume 0 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hquad : ∀ r : ℝ, 0 ≤ A * r ^ 2 + 2 * B * r + C := fun r ↦ by
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (r * f t + g t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    simp_rw [show ∀ t : ℝ, (r * f t + g t) ^ 2 =
      r ^ 2 * (f t) ^ 2 + 2 * r * (f t * g t) + (g t) ^ 2 from fun _ ↦ by ring] at h0
    rw [intervalIntegral.integral_add ((hf2.const_mul _).add (hfg.const_mul _)) hg2,
      intervalIntegral.integral_add (hf2.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    linarith
  rcases eq_or_lt_of_le (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _ :
      0 ≤ A) with hA0 | hApos
  · have hA0' : A = 0 := hA0.symm
    have hB0 : B = 0 := by
      by_contra hBne
      have hval := hquad (-(C + 1) / (2 * B))
      rw [hA0', zero_mul, zero_add] at hval
      have hsimp : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
      linarith
    rw [hB0, hA0']; norm_num
  · have hne : A ≠ 0 := hApos.ne'
    have hmul := mul_nonneg hApos.le (hquad (-B / A))
    have hsimp : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp [hne]; ring
    linarith

/-- `L²` triangle inequality on `[0, 1]` for functions continuous on `[0, 1]`. -/
theorem l2Norm_add_le_of_continuousOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Real.sqrt (∫ t in (0 : ℝ)..1, (f t + g t) ^ 2) ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, (f t) ^ 2) + Real.sqrt (∫ t in (0 : ℝ)..1, (g t) ^ 2) := by
  set A : ℝ := ∫ t in (0 : ℝ)..1, (f t) ^ 2
  set B : ℝ := ∫ t in (0 : ℝ)..1, f t * g t
  set C : ℝ := ∫ t in (0 : ℝ)..1, (g t) ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hB_le : B ≤ Real.sqrt A * Real.sqrt C :=
    (le_abs_self B).trans <| (Real.sqrt_sq_eq_abs B).symm.trans_le <|
      (Real.sqrt_le_sqrt (integral_mul_sq_le_of_continuousOn hf hg)).trans_eq (Real.sqrt_mul hA C)
  have hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) MeasureTheory.volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun t ↦ f t * g t) MeasureTheory.volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) MeasureTheory.volume 0 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hle : ∫ t in (0 : ℝ)..1, (f t + g t) ^ 2 ≤ (Real.sqrt A + Real.sqrt C) ^ 2 := by
    simp_rw [show ∀ t : ℝ, (f t + g t) ^ 2 = (f t) ^ 2 + 2 * (f t * g t) + (g t) ^ 2
      from fun _ ↦ by ring]
    rw [intervalIntegral.integral_add (hf2.add (hfg.const_mul 2)) hg2,
      intervalIntegral.integral_add hf2 (hfg.const_mul 2), intervalIntegral.integral_const_mul]
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hC]
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private theorem integral_le_sqrt_integral_sq_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ∫ t in (0 : ℝ)..1, f t ≤ Real.sqrt (∫ t in (0 : ℝ)..1, (f t) ^ 2) := by
  have hcs := integral_mul_sq_le_of_continuousOn hf continuousOn_const (g := fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcs
  exact (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hcs)

/-- **Continuous integral Grönwall inequality on `[0, 1]`**: if `e` and `ρ` are continuous on
`[0, 1]` with `0 ≤ ρ` and `0 ≤ c`, and `e t ≤ c * ∫ s in 0..t, e s + ρ t` for all `t ∈ [0, 1]`,
then `e t ≤ ρ t + c * exp(c * t) * ∫ s in 0..t, ρ s` for all `t ∈ [0, 1]`. -/
theorem integral_gronwall_Icc {e ρ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (he_cont : ContinuousOn e (Set.Icc (0 : ℝ) 1)) (hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1))
    (hρ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ t)
    (hineq : ∀ t ∈ Set.Icc (0 : ℝ) 1, e t ≤ c * (∫ s in (0 : ℝ)..t, e s) + ρ t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, e t ≤ ρ t + c * Real.exp (c * t) * ∫ s in (0 : ℝ)..t, ρ s := by
  let e1 : ℝ → ℝ := fun s ↦ e (unitClamp s)
  let w1 : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * ρ (unitClamp s)
  have he1 : Continuous e1 := he_cont.comp_continuous continuous_unitClamp unitClamp_mem
  have hw1 : Continuous w1 := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul
    (hρ_cont.comp_continuous continuous_unitClamp unitClamp_mem)
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, e1 s
  let W : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, w1 s
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * U t - W t
  have hΦ_deriv : ∀ t : ℝ,
      HasDerivAt Φ (Real.exp (-c * t) * (e1 t - c * U t) - w1 t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c)).exp
    have hU := intervalIntegral.integral_hasDerivAt_right (he1.intervalIntegrable 0 t)
      he1.aestronglyMeasurable.stronglyMeasurableAtFilter he1.continuousAt
    have hW := intervalIntegral.integral_hasDerivAt_right (hw1.intervalIntegrable 0 t)
      hw1.aestronglyMeasurable.stronglyMeasurableAtFilter hw1.continuousAt
    convert (hexp.mul hU).sub hW using 1; ring
  have hU_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, U t = ∫ s in (0 : ℝ)..t, e s := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; exact congrArg e (unitClamp_id ⟨hs.1, hs.2.trans ht.2⟩)
  have hΦ_anti : AntitoneOn Φ (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hΦ_deriv t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    rw [(hΦ_deriv t).deriv, show e1 t = e t from congrArg e (unitClamp_id htI),
      show w1 t = Real.exp (-c * t) * ρ t by simp [w1, unitClamp_id htI], hU_eq t htI,
      show Real.exp (-c * t) * (e t - c * ∫ s in (0 : ℝ)..t, e s) - Real.exp (-c * t) * ρ t =
        Real.exp (-c * t) * (e t - c * (∫ s in (0 : ℝ)..t, e s) - ρ t) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hineq t htI])
  intro t ht
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  have hΦ0 : Φ 0 = 0 := by simp [Φ, U, W]
  have hW_le : W t ≤ ∫ s in (0 : ℝ)..t, ρ s := by
    rw [show W t = ∫ s in (0 : ℝ)..t, Real.exp (-c * s) * ρ s from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1] at hs; simp [w1, unitClamp_id ⟨hs.1, hs.2.trans ht.2⟩]]
    refine intervalIntegral.integral_mono_on ht.1
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hρ_cont).mono (Set.Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1)
      ((hρ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
      (hρ_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)).trans_eq (one_mul _)
  have h1 : Real.exp (-c * t) * (∫ s in (0 : ℝ)..t, e s) ≤ ∫ s in (0 : ℝ)..t, ρ s := by
    have h : Real.exp (-c * t) * U t ≤ W t := by linarith [hΦ_le, hΦ0]
    rw [hU_eq t ht] at h; exact h.trans hW_le
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (c * t))
  rw [← mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, one_mul] at h2
  linarith [mul_le_mul_of_nonneg_left h2 hc, hineq t ht]

/-- Uniform (`L∞`) corollary of `integral_gronwall_Icc`: if `ρ t ≤ M` on `[0, 1]`, then
`e t ≤ (1 + c * exp c) * M` on `[0, 1]`. -/
theorem integral_gronwall_sup {e ρ : ℝ → ℝ} {c M : ℝ} (hc : 0 ≤ c)
    (he_cont : ContinuousOn e (Set.Icc (0 : ℝ) 1)) (hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1))
    (hρ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ t) (hρ_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ≤ M)
    (hineq : ∀ t ∈ Set.Icc (0 : ℝ) 1, e t ≤ c * (∫ s in (0 : ℝ)..t, e s) + ρ t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, e t ≤ (1 + c * Real.exp c) * M := by
  have hM : 0 ≤ M := (hρ_nonneg 0 (Set.left_mem_Icc.mpr zero_le_one)).trans
    (hρ_le 0 (Set.left_mem_Icc.mpr zero_le_one))
  intro t ht
  have hpt := integral_gronwall_Icc hc he_cont hρ_cont hρ_nonneg hineq t ht
  have hint : ∫ s in (0 : ℝ)..t, ρ s ≤ M := by
    refine (intervalIntegral.integral_mono_on ht.1
      ((hρ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      intervalIntegrable_const fun s hs ↦ hρ_le s ⟨hs.1, hs.2.trans ht.2⟩).trans ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ht.2 hM).trans_eq (one_mul M)
  have hexp : Real.exp (c * t) ≤ Real.exp c := Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ρ s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hρ_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
  have hterm : c * Real.exp (c * t) * ∫ s in (0 : ℝ)..t, ρ s ≤ c * Real.exp c * M :=
    (by gcongr : c * Real.exp (c * t) * ∫ s in (0 : ℝ)..t, ρ s ≤
      c * Real.exp c * ∫ s in (0 : ℝ)..t, ρ s).trans
      (mul_le_mul_of_nonneg_left hint (by positivity))
  linarith [hρ_le t ht]

/-- `L²` corollary of `integral_gronwall_Icc`:
`√(∫ t in 0..1, (e t)²) ≤ (1 + c * exp c) * √(∫ t in 0..1, (ρ t)²)`. -/
theorem integral_gronwall_l2 {e ρ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (he_cont : ContinuousOn e (Set.Icc (0 : ℝ) 1)) (hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1))
    (he_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ e t) (hρ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ t)
    (hineq : ∀ t ∈ Set.Icc (0 : ℝ) 1, e t ≤ c * (∫ s in (0 : ℝ)..t, e s) + ρ t) :
    Real.sqrt (∫ t in (0 : ℝ)..1, (e t) ^ 2) ≤
      (1 + c * Real.exp c) * Real.sqrt (∫ t in (0 : ℝ)..1, (ρ t) ^ 2) := by
  set R : ℝ := Real.sqrt (∫ t in (0 : ℝ)..1, (ρ t) ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hρ_int1 : ∫ s in (0 : ℝ)..1, ρ s ≤ R := integral_le_sqrt_integral_sq_of_continuousOn hρ_cont
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, e t ≤ ρ t + c * Real.exp c * R := fun t ht ↦ by
    have hg := integral_gronwall_Icc hc he_cont hρ_cont hρ_nonneg hineq t ht
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hρ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) ht.1)
      ((hρ_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) ht.2)
    have htail : 0 ≤ ∫ s in t..1, ρ s :=
      intervalIntegral.integral_nonneg ht.2 fun s hs ↦ hρ_nonneg s ⟨ht.1.trans hs.1, hs.2⟩
    have hint_le : ∫ s in (0 : ℝ)..t, ρ s ≤ R :=
      (by linarith : _ ≤ ∫ s in (0 : ℝ)..1, ρ s).trans hρ_int1
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ρ s :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hρ_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
    have hexp : Real.exp (c * t) ≤ Real.exp c := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hterm : c * Real.exp (c * t) * ∫ s in (0 : ℝ)..t, ρ s ≤ c * Real.exp c * R :=
      (by gcongr : c * Real.exp (c * t) * ∫ s in (0 : ℝ)..t, ρ s ≤
        c * Real.exp c * ∫ s in (0 : ℝ)..t, ρ s).trans
        (mul_le_mul_of_nonneg_left hint_le (by positivity))
    linarith
  have hsq_int : ∫ t in (0 : ℝ)..1, (e t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (ρ t + c * Real.exp c * R) ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one
      ((he_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (((hρ_cont.add continuousOn_const).pow 2).intervalIntegrable_of_Icc zero_le_one)
      fun t ht ↦ pow_le_pow_left₀ (he_nonneg t ht) (hpt t ht) 2
  refine (Real.sqrt_le_sqrt hsq_int).trans ((l2Norm_add_le_of_continuousOn hρ_cont
    continuousOn_const).trans_eq ?_)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    Real.sqrt_sq (by positivity : 0 ≤ c * Real.exp c * R)]; ring

end Papers.arxiv_2510_05801
