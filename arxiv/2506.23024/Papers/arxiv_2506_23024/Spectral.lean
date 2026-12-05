module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré,
"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs",
arXiv:2506.23024 (v1), https://arxiv.org/abs/2506.23024v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import PaperLib.NumericalAnalysis.Approximation.BarycentricLagrange
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Chebyshev–Gauss–Lobatto Barycentric Interpolation and FFT Spectral Differentiation

This module formalizes the univariate Chebyshev–Gauss–Lobatto (CGL) nodal parameterization,
Salzer's scaled barycentric weights, second-form barycentric Lagrange interpolation, Lebesgue
constants, and Chebyshev FFT/DCT spectral differentiation from Liu, Baig, Lee, Dwaraknath, Rudra,
and Ré, *"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs"*
(`arXiv:2506.23024v1`, Sections 2.2, 4.1, and Appendix B.1.1).

## Main declarations

* `cglNode`, `cglNode_eq_clenshawCurtisNode`, `cglNode_eq_chebyshev_cglNode_rev`,
  `cglNode_mem_Icc`, `cglNode_zero`, `cglNode_last`, `strictAnti_cglNode`, `injective_cglNode`.
* `salzerWeight`, `salzerWeight_ne_zero`, `salzerWeight_eq_clenshawCurtisBarycentricWeight`,
  `barycentricWeight_cglNode`.
* `barycentricBasis`, `barycentricEval`, `barycentricBasis_node`, `barycentricEval_node`,
  `barycentricBasis_of_forall_ne`, `barycentricEval_of_forall_ne`, `barycentricBasis_sum_eq_one`,
  `barycentricEval_scale_invariant`, `barycentricBasis_linearIndependent`,
  `barycentricEval_exact_poly`.
* `lebesgueFunction`, `lebesgueConstant`, `lebesgueConstant_eq_lagrange`,
  `one_le_lebesgueConstant`, `lebesgueConstant_le_log`.
* `evenMirror`, `dft`, `idft`, `idft_dft`, `dft_idft`, `kEff`, `chebModeCoeff`,
  `chebFFTDerivative`, `chebFFTDerivative_eq_deriv_poly`, `chebFFTDerivative_eq_deriv_poly_all`.

## Source correspondence

* `sections/background.tex`: Definition 2.1 / Eq. (3).
* `sections/method.tex`: Section 4.1 (Model parameterization).
* `sections/appendix/method.tex`: Algorithm 2, Algorithm 3.
-/

@[expose] public section

namespace Papers.arxiv_2506_23024

open scoped Polynomial

/-! ### CGL Nodes, Salzer Weights, and Barycentric Lagrange Interpolation -/

section BarycentricInterpolation

/-- Chebyshev–Gauss–Lobatto (CGL) nodes `x_j = cos(j * π / N)` on `[-1, 1]` for `0 ≤ j ≤ N`. -/
noncomputable def cglNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  Real.cos ((j : ℝ) * Real.pi / (N : ℝ))

/-- Definitional expansion of `cglNode`. -/
theorem cglNode_def (N : ℕ) (j : Fin (N + 1)) :
    cglNode N j = Real.cos ((j : ℝ) * Real.pi / (N : ℝ)) := rfl

/-- Bridge identifying `cglNode` with `Polynomial.Chebyshev.clenshawCurtisNode`. -/
theorem cglNode_eq_clenshawCurtisNode (N : ℕ) (j : Fin (N + 1)) :
    cglNode N j = Polynomial.Chebyshev.clenshawCurtisNode N j := by
  rw [cglNode_def, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]

/-- Bridge identifying `cglNode N j` with the reversed ascending Chebyshev–Gauss–Lobatto
node `Polynomial.Chebyshev.cglNode (N + 1) j.rev` for `1 ≤ N`. -/
theorem cglNode_eq_chebyshev_cglNode_rev {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    cglNode N j = Polynomial.Chebyshev.cglNode (N + 1) j.rev := by
  rw [cglNode_def, Polynomial.Chebyshev.cglNode_of_two_le (by omega)]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub1 : (((N + 1 : ℕ) : ℝ) - 1) = (N : ℝ) := by push_cast; ring
  have hrev : ((j.rev : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by
    rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (Nat.lt_succ_iff.mp j.isLt)]
  rw [show ((j.rev : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) - 1) * Real.pi =
      Real.pi - (j : ℝ) * Real.pi / (N : ℝ) by rw [hsub1, hrev]; field_simp [hN_ne],
    Real.cos_pi_sub, neg_neg]

/-- Every CGL node lies in `[-1, 1]`. -/
theorem cglNode_mem_Icc (N : ℕ) (j : Fin (N + 1)) : cglNode N j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [cglNode_eq_clenshawCurtisNode]
  exact Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc N j

/-- The initial CGL node `cglNode N 0` equals `1`. -/
@[simp, grind =]
theorem cglNode_zero (N : ℕ) : cglNode N 0 = 1 := by
  rw [cglNode_eq_clenshawCurtisNode]
  exact Polynomial.Chebyshev.clenshawCurtisNode_zero N

/-- For `1 ≤ N`, the final CGL node `cglNode N ⟨N, ...⟩` equals `-1`. -/
theorem cglNode_last {N : ℕ} (hN : 1 ≤ N) : cglNode N ⟨N, Nat.lt_succ_self N⟩ = -1 := by
  have hrev : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).rev = ⟨0, by omega⟩ := by ext; simp
  rw [cglNode_eq_chebyshev_cglNode_rev hN, hrev]
  exact Polynomial.Chebyshev.cglNode_zero (N := N + 1) (by omega)

/-- The CGL nodes `cglNode N` are strictly decreasing on `Fin (N + 1)`. -/
theorem strictAnti_cglNode (N : ℕ) : StrictAnti (cglNode N) := fun i j hij ↦ by
  rw [cglNode_eq_clenshawCurtisNode, cglNode_eq_clenshawCurtisNode]
  exact Polynomial.Chebyshev.strictAnti_clenshawCurtisNode N hij

/-- The CGL nodes `cglNode N` are pairwise distinct on `Fin (N + 1)`. -/
theorem injective_cglNode (N : ℕ) : Function.Injective (cglNode N) :=
  (strictAnti_cglNode N).injective

/-- Salzer's scaled barycentric weights for CGL nodes:
`w_j = (-1)^j / (1 + δ_{j,0} + δ_{j,N})`. -/
noncomputable def salzerWeight (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) /
    (1 + (if j = 0 then (1 : ℝ) else 0) + (if (j : ℕ) = N then (1 : ℝ) else 0))

/-- Definitional expansion of `salzerWeight`. -/
theorem salzerWeight_def (N : ℕ) (j : Fin (N + 1)) :
    salzerWeight N j =
      (-1 : ℝ) ^ (j : ℕ) /
        (1 + (if j = 0 then (1 : ℝ) else 0) + (if (j : ℕ) = N then (1 : ℝ) else 0)) := rfl

/-- Every Salzer weight `salzerWeight N j` is nonzero. -/
theorem salzerWeight_ne_zero (N : ℕ) (j : Fin (N + 1)) : salzerWeight N j ≠ 0 := by
  rw [salzerWeight_def]
  have hden : (0 : ℝ) <
      1 + (if j = 0 then (1 : ℝ) else 0) + (if (j : ℕ) = N then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) hden.ne'

/-- For `1 ≤ N`, `salzerWeight N j` coincides identically with
`Polynomial.Chebyshev.clenshawCurtisBarycentricWeight N j`. -/
theorem salzerWeight_eq_clenshawCurtisBarycentricWeight {N : ℕ} (hN : 1 ≤ N)
    (j : Fin (N + 1)) :
    salzerWeight N j = Polynomial.Chebyshev.clenshawCurtisBarycentricWeight N j := by
  rw [salzerWeight_def, Polynomial.Chebyshev.clenshawCurtisBarycentricWeight_def]
  by_cases hj0 : (j : ℕ) = 0
  · have hj_fin : j = 0 := Fin.ext hj0
    have h0N : (0 : ℕ) ≠ N := by omega
    simp [hj_fin, h0N]; ring
  · have hj_fin : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
    by_cases hjN : (j : ℕ) = N
    · simp [hj_fin, hjN]; ring
    · simp [hj_fin, hjN]

/-- Exact Salzer formula for the true Lagrange barycentric weights on CGL nodes (`1 ≤ N`):
`Lagrange.barycentricWeight Finset.univ (cglNode N) j = (2 ^ (N - 1) / N) * salzerWeight N j`. -/
theorem barycentricWeight_cglNode {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    Lagrange.barycentricWeight Finset.univ (cglNode N) j =
      ((2 : ℝ) ^ (N - 1) / (N : ℝ)) * salzerWeight N j := by
  rw [show cglNode N = Polynomial.Chebyshev.clenshawCurtisNode N from
      _root_.funext (cglNode_eq_clenshawCurtisNode N),
    Polynomial.Chebyshev.barycentricWeight_clenshawCurtisNode hN j,
    salzerWeight_eq_clenshawCurtisBarycentricWeight hN j]

/-- Second-form barycentric Lagrange basis function on the `N + 1` CGL nodes (Algorithm 2). -/
noncomputable def barycentricBasis (N : ℕ) (j : Fin (N + 1)) (x : ℝ) : ℝ :=
  Lagrange.barycentricBasis Finset.univ (cglNode N) (salzerWeight N) j x

/-- Definitional expansion of `barycentricBasis`. -/
theorem barycentricBasis_def (N : ℕ) (j : Fin (N + 1)) (x : ℝ) :
    barycentricBasis N j x =
      Lagrange.barycentricBasis Finset.univ (cglNode N) (salzerWeight N) j x := rfl

/-- Barycentric Lagrange interpolant on the `N + 1` CGL nodes (Definition 2.1 / Eq. (3)). -/
noncomputable def barycentricEval (N : ℕ) (f : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  Lagrange.barycentricInterpolate Finset.univ (cglNode N) (salzerWeight N) f x

/-- Definitional expansion of `barycentricEval`. -/
theorem barycentricEval_def (N : ℕ) (f : Fin (N + 1) → ℝ) (x : ℝ) :
    barycentricEval N f x =
      Lagrange.barycentricInterpolate Finset.univ (cglNode N) (salzerWeight N) f x := rfl

/-- Expansion of `barycentricEval` as a linear combination of `barycentricBasis`. -/
theorem barycentricEval_eq_sum (N : ℕ) (f : Fin (N + 1) → ℝ) (x : ℝ) :
    barycentricEval N f x = ∑ j : Fin (N + 1), barycentricBasis N j x * f j :=
  Lagrange.barycentricInterpolate_apply Finset.univ (cglNode N) (salzerWeight N) f x

/-- Kronecker-delta property of `barycentricBasis` at CGL nodes. -/
@[simp]
theorem barycentricBasis_node (N : ℕ) (j k : Fin (N + 1)) :
    barycentricBasis N j (cglNode N k) = if j = k then 1 else 0 :=
  Lagrange.barycentricBasis_node (salzerWeight N) (injective_cglNode N).injOn
    (Finset.mem_univ j) (Finset.mem_univ k)

/-- Exact nodal interpolation property: `barycentricEval N f (cglNode N k) = f k`. -/
@[simp]
theorem barycentricEval_node (N : ℕ) (f : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    barycentricEval N f (cglNode N k) = f k := by
  rw [barycentricEval_eq_sum]; simp [barycentricBasis_node]

/-- Off-node rational formula for `barycentricBasis` away from all CGL nodes. -/
theorem barycentricBasis_of_forall_ne (N : ℕ) (j : Fin (N + 1)) {x : ℝ}
    (hx : ∀ k : Fin (N + 1), x ≠ cglNode N k) :
    barycentricBasis N j x =
      (salzerWeight N j / (x - cglNode N j)) /
        ∑ k : Fin (N + 1), (salzerWeight N k / (x - cglNode N k)) :=
  Lagrange.barycentricBasis_of_forall_ne (salzerWeight N) j (fun k _ ↦ hx k)

/-- Off-node second barycentric ratio formula for `barycentricEval` away from all CGL nodes. -/
theorem barycentricEval_of_forall_ne (N : ℕ) (f : Fin (N + 1) → ℝ) {x : ℝ}
    (hx : ∀ k : Fin (N + 1), x ≠ cglNode N k) :
    barycentricEval N f x =
      (∑ j : Fin (N + 1), (salzerWeight N j / (x - cglNode N j)) * f j) /
        ∑ j : Fin (N + 1), (salzerWeight N j / (x - cglNode N j)) := by
  rw [barycentricEval_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [barycentricBasis_of_forall_ne N j hx, div_mul_eq_mul_div]

private lemma sum_salzerWeight_div_ne_zero (N : ℕ) {x : ℝ}
    (hx : ∀ k : Fin (N + 1), x ≠ cglNode N k) :
    ∑ j : Fin (N + 1), salzerWeight N j / (x - cglNode N j) ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Fin.sum_univ_one]
    exact div_ne_zero (salzerWeight_ne_zero 0 0) (sub_ne_zero.mpr (hx 0))
  · have hc_ne : ((N : ℝ) / (2 : ℝ) ^ (N - 1)) ≠ 0 := by positivity
    have hsum_true := Lagrange.sum_barycentricWeight_div_eq_inv_eval_nodalPoly
      Finset.univ_nonempty (injective_cglNode N).injOn (fun k _ ↦ hx k)
    have hnodal_ne : (Lagrange.nodalPoly Finset.univ (cglNode N)).eval x ≠ 0 :=
      Lagrange.eval_nodalPoly_ne_zero_of_forall_ne (fun k _ ↦ hx k)
    have hcongr : ∑ j : Fin (N + 1), salzerWeight N j / (x - cglNode N j) =
        ((N : ℝ) / (2 : ℝ) ^ (N - 1)) *
          ∑ j : Fin (N + 1), Lagrange.barycentricWeight Finset.univ (cglNode N) j /
            (x - cglNode N j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [barycentricWeight_cglNode hN j]
      have h2_ne : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h2_ne, hN_ne]
    rw [hcongr, hsum_true]
    exact mul_ne_zero hc_ne (inv_ne_zero hnodal_ne)

/-- Partition of unity: the barycentric basis functions on CGL nodes sum to `1` on `ℝ`. -/
theorem barycentricBasis_sum_eq_one (N : ℕ) (x : ℝ) :
    ∑ j : Fin (N + 1), barycentricBasis N j x = 1 := by
  by_cases hnode : ∃ k : Fin (N + 1), x = cglNode N k
  · rcases hnode with ⟨k, rfl⟩; simp [barycentricBasis_node]
  · have hx : ∀ k : Fin (N + 1), x ≠ cglNode N k := fun k hxk ↦ hnode ⟨k, hxk⟩
    have hden := sum_salzerWeight_div_ne_zero N hx
    have hcongr : ∑ j : Fin (N + 1), barycentricBasis N j x =
        (∑ j : Fin (N + 1), salzerWeight N j / (x - cglNode N j)) /
          (∑ j : Fin (N + 1), salzerWeight N j / (x - cglNode N j)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ barycentricBasis_of_forall_ne N j hx
    rw [hcongr, div_self hden]

/-- Scale invariance of the second barycentric formula under nonzero weight scaling `c ≠ 0`. -/
theorem barycentricEval_scale_invariant (N : ℕ) (f : Fin (N + 1) → ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : ℝ) :
    Lagrange.barycentricInterpolate Finset.univ (cglNode N) (fun j ↦ c * salzerWeight N j) f x =
      barycentricEval N f x :=
  Lagrange.barycentricInterpolate_const_mul Finset.univ (cglNode N) (salzerWeight N) f hc x

/-- Homogeneity of `barycentricEval` under scaling nodal values. -/
theorem barycentricEval_const_mul (N : ℕ) (c : ℝ) (f : Fin (N + 1) → ℝ) (x : ℝ) :
    barycentricEval N (fun j ↦ c * f j) x = c * barycentricEval N f x := by
  simp only [barycentricEval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Additivity of `barycentricEval` in the nodal values. -/
theorem barycentricEval_add (N : ℕ) (f g : Fin (N + 1) → ℝ) (x : ℝ) :
    barycentricEval N (f + g) x = barycentricEval N f x + barycentricEval N g x := by
  simp only [barycentricEval_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linear independence of the `N + 1` barycentric basis functions over `ℝ`. -/
theorem barycentricBasis_linearIndependent (N : ℕ) :
    LinearIndependent ℝ (barycentricBasis N) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hval := congrFun hc (cglNode N k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, barycentricBasis_node,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply] at hval
  exact hval

/-- For `1 ≤ N`, `barycentricBasis N j x` equals the Lagrange cardinal polynomial evaluation
`(Lagrange.basis Finset.univ (cglNode N) j).eval x`. -/
theorem barycentricBasis_eq_eval_basis {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) (x : ℝ) :
    barycentricBasis N j x = (Lagrange.basis Finset.univ (cglNode N) j).eval x := by
  rw [barycentricBasis_def,
    show cglNode N = Polynomial.Chebyshev.clenshawCurtisNode N from
      _root_.funext (cglNode_eq_clenshawCurtisNode N),
    show salzerWeight N = Polynomial.Chebyshev.clenshawCurtisBarycentricWeight N from
      _root_.funext (salzerWeight_eq_clenshawCurtisBarycentricWeight hN)]
  exact Polynomial.Chebyshev.barycentricBasis_clenshawCurtisNode_eq_eval_basis hN j x

/-- Exact polynomial reproduction: for any `N : ℕ` and `p : ℝ[X]` with `p.natDegree ≤ N`,
`barycentricEval N (fun j ↦ p.eval (cglNode N j)) x = p.eval x` everywhere on `ℝ`. -/
theorem barycentricEval_exact_poly (N : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N) (x : ℝ) :
    barycentricEval N (fun j ↦ p.eval (cglNode N j)) x = p.eval x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hp)
    simp only [Polynomial.eval_C, barycentricEval_eq_sum]
    rw [← Finset.sum_mul, barycentricBasis_sum_eq_one 0 x, one_mul]
  · rw [barycentricEval_def,
      show cglNode N = Polynomial.Chebyshev.clenshawCurtisNode N from
        _root_.funext (cglNode_eq_clenshawCurtisNode N),
      show salzerWeight N = Polynomial.Chebyshev.clenshawCurtisBarycentricWeight N from
        _root_.funext (salzerWeight_eq_clenshawCurtisBarycentricWeight hN),
      Polynomial.Chebyshev.barycentricInterpolate_clenshawCurtisNode_eq_eval_interpolate hN]
    have hdeg : p.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_of_natDegree_le hp).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))
    rw [← Lagrange.eq_interpolate (Polynomial.Chebyshev.injective_clenshawCurtisNode N).injOn hdeg]

/-- Lebesgue function `Λ_N(x) = ∑_{j=0}^N |L_j(x)|` associated with the CGL barycentric basis. -/
noncomputable def lebesgueFunction (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (N + 1), |barycentricBasis N j x|

/-- Definitional expansion of `lebesgueFunction`. -/
theorem lebesgueFunction_def (N : ℕ) (x : ℝ) :
    lebesgueFunction N x = ∑ j : Fin (N + 1), |barycentricBasis N j x| := rfl

/-- Lebesgue constant `Λ_N = sup_{x ∈ [-1, 1]} Λ_N(x)` for CGL interpolation. -/
noncomputable def lebesgueConstant (N : ℕ) : ℝ :=
  sSup (lebesgueFunction N '' Set.Icc (-1 : ℝ) 1)

/-- Definitional expansion of `lebesgueConstant`. -/
theorem lebesgueConstant_def (N : ℕ) :
    lebesgueConstant N = sSup (lebesgueFunction N '' Set.Icc (-1 : ℝ) 1) := rfl

/-- Bridge identifying `lebesgueConstant N` with
`Lagrange.lebesgueConstant (-1) 1 (cglNode N)` for `1 ≤ N`. -/
theorem lebesgueConstant_eq_lagrange {N : ℕ} (hN : 1 ≤ N) :
    lebesgueConstant N = Lagrange.lebesgueConstant (-1) 1 (cglNode N) := by
  have hfn : ∀ t : Set.Icc (-1 : ℝ) 1,
      lebesgueFunction N t.1 = Lagrange.lebesgueFunction (-1) 1 (cglNode N) t := fun t ↦ by
    rw [lebesgueFunction_def, Lagrange.lebesgueFunction_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [barycentricBasis_eq_eval_basis hN j t.1]
  have hnonneg : ∀ t : Set.Icc (-1 : ℝ) 1,
      0 ≤ Lagrange.lebesgueFunction (-1) 1 (cglNode N) t := fun t ↦ by
    rw [Lagrange.lebesgueFunction_apply]; exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hne : (lebesgueFunction N '' Set.Icc (-1 : ℝ) 1).Nonempty :=
    ⟨lebesgueFunction N 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hub : ∀ y ∈ lebesgueFunction N '' Set.Icc (-1 : ℝ) 1,
      y ≤ Lagrange.lebesgueConstant (-1) 1 (cglNode N) := by
    rintro y ⟨x, hx, rfl⟩
    let t : Set.Icc (-1 : ℝ) 1 := ⟨x, hx⟩
    rw [hfn t]
    exact (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs, Lagrange.lebesgueConstant_def] using
        ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction (-1) 1 (cglNode N)) t)
  have hbdd : BddAbove (lebesgueFunction N '' Set.Icc (-1 : ℝ) 1) := ⟨_, hub⟩
  refine le_antisymm (csSup_le hne hub) ?_
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ (le_csSup_of_le hbdd ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    (by rw [hfn ⟨0, ⟨by norm_num, by norm_num⟩⟩]; exact hnonneg _))).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t), ← hfn t]
  exact le_csSup hbdd ⟨t.1, t.2, rfl⟩

/-- Lower bound `1 ≤ lebesgueConstant N` for all `1 ≤ N`. -/
theorem one_le_lebesgueConstant {N : ℕ} (hN : 1 ≤ N) : 1 ≤ lebesgueConstant N := by
  rw [lebesgueConstant_eq_lagrange hN]
  exact Lagrange.one_le_lebesgueConstant (cglNode_mem_Icc N) (injective_cglNode N)

/-- Logarithmic upper bound `lebesgueConstant N ≤ 2 * π + 6 + 3 * log N` for all `1 ≤ N`. -/
theorem lebesgueConstant_le_log {N : ℕ} (hN : 1 ≤ N) :
    lebesgueConstant N ≤ 2 * Real.pi + 6 + 3 * Real.log N := by
  rw [lebesgueConstant_eq_lagrange hN,
    show cglNode N = Polynomial.Chebyshev.clenshawCurtisNode N from
      _root_.funext (cglNode_eq_clenshawCurtisNode N)]
  exact Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le hN

end BarycentricInterpolation

/-! ### Chebyshev FFT / DCT Spectral Differentiation (Algorithm 3) -/

section ChebyshevFFT

/-- Even mirror extension `V = [u_0, u_1, ..., u_N, u_{N-1}, ..., u_1]` of length `2 * N`. -/
def evenMirror (N : ℕ) (u : Fin (N + 1) → ℝ) (j : Fin (2 * N)) : ℝ :=
  if hj : (j : ℕ) ≤ N then u ⟨j, Nat.lt_succ_of_le hj⟩
  else u ⟨2 * N - j, by omega⟩

/-- Definitional expansion of `evenMirror`. -/
theorem evenMirror_def (N : ℕ) (u : Fin (N + 1) → ℝ) (j : Fin (2 * N)) :
    evenMirror N u j =
      if hj : (j : ℕ) ≤ N then u ⟨j, Nat.lt_succ_of_le hj⟩
      else u ⟨2 * N - j, by omega⟩ := rfl

/-- Complex root-of-unity exponential `exp(2π i a b / M)`. -/
noncomputable def cexp2pi (M : ℕ) (a : ℤ) (b : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (M : ℂ))

/-- Definitional expansion of `cexp2pi`. -/
theorem cexp2pi_def (M : ℕ) (a : ℤ) (b : ℕ) :
    cexp2pi M a b = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (M : ℂ)) := rfl

/-- Zero-frequency identity `cexp2pi M 0 b = 1`. -/
@[simp]
theorem cexp2pi_zero_left (M b : ℕ) : cexp2pi M 0 b = 1 := by
  simp [cexp2pi]

/-- Multiplicative law for `cexp2pi` in the frequency index. -/
theorem cexp2pi_mul_cexp2pi {M : ℕ} (hM : 1 ≤ M) (a₁ a₂ : ℤ) (b : ℕ) :
    cexp2pi M a₁ b * cexp2pi M a₂ b = cexp2pi M (a₁ + a₂) b := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [cexp2pi, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hM_ne]

/-- Discrete Fourier transform `dft M v k = ∑_{j=0}^{M-1} v_j exp(-2π i j k / M)`. -/
noncomputable def dft (M : ℕ) (v : Fin M → ℂ) (k : Fin M) : ℂ :=
  ∑ j : Fin M, v j * cexp2pi M (-((j : ℤ) * (k : ℤ))) 1

/-- Definitional expansion of `dft`. -/
theorem dft_def (M : ℕ) (v : Fin M → ℂ) (k : Fin M) :
    dft M v k = ∑ j : Fin M, v j * cexp2pi M (-((j : ℤ) * (k : ℤ))) 1 := rfl

/-- Inverse discrete Fourier transform
`idft M w j = (1 / M) ∑_{k=0}^{M-1} w_k exp(2π i j k / M)`. -/
noncomputable def idft (M : ℕ) (w : Fin M → ℂ) (j : Fin M) : ℂ :=
  (1 / (M : ℂ)) * ∑ k : Fin M, w k * cexp2pi M ((j : ℤ) * (k : ℤ)) 1

/-- Definitional expansion of `idft`. -/
theorem idft_def (M : ℕ) (w : Fin M → ℂ) (j : Fin M) :
    idft M w j = (1 / (M : ℂ)) * ∑ k : Fin M, w k * cexp2pi M ((j : ℤ) * (k : ℤ)) 1 := rfl

/-- Discrete orthogonality of `cexp2pi` on `Fin M`. -/
theorem sum_cexp2pi_fin {M : ℕ} (hM : 1 ≤ M) (r : ℤ) :
    ∑ j : Fin M, cexp2pi M r j = if ((M : ℤ) ∣ r) then (M : ℂ) else 0 := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : ℂ := cexp2pi M r 1
  have hpow : ∀ j : ℕ, cexp2pi M r j = w ^ j := fun j ↦ by
    dsimp only [w, cexp2pi]; rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ cexp2pi M r j),
    Finset.sum_congr rfl fun j _ ↦ hpow j]
  by_cases hdvd : (M : ℤ) ∣ r
  · rcases hdvd with ⟨q, rfl⟩
    have hw1 : w = 1 := by
      dsimp only [w, cexp2pi]
      rw [show 2 * Real.pi * Complex.I * ((M * q : ℤ) : ℂ) * (1 : ℕ) / (M : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hM_ne]]
      exact Complex.exp_eq_one_iff.mpr ⟨q, rfl⟩
    split_ifs with h
    · simp [hw1]
    · exact absurd ⟨q, rfl⟩ h
  · have hw_ne : w ≠ 1 := by
      intro hw1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hw1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcz : (r : ℂ) = ((M * q : ℤ) : ℂ) := by
        have hmul := congrArg (· * (M : ℂ)) hq
        rw [div_mul_cancel₀ _ hM_ne] at hmul
        exact mul_left_cancel₀ h2piI (by push_cast; linear_combination hmul)
      exact hdvd ⟨q, Int.cast_injective hcz⟩
    have hwM : w ^ M = 1 := by
      rw [← hpow M]; dsimp only [cexp2pi]
      rw [show 2 * Real.pi * Complex.I * (r : ℂ) * (M : ℂ) / (M : ℂ) =
        (r : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hM_ne]]
      exact Complex.exp_eq_one_iff.mpr ⟨r, rfl⟩
    simp [hdvd, geom_sum_eq hw_ne M, hwM]

/-- Kronecker-delta orthogonality of `cexp2pi` for differences `a - b` in `Fin M`. -/
theorem sum_cexp2pi_sub_fin {M : ℕ} (hM : 1 ≤ M) (a b : Fin M) :
    ∑ j : Fin M, cexp2pi M ((a : ℤ) - (b : ℤ)) j = if a = b then (M : ℂ) else 0 := by
  have ha : (a : ℤ) < M := Int.ofNat_lt.mpr a.isLt
  have hb : (b : ℤ) < M := Int.ofNat_lt.mpr b.isLt
  have ha0 : 0 ≤ (a : ℤ) := Int.natCast_nonneg _
  have hb0 : 0 ≤ (b : ℤ) := Int.natCast_nonneg _
  have hdvd : ((M : ℤ) ∣ ((a : ℤ) - (b : ℤ))) ↔ a = b := by
    constructor
    · rintro ⟨q, hq⟩; have hq0 : q = 0 := by nlinarith
      subst hq0; exact Fin.ext (by omega)
    · rintro rfl; simp
  rw [sum_cexp2pi_fin hM ((a : ℤ) - (b : ℤ))]
  simp only [hdvd]

/-- Left-inversion of the discrete Fourier transform: `idft M (dft M v) = v` for `1 ≤ M`. -/
theorem idft_dft {M : ℕ} (hM : 1 ≤ M) (v : Fin M → ℂ) : idft M (dft M v) = v := by
  ext m
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [idft, dft, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcongr : (∑ j : Fin M, ∑ k : Fin M,
      v j * cexp2pi M (-((j : ℤ) * (k : ℤ))) 1 * cexp2pi M ((m : ℤ) * (k : ℤ)) 1) =
      ∑ j : Fin M, (if m = j then v j * (M : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : (∑ k : Fin M,
        v j * cexp2pi M (-((j : ℤ) * (k : ℤ))) 1 * cexp2pi M ((m : ℤ) * (k : ℤ)) 1) =
        v j * ∑ k : Fin M, cexp2pi M ((m : ℤ) - (j : ℤ)) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, cexp2pi_mul_cexp2pi hM]
      simp only [cexp2pi]; congr 2; push_cast; ring
    rw [hinner, sum_cexp2pi_sub_fin hM m j]
    split_ifs <;> ring
  rw [hcongr, Finset.sum_ite_eq]
  split_ifs with hm
  · field_simp [hM_ne]
  · exact absurd (Finset.mem_univ m) hm

/-- Right-inversion of the discrete Fourier transform: `dft M (idft M w) = w` for `1 ≤ M`. -/
theorem dft_idft {M : ℕ} (hM : 1 ≤ M) (w : Fin M → ℂ) : dft M (idft M w) = w := by
  ext m
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [dft, idft, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcongr : (∑ k : Fin M, ∑ j : Fin M,
      (1 / (M : ℂ)) * (w k * cexp2pi M ((j : ℤ) * (k : ℤ)) 1) *
        cexp2pi M (-((j : ℤ) * (m : ℤ))) 1) =
      ∑ k : Fin M, (if k = m then ((1 / (M : ℂ)) * w k) * (M : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : (∑ j : Fin M,
        (1 / (M : ℂ)) * (w k * cexp2pi M ((j : ℤ) * (k : ℤ)) 1) *
          cexp2pi M (-((j : ℤ) * (m : ℤ))) 1) =
        ((1 / (M : ℂ)) * w k) * ∑ j : Fin M, cexp2pi M ((k : ℤ) - (m : ℤ)) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (1 / (M : ℂ)) * (w k * cexp2pi M ((j : ℤ) * (k : ℤ)) 1) *
            cexp2pi M (-((j : ℤ) * (m : ℤ))) 1
          = ((1 / (M : ℂ)) * w k) *
              (cexp2pi M ((j : ℤ) * (k : ℤ)) 1 * cexp2pi M (-((j : ℤ) * (m : ℤ))) 1) := by ring
        _ = ((1 / (M : ℂ)) * w k) * cexp2pi M ((k : ℤ) - (m : ℤ)) j := by
            rw [cexp2pi_mul_cexp2pi hM]; simp only [cexp2pi]; congr 2; push_cast; ring
    rw [hinner, sum_cexp2pi_sub_fin hM k m]
    split_ifs <;> ring
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs with hm
  · field_simp [hM_ne]
  · exact absurd (Finset.mem_univ m) hm

/-- Signed frequency index `k_eff` in Algorithm 3: `k` for `k ≤ N`, and `k - 2N` for `k > N`. -/
def kEff (N : ℕ) (k : Fin (2 * N)) : ℤ :=
  if (k : ℕ) ≤ N then (k : ℤ) else (k : ℤ) - 2 * (N : ℤ)

/-- Discrete Chebyshev expansion coefficient `uHat n` extracted from the even-mirrored `2N`-point
DFT (Algorithm 3). -/
noncomputable def chebModeCoeff (N : ℕ) (u : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : ℝ :=
  if hN : N = 0 then u ⟨0, by omega⟩
  else
    let vHat := dft (2 * N) (fun j ↦ (evenMirror N u j : ℂ)) ⟨n, by omega⟩
    vHat.re / ((N : ℝ) * (1 + (if n = 0 then (1 : ℝ) else 0) + (if (n : ℕ) = N then 1 else 0)))

/-- Chebyshev FFT spectral derivative operator (Algorithm 3) mapping nodal values
`u = (u_0, ..., u_N)` on CGL nodes to derivative values `(d_0, ..., d_N)` at CGL nodes. -/
noncomputable def chebFFTDerivative (N : ℕ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  if hN : N = 0 then fun _ ↦ 0
  else
    let vHat := dft (2 * N) (fun j ↦ (evenMirror N u j : ℂ))
    let wHat : Fin (2 * N) → ℂ := fun k ↦ Complex.I * (kEff N k : ℂ) * vHat k
    let w := idft (2 * N) wHat
    fun j ↦
      if j = 0 then
        ∑ n : Fin (N + 1), (n : ℝ) ^ 2 * chebModeCoeff N u n
      else if (j : ℕ) = N then
        ∑ n : Fin (N + 1), (-1 : ℝ) ^ ((n : ℕ) + 1) * (n : ℝ) ^ 2 * chebModeCoeff N u n
      else
        -(w ⟨j, by omega⟩).re / Real.sqrt (1 - (cglNode N j) ^ 2)

/-- Zero-grid base case `chebFFTDerivative 0 u = 0`. -/
theorem chebFFTDerivative_zero (u : Fin 1 → ℝ) :
    chebFFTDerivative 0 u = fun _ ↦ 0 := rfl

/-- Zero-grid coordinate base case `chebFFTDerivative 0 u j = 0`. -/
@[simp]
theorem chebFFTDerivative_zero_apply (u : Fin 1 → ℝ) (j : Fin 1) :
    chebFFTDerivative 0 u j = 0 := rfl

private lemma evenMirror_cos_cglNode {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (j : Fin (2 * N)) :
    evenMirror N (fun r ↦ Real.cos ((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ))) j =
      Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [evenMirror_def]
  split_ifs with hj
  · rfl
  · have hcast : ((2 * N - (j : ℕ) : ℕ) : ℝ) = 2 * (N : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (Nat.le_of_lt j.isLt)]; push_cast; rfl
    rw [show (m : ℝ) * ((2 * N - (j : ℕ) : ℕ) : ℝ) * Real.pi / (N : ℝ) =
        -((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) + (m : ℤ) * (2 * Real.pi) by
          rw [hcast]; push_cast; field_simp [hN_ne]; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma dft_evenMirror_T {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1)) (k : Fin (2 * N)) :
    dft (2 * N) (fun j ↦ (evenMirror N (fun r ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval
        (cglNode N r)) j : ℂ)) k =
      (if (k : ℕ) = (m : ℕ) then (N : ℂ) else 0) +
        (if (k : ℕ) + (m : ℕ) = 0 ∨ (k : ℕ) + (m : ℕ) = 2 * N then (N : ℂ) else 0) := by
  have h2N : 1 ≤ 2 * N := by omega
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr_val : ∀ j : Fin (2 * N),
      (evenMirror N (fun r ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r)) j : ℂ) =
        (1 / 2 : ℂ) * (cexp2pi (2 * N) (m : ℤ) j + cexp2pi (2 * N) (-(m : ℤ)) j) := by
    intro j
    have hm1 : (fun r : Fin (N + 1) ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r)) =
        fun r : Fin (N + 1) ↦ Real.cos ((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) :=
      _root_.funext fun r ↦ by
        rw [cglNode_def, Polynomial.Chebyshev.T_real_cos]; congr 1; push_cast; ring
    rw [hm1, evenMirror_cos_cglNode hN (m : ℕ) j, Complex.ofReal_cos, Complex.cos]
    simp only [cexp2pi]
    rw [show (((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (j : ℂ) / ((2 * N : ℕ) : ℂ) by
          push_cast; field_simp [hN_ne],
      show -(((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (j : ℂ) / ((2 * N : ℕ) : ℂ) by
          push_cast; field_simp [hN_ne]]
    ring
  rw [dft]
  have hsplit : (∑ j : Fin (2 * N),
      (evenMirror N (fun r ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r)) j : ℂ) *
        cexp2pi (2 * N) (-((j : ℤ) * (k : ℤ))) 1) =
      (1 / 2 : ℂ) * (∑ j : Fin (2 * N), cexp2pi (2 * N) ((m : ℤ) - (k : ℤ)) j) +
      (1 / 2 : ℂ) * (∑ j : Fin (2 * N), cexp2pi (2 * N) (-(m : ℤ) - (k : ℤ)) j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcongr_val j]
    calc (1 / 2 : ℂ) * (cexp2pi (2 * N) (m : ℤ) j + cexp2pi (2 * N) (-(m : ℤ)) j) *
          cexp2pi (2 * N) (-((j : ℤ) * (k : ℤ))) 1
        = (1 / 2 : ℂ) * (cexp2pi (2 * N) (m : ℤ) j * cexp2pi (2 * N) (-((j : ℤ) * (k : ℤ))) 1) +
          (1 / 2 : ℂ) * (cexp2pi (2 * N) (-(m : ℤ)) j *
            cexp2pi (2 * N) (-((j : ℤ) * (k : ℤ))) 1) := by ring
      _ = _ := by
          simp only [cexp2pi, ← Complex.exp_add]
          congr 2 <;> · congr 1; push_cast; field_simp [hN_ne]; ring
  rw [hsplit, sum_cexp2pi_fin h2N ((m : ℤ) - (k : ℤ)),
    sum_cexp2pi_fin h2N (-(m : ℤ) - (k : ℤ))]
  have hm_le : (m : ℤ) ≤ N := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp m.isLt)
  have hk_lt : (k : ℤ) < 2 * N := Int.ofNat_lt.mpr k.isLt
  have hm0 : 0 ≤ (m : ℤ) := Int.natCast_nonneg _
  have hk0 : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
  have hN_ge : (1 : ℤ) ≤ N := Int.ofNat_le.mpr hN
  have hdvd1 : (((2 * N : ℕ) : ℤ) ∣ ((m : ℤ) - (k : ℤ))) ↔ (k : ℕ) = (m : ℕ) := by
    constructor
    · rintro ⟨q, hq⟩; push_cast at hq; have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    · intro hkm; rw [hkm]; simp
  have hdvd2 : (((2 * N : ℕ) : ℤ) ∣ (-(m : ℤ) - (k : ℤ))) ↔
      (k : ℕ) + (m : ℕ) = 0 ∨ (k : ℕ) + (m : ℕ) = 2 * N := by
    constructor
    · rintro ⟨q, hq⟩
      have hq' : -(m : ℤ) - (k : ℤ) = 2 * (N : ℤ) * q := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using hq
      have hq_ge : -1 ≤ q := by nlinarith
      have hq_le : q ≤ 0 := by nlinarith
      rcases (by omega : q = 0 ∨ q = -1) with rfl | rfl <;> omega
    · rintro (h0 | h2)
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
  simp only [hdvd1, hdvd2]
  split_ifs <;> push_cast <;> ring

private lemma chebModeCoeff_T {N : ℕ} (hN : 1 ≤ N) (m n : Fin (N + 1)) :
    chebModeCoeff N (fun r ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r)) n =
      if n = m then 1 else 0 := by
  have hN0 : N ≠ 0 := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  rw [chebModeCoeff]; simp only [eq_false hN0, ↓reduceDIte]
  rw [dft_evenMirror_T hN m ⟨n, by omega⟩, Complex.add_re]
  have hre1 : (if (n : ℕ) = (m : ℕ) then (N : ℂ) else 0).re =
      if n = m then (N : ℝ) else 0 := by
    split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]
  have hre2 : (if (n : ℕ) + (m : ℕ) = 0 ∨ (n : ℕ) + (m : ℕ) = 2 * N then (N : ℂ) else 0).re =
      if (n : ℕ) + (m : ℕ) = 0 ∨ (n : ℕ) + (m : ℕ) = 2 * N then (N : ℝ) else 0 := by
    split_ifs <;> simp
  rw [hre1, hre2]
  have hn_le : (n : ℕ) ≤ N := Nat.lt_succ_iff.mp n.isLt
  have hm_le : (m : ℕ) ≤ N := Nat.lt_succ_iff.mp m.isLt
  simp only [Fin.ext_iff, Fin.val_zero]
  split_ifs
  all_goals first
    | omega
    | (field_simp [hN_ne]; ring)

private lemma re_I_mul_kEff_cexp2pi {N : ℕ} (hN : 1 ≤ N) (k : Fin (2 * N)) (j : ℕ) :
    (Complex.I * (kEff N k : ℂ) * (N : ℂ) * cexp2pi (2 * N) ((j : ℤ) * (k : ℤ)) 1).re =
      -((kEff N k : ℝ) * (N : ℝ) * Real.sin ((kEff N k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) := by
  have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : cexp2pi (2 * N) ((j : ℤ) * (k : ℤ)) 1 =
      Complex.exp ((((kEff N k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    simp only [cexp2pi, kEff]
    split_ifs
    · congr 1; push_cast; field_simp [hN_neC]
    · rw [show 2 * Real.pi * Complex.I * (((j : ℤ) * (k : ℤ) : ℤ) : ℂ) * (1 : ℕ) /
          ((2 * N : ℕ) : ℂ) =
          (((((k : ℤ) - 2 * (N : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) *
            Complex.I + ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hN_neC]; ring,
        Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨j, rfl⟩, mul_one]
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsimp : Complex.I * (kEff N k : ℂ) * (N : ℂ) *
      (Real.cos ((kEff N k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) +
        Real.sin ((kEff N k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) * Complex.I) =
      (((-((kEff N k : ℝ) * (N : ℝ) * Real.sin ((kEff N k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) :
        ℝ) : ℂ) +
       ((((kEff N k : ℝ) * (N : ℝ) * Real.cos ((kEff N k : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) :
        ℝ) : ℂ) * Complex.I)) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hsimp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma chebFFTDerivative_T {N : ℕ} (hN : 1 ≤ N) (m j : Fin (N + 1)) :
    chebFFTDerivative N (fun r ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r)) j =
      (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (m : ℕ))).eval (cglNode N j) := by
  have hN0 : N ≠ 0 := by omega
  have hN_neR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  rw [chebFFTDerivative]; simp only [eq_false hN0, ↓reduceDIte]
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte, cglNode_zero]
    have hcongr : (∑ n : Fin (N + 1), (n : ℝ) ^ 2 *
        chebModeCoeff N (fun r ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r)) n) =
        ∑ n : Fin (N + 1), (if n = m then (n : ℝ) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [chebModeCoeff_T hN m n]; split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq']
    simp [Polynomial.Chebyshev.derivative_T_eval_one]
  · by_cases hjN : (j : ℕ) = N
    · have hj_last : j = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hjN
      simp only [hj0, hjN, ↓reduceIte]
      rw [hj_last, cglNode_last hN]
      have hcongr : (∑ n : Fin (N + 1), (-1 : ℝ) ^ ((n : ℕ) + 1) * (n : ℝ) ^ 2 *
          chebModeCoeff N (fun r ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r)) n) =
          ∑ n : Fin (N + 1), (if n = m then (-1 : ℝ) ^ ((n : ℕ) + 1) * (n : ℝ) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [chebModeCoeff_T hN m n]; split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq']
      simp [Polynomial.Chebyshev.derivative_T_eval_neg_one]
    · simp only [hj0, hjN, ↓reduceIte]
      have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      have hj_lt : (j : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjN
      let j2 : Fin (2 * N) := ⟨j, by omega⟩
      let m2 : Fin (2 * N) := ⟨m, by omega⟩
      let k0 : Fin (2 * N) := ⟨(2 * N - m) % (2 * N), Nat.mod_lt _ (by omega)⟩
      have hm_le : (m : ℕ) ≤ N := Nat.lt_succ_iff.mp m.isLt
      have hk0_iff : ∀ k : Fin (2 * N),
          ((k : ℕ) + (m : ℕ) = 0 ∨ (k : ℕ) + (m : ℕ) = 2 * N) ↔ k = k0 := by
        intro k
        by_cases hm0 : (m : ℕ) = 0
        · have hk0_val : (k0 : ℕ) = 0 := by dsimp [k0]; rw [hm0, Nat.sub_zero, Nat.mod_self]
          exact ⟨fun hk ↦ Fin.ext (by omega), fun hk ↦ Or.inl (by rw [hk, hk0_val, hm0])⟩
        · have hk0_val : (k0 : ℕ) = 2 * N - m := by
            dsimp [k0]; exact Nat.mod_eq_of_lt (by omega)
          exact ⟨fun hk ↦ Fin.ext (by omega), fun hk ↦ Or.inr (by rw [hk, hk0_val]; omega)⟩
      have hterm_k0 : (kEff N k0 : ℝ) *
          Real.sin ((kEff N k0 : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) =
          (m : ℝ) * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) := by
        by_cases hm0 : (m : ℕ) = 0
        · have hk0_val : (k0 : ℕ) = 0 := by dsimp [k0]; rw [hm0, Nat.sub_zero, Nat.mod_self]
          have hke : kEff N k0 = 0 := by
            rw [kEff]; simp [hk0_val]
          rw [hke, hm0]; simp
        · by_cases hmN : (m : ℕ) = N
          · have hk0_val : (k0 : ℕ) = N := by
              dsimp [k0]; rw [hmN, show 2 * N - N = N by omega]; exact Nat.mod_eq_of_lt (by omega)
            have hke : kEff N k0 = N := by
              rw [kEff]; simp [hk0_val]
            rw [hke, hmN]
            have hsin0 : Real.sin (((N : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) = 0 := by
              rw [show ((N : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) = ((j : ℤ) : ℝ) * Real.pi by
                push_cast; field_simp [hN_neR]]
              exact Real.sin_int_mul_pi j
            simp [hsin0]
          · have hk0_val : (k0 : ℕ) = 2 * N - m := by
              dsimp [k0]; exact Nat.mod_eq_of_lt (by omega)
            have hke : kEff N k0 = -(m : ℤ) := by
              rw [kEff]; simp [hk0_val]; omega
            rw [hke]; push_cast
            rw [show -((m : ℝ)) * (j : ℝ) * Real.pi / (N : ℝ) =
              -((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) by ring, Real.sin_neg]
            ring
      have hw_re : (idft (2 * N) (fun k ↦ Complex.I * (kEff N k : ℂ) *
          dft (2 * N) (fun r ↦ (evenMirror N (fun s ↦
            (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N s)) r : ℂ)) k) j2).re =
          -((m : ℝ) * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) := by
        rw [idft, show (1 / ((2 * N : ℕ) : ℂ)) = ((1 / (2 * (N : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, Complex.re_sum]
        have hcongr_re : ∀ k : Fin (2 * N),
            (Complex.I * (kEff N k : ℂ) *
              dft (2 * N) (fun r ↦ (evenMirror N (fun s ↦
                (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N s)) r : ℂ)) k *
              cexp2pi (2 * N) ((j2 : ℤ) * (k : ℤ)) 1).re =
            (if k = m2 then
              -((m : ℝ) * (N : ℝ) * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) else 0) +
            (if k = k0 then
              -((m : ℝ) * (N : ℝ) * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) else 0) := by
          intro k
          rw [dft_evenMirror_T hN m k, mul_add, add_mul, Complex.add_re]
          have hiff1 : (k : ℕ) = (m : ℕ) ↔ k = m2 := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
          simp only [hiff1, hk0_iff]
          congr 1
          · split_ifs with hkm
            · subst hkm
              have hke : kEff N m2 = (m : ℤ) := by rw [kEff]; simp [hm_le, m2]
              change (Complex.I * (kEff N m2 : ℂ) * (N : ℂ) *
                cexp2pi (2 * N) ((j : ℤ) * (m2 : ℤ)) 1).re =
                -((m : ℝ) * (N : ℝ) * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)))
              rw [re_I_mul_kEff_cexp2pi hN m2 j, hke]; rfl
            · simp
          · split_ifs with hkk0
            · subst hkk0
              have hk0_re := re_I_mul_kEff_cexp2pi hN k0 j
              rw [show (kEff N k0 : ℝ) * (N : ℝ) *
                  Real.sin ((kEff N k0 : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)) =
                  (N : ℝ) * ((kEff N k0 : ℝ) *
                    Real.sin ((kEff N k0 : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) by ring,
                hterm_k0] at hk0_re
              change (Complex.I * (kEff N k0 : ℂ) * (N : ℂ) *
                cexp2pi (2 * N) ((j : ℤ) * (k0 : ℤ)) 1).re =
                -((m : ℝ) * (N : ℝ) * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ)))
              linarith [hk0_re]
            · simp
        rw [Finset.sum_congr rfl fun k _ ↦ hcongr_re k, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        field_simp [hN_neR]; ring
      rw [hw_re]
      set φ : ℝ := (j : ℝ) * Real.pi / (N : ℝ)
      have hφ_pos : 0 < φ := by
        have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
        positivity
      have hφ_lt : φ < Real.pi := by
        dsimp [φ]; rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
        have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hj_lt
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
      have hsqrt : Real.sqrt (1 - (cglNode N j) ^ 2) = Real.sin φ := by
        rw [cglNode_def]
        change Real.sqrt (1 - Real.cos φ ^ 2) = Real.sin φ
        rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by
          linear_combination -(Real.sin_sq_add_cos_sq φ)]
        exact Real.sqrt_sq hsin_pos.le
      rw [hsqrt]
      have hderiv_T : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (m : ℕ))).eval
          (cglNode N j) = (m : ℝ) * Real.sin ((m : ℝ) * φ) / Real.sin φ := by
        have hT_cos : ∀ ψ : ℝ, (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (Real.cos ψ) =
            Real.cos ((m : ℝ) * ψ) := fun ψ ↦ by
          rw [Polynomial.Chebyshev.T_real_cos]; simp
        have hd1 := (Polynomial.hasDerivAt (Polynomial.Chebyshev.T ℝ (m : ℕ)) (Real.cos φ)).comp φ
          (Real.hasDerivAt_cos φ)
        have hd2 : HasDerivAt (fun ψ : ℝ ↦ Real.cos ((m : ℝ) * ψ))
            (-Real.sin ((m : ℝ) * φ) * (m : ℝ)) φ :=
          (Real.hasDerivAt_cos _).comp φ (by simpa using (hasDerivAt_id φ).const_mul (m : ℝ))
        have heq := (hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall
          fun ψ ↦ (hT_cos ψ).symm)).unique hd2
        have hmul : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (m : ℕ))).eval
            (Real.cos φ) * Real.sin φ = (m : ℝ) * Real.sin ((m : ℝ) * φ) := by
          linear_combination -heq
        rw [cglNode_def]
        change (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (m : ℕ))).eval (Real.cos φ) =
          (m : ℝ) * Real.sin ((m : ℝ) * φ) / Real.sin φ
        rw [eq_div_iff hsin_pos.ne']
        exact hmul
      rw [hderiv_T]; dsimp [φ]
      rw [show (m : ℝ) * ((j : ℝ) * Real.pi / (N : ℝ)) =
        (m : ℝ) * (j : ℝ) * Real.pi / (N : ℝ) by ring]
      ring

/-- Linearity of `chebFFTDerivative N` over finite linear combinations (`1 ≤ N`). -/
theorem chebFFTDerivative_sum {N : ℕ} (hN : 1 ≤ N) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    chebFFTDerivative N (fun r ↦ ∑ i ∈ s, c i * f i r) j =
      ∑ i ∈ s, c i * chebFFTDerivative N (f i) j := by
  have hN0 : N ≠ 0 := by omega
  have hmir : ∀ k : Fin (2 * N),
      (evenMirror N (fun r ↦ ∑ i ∈ s, c i * f i r) k : ℂ) =
        ∑ i ∈ s, (c i : ℂ) * (evenMirror N (f i) k : ℂ) := fun k ↦ by
    simp only [evenMirror_def]; split_ifs <;> simp
  have hdft : ∀ k : Fin (2 * N),
      dft (2 * N) (fun r ↦ (evenMirror N (fun q ↦ ∑ i ∈ s, c i * f i q) r : ℂ)) k =
        ∑ i ∈ s, (c i : ℂ) * dft (2 * N) (fun r ↦ (evenMirror N (f i) r : ℂ)) k := fun k ↦ by
    simp only [dft, hmir, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hM : ∀ (u : Fin (N + 1) → ℝ) (n : Fin (N + 1)),
      chebModeCoeff N u n =
        (dft (2 * N) (fun r ↦ (evenMirror N u r : ℂ)) ⟨n, by omega⟩).re /
          ((N : ℝ) * (1 + (if n = 0 then (1 : ℝ) else 0) +
            (if (n : ℕ) = N then 1 else 0))) := fun u n ↦ by
    rw [chebModeCoeff]; simp only [eq_false hN0, ↓reduceDIte]
  have hmode : ∀ n : Fin (N + 1),
      chebModeCoeff N (fun r ↦ ∑ i ∈ s, c i * f i r) n =
        ∑ i ∈ s, c i * chebModeCoeff N (f i) n := fun n ↦ by
    simp only [hM, hdft, Complex.re_sum, Complex.re_ofReal_mul, Finset.sum_div, mul_div_assoc]
  have hL : ∀ u : Fin (N + 1) → ℝ,
      chebFFTDerivative N u j =
        if j = 0 then ∑ n : Fin (N + 1), (n : ℝ) ^ 2 * chebModeCoeff N u n
        else if (j : ℕ) = N then
          ∑ n : Fin (N + 1), (-1 : ℝ) ^ ((n : ℕ) + 1) * (n : ℝ) ^ 2 * chebModeCoeff N u n
        else
          -(idft (2 * N) (fun k ↦ Complex.I * (kEff N k : ℂ) *
            dft (2 * N) (fun r ↦ (evenMirror N u r : ℂ)) k) ⟨j, by omega⟩).re /
            Real.sqrt (1 - (cglNode N j) ^ 2) := fun u ↦ by
    rw [chebFFTDerivative]; simp only [eq_false hN0, ↓reduceDIte]
  simp_rw [hL]
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte, hmode, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  · by_cases hjN : (j : ℕ) = N
    · simp only [hj0, hjN, ↓reduceIte, hmode, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    · have hidft : (idft (2 * N) (fun k ↦ Complex.I * (kEff N k : ℂ) *
          dft (2 * N) (fun r ↦ (evenMirror N (fun q ↦ ∑ i ∈ s, c i * f i q) r : ℂ)) k)
          ⟨j, by omega⟩).re =
          ∑ i ∈ s, c i * (idft (2 * N) (fun k ↦ Complex.I * (kEff N k : ℂ) *
            dft (2 * N) (fun r ↦ (evenMirror N (f i) r : ℂ)) k) ⟨j, by omega⟩).re := by
        simp only [idft, hdft, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Complex.re_ofReal_mul]
        congr 1; ring
      simp only [hj0, hjN, ↓reduceIte]
      rw [hidft, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact spectral differentiation theorem for `chebFFTDerivative`: for `1 ≤ N` and any
polynomial `p : ℝ[X]` with `p.natDegree ≤ N`, `chebFFTDerivative N` applied to the nodal values
`j ↦ p.eval (cglNode N j)` equals `(Polynomial.derivative p).eval (cglNode N j)` at all
`j : Fin (N + 1)` (interior and endpoints). -/
theorem chebFFTDerivative_eq_deriv_poly {N : ℕ} (hN : 1 ≤ N) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (j : Fin (N + 1)) :
    chebFFTDerivative N (fun r ↦ p.eval (cglNode N r)) j =
      (Polynomial.derivative p).eval (cglNode N j) := by
  have hp_mem : p ∈ Polynomial.degreeLE ℝ N :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hp)
  have hp_sum : p = ∑ m : Fin (N + 1),
      Polynomial.C (Polynomial.Chebyshev.chebyshevReprCoeff N p hp_mem m) *
        Polynomial.Chebyshev.T ℝ (m : ℕ) := by
    simpa using Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hp_mem
  have hu_sum : (fun r ↦ p.eval (cglNode N r)) =
      fun r ↦ ∑ m : Fin (N + 1), Polynomial.Chebyshev.chebyshevReprCoeff N p hp_mem m *
        (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r) := by
    ext r; conv_lhs => rw [hp_sum]
    simp [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hu_sum, chebFFTDerivative_sum hN]
  have hterm : ∀ m : Fin (N + 1),
      Polynomial.Chebyshev.chebyshevReprCoeff N p hp_mem m *
        chebFFTDerivative N (fun r ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval (cglNode N r)) j =
      Polynomial.Chebyshev.chebyshevReprCoeff N p hp_mem m *
        (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (m : ℕ))).eval (cglNode N j) := fun m ↦ by
    rw [chebFFTDerivative_T hN m j]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  conv_rhs => rw [hp_sum]
  simp only [map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]

/-- Exact spectral differentiation theorem for `chebFFTDerivative` for all `N : ℕ`. -/
theorem chebFFTDerivative_eq_deriv_poly_all (N : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (j : Fin (N + 1)) :
    chebFFTDerivative N (fun r ↦ p.eval (cglNode N r)) j =
      (Polynomial.derivative p).eval (cglNode N j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hp)
    simp [chebFFTDerivative]
  · exact chebFFTDerivative_eq_deriv_poly hN hp j

end ChebyshevFFT

end Papers.arxiv_2506_23024
