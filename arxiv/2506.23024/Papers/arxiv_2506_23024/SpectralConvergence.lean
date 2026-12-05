module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré,
"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs",
arXiv:2506.23024 (v1), https://arxiv.org/abs/2506.23024v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import PaperLib.Optimization.FirstOrder.DescentRecurrence
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.MetricSpace.EBall

/-!
# Chebyshev Spectral Convergence and Quadratic Least-Squares Gradient Descent

Analytical foundations for BWLer (`arXiv:2506.23024v1`, Section 2.2, Theorem 2.2):
1. Chebyshev polynomial and iterated derivative bounds on `[-1, 1]` and Bernstein ellipses;
2. CGL interpolation (`chebyshevCGLInterpolant`) and aliasing (`chebyshevCGLAliasDeg`);
3. Bernstein-ellipse spectral convergence for values (`k = 0`) and derivatives (`k ≥ 1`,
   Theorem 2.2, Note 4), including necessity counterexamples;
4. Quadratic least-squares gradient descent (`leastSquaresObj`, `leastSquaresGrad`,
   `leastSquaresGD`) and contraction rates `(1 - 2 * η * lamMin / m) ^ t` and
   `exp (-t / κ^2)`.
-/

namespace Papers.arxiv_2506_23024

@[expose] public section

open Filter MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial Topology

/-! ### Section 1: Chebyshev Polynomial and Iterated Derivative Bounds -/

section ChebyshevBounds

private lemma iterate_derivative_T_eval_one_le (m k : ℕ) (hkm : k ≤ m) :
    (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ m)).eval 1 ≤ (m : ℝ) ^ (2 * k) := by
  have hval_nn : 0 ≤ (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ m)).eval 1 := by
    rw [Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div]
    have hnumZ : (0 : ℤ) ≤ ∏ l ∈ Finset.range k, ((m : ℤ) ^ 2 - (l : ℤ) ^ 2) :=
      Finset.prod_nonneg fun l hl ↦ by
        have hlm : (l : ℤ) ≤ m := Int.ofNat_le.mpr ((Finset.mem_range.mp hl).le.trans hkm)
        nlinarith [Int.natCast_nonneg l]
    exact div_nonneg (by exact_mod_cast hnumZ) (by positivity)
  have hD_ge : (1 : ℝ) ≤ ((∏ l ∈ Finset.range k, (2 * l + 1) : ℕ) : ℝ) := by
    exact_mod_cast (Finset.prod_pos fun l _ ↦ by omega : 0 < ∏ l ∈ Finset.range k, (2 * l + 1))
  have hprod : ((∏ l ∈ Finset.range k, (2 * l + 1) : ℕ) : ℝ) *
      (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ m)).eval 1 =
      ∏ l ∈ Finset.range k, ((m : ℝ) ^ 2 - (l : ℝ) ^ 2) := by
    simpa using Polynomial.Chebyshev.iterate_derivative_T_eval_one (R := ℝ) (m : ℤ) k
  calc (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ m)).eval 1
      ≤ ((∏ l ∈ Finset.range k, (2 * l + 1) : ℕ) : ℝ) *
          (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ m)).eval 1 :=
          le_mul_of_one_le_left hval_nn hD_ge
    _ = ∏ l ∈ Finset.range k, ((m : ℝ) ^ 2 - (l : ℝ) ^ 2) := hprod
    _ ≤ ∏ _l ∈ Finset.range k, (m : ℝ) ^ 2 := Finset.prod_le_prod₀
          (fun l hl ↦ by
            have hlm : (l : ℝ) ≤ m := Nat.cast_le.mpr ((Finset.mem_range.mp hl).le.trans hkm)
            nlinarith [Nat.cast_nonneg (α := ℝ) l])
          (fun l _ ↦ by linarith [sq_nonneg (l : ℝ)])
    _ = (m : ℝ) ^ (2 * k) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]

/-- Markov-type derivative bound
`|iteratedDeriv k (fun y : ℝ ↦ (T ℝ m).eval y) x| ≤ (m : ℝ) ^ (2 * k)` on `[-1, 1]`. -/
theorem abs_iteratedDeriv_chebyshevT_le (m k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |iteratedDeriv k (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval y) x| ≤ (m : ℝ) ^ (2 * k) := by
  rw [Polynomial.iteratedDeriv_eval]
  by_cases hk : m < k
  · have hdeg : (Polynomial.Chebyshev.T ℝ (m : ℤ)).degree < k := by
      rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]; exact Nat.cast_lt.mpr hk
    rw [Polynomial.iterate_derivative_eq_zero_of_degree_lt hdeg, Polynomial.eval_zero, abs_zero]
    positivity
  · exact (Polynomial.Chebyshev.abs_iterate_derivative_T_real_le (m : ℤ) k (abs_le.mpr hx)).trans
      (iterate_derivative_T_eval_one_le m k (not_lt.mp hk))

/-- On `Complex.bernsteinEllipse ρ` (`1 < ρ`),
`‖(T ℂ m).eval z‖ ≤ (ρ ^ m + ρ ^ (-(m : ℤ))) / 2`. -/
theorem norm_chebyshevT_bernsteinEllipse_le {ρ : ℝ} (hρ : 1 < ρ) (m : ℕ) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse ρ) :
    ‖(Polynomial.Chebyshev.T ℂ m).eval z‖ ≤ (ρ ^ m + ρ ^ (-(m : ℤ))) / 2 := by
  rw [Complex.bernsteinEllipse_def] at hz; rcases hz with ⟨w, ⟨hw1, hw2⟩, rfl⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hρ0).trans hw1).ne'
  rw [Complex.eval_chebyshevT_joukowsky hw0 (m : ℤ), norm_div, Complex.norm_ofNat]
  have htri : ‖w ^ (m : ℤ) + w ^ (-(m : ℤ))‖ ≤ ‖w‖ ^ m + (‖w‖ ^ m)⁻¹ :=
    (norm_add_le _ _).trans_eq (by rw [norm_zpow, norm_zpow, zpow_natCast, zpow_neg, zpow_natCast])
  refine div_le_div_of_nonneg_right (htri.trans ?_) (by norm_num)
  rw [zpow_neg, zpow_natCast]; rcases eq_or_ne m 0 with rfl | _
  · simp
  · have hR0 : 0 < ρ ^ m := pow_pos hρ0 m
    have hr0 : 0 < ‖w‖ ^ m := pow_pos (norm_pos_iff.mpr hw0) m
    have h1 : (ρ ^ m)⁻¹ ≤ ‖w‖ ^ m := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hρ0.le) hw1.le m
    have hmul : 1 ≤ ‖w‖ ^ m * ρ ^ m := (inv_le_iff_one_le_mul₀ hR0).mp h1
    have hdiff : (ρ ^ m + (ρ ^ m)⁻¹) - (‖w‖ ^ m + (‖w‖ ^ m)⁻¹) =
        (ρ ^ m - ‖w‖ ^ m) * (‖w‖ ^ m * ρ ^ m - 1) / (‖w‖ ^ m * ρ ^ m) := by field_simp; ring
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg w) hw2.le m))
      (sub_nonneg.mpr hmul)) (mul_pos hr0 hR0).le]

/-- On `Complex.bernsteinEllipse ρ` (`1 < ρ`), `‖(T ℂ m).eval z‖ ≤ ρ ^ m`. -/
theorem norm_chebyshevT_bernsteinEllipse_le_pow {ρ : ℝ} (hρ : 1 < ρ) (m : ℕ) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse ρ) : ‖(Polynomial.Chebyshev.T ℂ m).eval z‖ ≤ ρ ^ m := by
  have h1 : (1 : ℝ) ≤ ρ ^ m := one_le_pow₀ hρ.le
  have hinv : ρ ^ (-(m : ℤ)) ≤ ρ ^ m := by
    rw [zpow_neg, zpow_natCast]; exact (inv_le_one_of_one_le₀ h1).trans h1
  linarith [norm_chebyshevT_bernsteinEllipse_le hρ m hz]

end ChebyshevBounds

/-! ### Section 2: Chebyshev--Gauss--Lobatto Interpolation and Aliasing -/

section CGLInterpolation

/-- Degree-`≤ n` polynomial interpolant of `f : ℝ → ℝ` at the `(n + 1)` CGL nodes. -/
noncomputable def chebyshevCGLInterpolant (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n)
    (fun j ↦ f (Polynomial.Chebyshev.clenshawCurtisNode n j))

/-- Definitional formula for `chebyshevCGLInterpolant`. -/
theorem chebyshevCGLInterpolant_def (n : ℕ) (f : ℝ → ℝ) :
    chebyshevCGLInterpolant n f = Lagrange.interpolate Finset.univ
      (Polynomial.Chebyshev.clenshawCurtisNode n)
      (fun j ↦ f (Polynomial.Chebyshev.clenshawCurtisNode n j)) := rfl

/-- The CGL interpolant `chebyshevCGLInterpolant n f` has degree at most `n`. -/
theorem degree_chebyshevCGLInterpolant_le (n : ℕ) (f : ℝ → ℝ) :
    (chebyshevCGLInterpolant n f).degree ≤ n :=
  (Lagrange.degree_interpolate_le (fun j ↦ f (Polynomial.Chebyshev.clenshawCurtisNode n j))
    (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn).trans (by simp)

/-- The CGL interpolant `chebyshevCGLInterpolant n f` belongs to `Polynomial.degreeLE ℝ n`. -/
theorem chebyshevCGLInterpolant_mem_degreeLE (n : ℕ) (f : ℝ → ℝ) :
    chebyshevCGLInterpolant n f ∈ Polynomial.degreeLE ℝ n :=
  Polynomial.mem_degreeLE.mpr (degree_chebyshevCGLInterpolant_le n f)

/-- At each CGL node `clenshawCurtisNode n j`, `chebyshevCGLInterpolant n f` equals
`f (clenshawCurtisNode n j)`. -/
@[simp, grind =]
theorem eval_chebyshevCGLInterpolant_node (n : ℕ) (f : ℝ → ℝ) (j : Fin (n + 1)) :
    (chebyshevCGLInterpolant n f).eval (Polynomial.Chebyshev.clenshawCurtisNode n j) =
      f (Polynomial.Chebyshev.clenshawCurtisNode n j) :=
  Lagrange.eval_interpolate_at_node _
    (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn (Finset.mem_univ j)

/-- Congruence for `chebyshevCGLInterpolant` when two functions agree on all CGL nodes. -/
theorem chebyshevCGLInterpolant_eq_of_eq_on_nodes (n : ℕ) {f g : ℝ → ℝ}
    (h : ∀ j : Fin (n + 1), f (Polynomial.Chebyshev.clenshawCurtisNode n j) =
      g (Polynomial.Chebyshev.clenshawCurtisNode n j)) :
    chebyshevCGLInterpolant n f = chebyshevCGLInterpolant n g :=
  Lagrange.interpolate_eq_of_values_eq_on _ _ fun j _ ↦ h j

/-- Exact polynomial reproduction: if `p.degree ≤ n`, `chebyshevCGLInterpolant n` recovers `p`. -/
theorem chebyshevCGLInterpolant_poly (n : ℕ) {p : ℝ[X]} (hp : p.degree ≤ n) :
    chebyshevCGLInterpolant n (fun x ↦ p.eval x) = p := by
  let s : Finset ℝ := Finset.univ.image (Polynomial.Chebyshev.clenshawCurtisNode n)
  have hcard : s.card = n + 1 := by
    rw [Finset.card_image_of_injOn (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn,
      Finset.card_univ, Fintype.card_fin]
  refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq s
    (hcard ▸ lt_of_le_of_lt (degree_chebyshevCGLInterpolant_le n _)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
    (hcard ▸ lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))) ?_
  intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  exact eval_chebyshevCGLInterpolant_node n (fun y ↦ p.eval y) j

/-- Bridge between `chebyshevCGLInterpolant n f` and
`Polynomial.Chebyshev.clenshawCurtisProjector n` on `Set.Icc (-1 : ℝ) 1`. -/
theorem toContinuousMapOn_chebyshevCGLInterpolant (n : ℕ) (f : ℝ → ℝ)
    (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hfg : ∀ x : Set.Icc (-1 : ℝ) 1, f x.1 = g x) :
    (chebyshevCGLInterpolant n f).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      Polynomial.Chebyshev.clenshawCurtisProjector n g := by
  rw [Polynomial.Chebyshev.clenshawCurtisProjector_def, Lagrange.nodalProjector_def,
    chebyshevCGLInterpolant_def]
  congr 1; exact Lagrange.interpolate_eq_of_values_eq_on _ _ fun j _ ↦ hfg ⟨_,
    Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n j⟩

/-- Chebyshev aliasing at CGL nodes: `T_{n + m}(x_j) = T_{|n - m|}(x_j)` for `1 ≤ n`. -/
theorem eval_chebyshevT_add_eq_eval_chebyshevT_natAbs_sub_clenshawCurtisNode
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (j : Fin (n + 1)) :
    (Polynomial.Chebyshev.T ℝ (n + m : ℕ)).eval (Polynomial.Chebyshev.clenshawCurtisNode n j) =
      (Polynomial.Chebyshev.T ℝ ((n : ℤ) - m).natAbs).eval
        (Polynomial.Chebyshev.clenshawCurtisNode n j) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, Polynomial.Chebyshev.T_real_cos,
    Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, Int.cast_natCast]
  have h1 : (((n + m : ℕ) : ℝ) * ((j : ℝ) * Real.pi / n)) =
      (j : ℝ) * Real.pi + (m : ℝ) * ((j : ℝ) * Real.pi / n) := by push_cast; field_simp
  have h2 : ((n : ℝ) - m) * ((j : ℝ) * Real.pi / n) =
      (j : ℝ) * Real.pi - (m : ℝ) * ((j : ℝ) * Real.pi / n) := by field_simp
  rw [show ((((n : ℤ) - m).natAbs : ℕ) : ℝ) = |(n : ℝ) - m| by simp]
  conv_rhs => rw [← abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * Real.pi / (n : ℝ)),
    ← abs_mul, Real.cos_abs]
  rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi, zero_mul, sub_zero, add_zero]

/-- Aliased degree in `{0, ..., n}` of `T_k` on the `(n + 1)`-point CGL grid (`n ≥ 1`). -/
def chebyshevCGLAliasDeg (n k : ℕ) : ℕ :=
  if n = 0 then 0 else Int.natAbs ((((k + (n - 1)) % (2 * n) : ℕ) : ℤ) - ((n : ℤ) - 1))

/-- Definitional formula for `chebyshevCGLAliasDeg`. -/
theorem chebyshevCGLAliasDeg_def (n k : ℕ) : chebyshevCGLAliasDeg n k =
    if n = 0 then 0 else Int.natAbs ((((k + (n - 1)) % (2 * n) : ℕ) : ℤ) - ((n : ℤ) - 1)) := rfl

/-- The aliased degree `chebyshevCGLAliasDeg n k` is always at most `n`. -/
theorem chebyshevCGLAliasDeg_le (n k : ℕ) : chebyshevCGLAliasDeg n k ≤ n := by
  by_cases hn : n = 0
  · simp [chebyshevCGLAliasDeg_def, hn]
  · have hr' : (k + (n - 1)) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
    rw [chebyshevCGLAliasDeg_def, ite_eq_right (fun h ↦ absurd h hn)]; omega

/-- For `1 ≤ n` and `k ≤ n`, `chebyshevCGLAliasDeg n k = k`. -/
theorem chebyshevCGLAliasDeg_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    chebyshevCGLAliasDeg n k = k := by
  have hn0 : n ≠ 0 := by omega
  have hr' : (k + (n - 1)) % (2 * n) = k + (n - 1) := Nat.mod_eq_of_lt (by omega)
  rw [chebyshevCGLAliasDeg_def, ite_eq_right (fun h ↦ absurd h hn0), hr']; omega

/-- For `1 ≤ n` and `m ≤ n`, `chebyshevCGLAliasDeg n (n + m) = n - m`. -/
theorem chebyshevCGLAliasDeg_add {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    chebyshevCGLAliasDeg n (n + m) = n - m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using chebyshevCGLAliasDeg_of_le hn le_rfl
  · have hn0 : n ≠ 0 := by omega
    have hr' : (n + m + (n - 1)) % (2 * n) = m - 1 := by
      rw [show n + m + (n - 1) = (m - 1) + 2 * n * 1 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [chebyshevCGLAliasDeg_def, ite_eq_right (fun h ↦ absurd h hn0), hr']; omega

/-- Pointwise aliasing identity `(T ℝ k).eval (x_j) = (T ℝ (chebyshevCGLAliasDeg n k)).eval (x_j)`
at every CGL node `x_j` for `1 ≤ n`. -/
theorem eval_chebyshevT_eq_eval_chebyshevT_chebyshevCGLAliasDeg
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (j : Fin (n + 1)) :
    (Polynomial.Chebyshev.T ℝ k).eval (Polynomial.Chebyshev.clenshawCurtisNode n j) =
      (Polynomial.Chebyshev.T ℝ (chebyshevCGLAliasDeg n k)).eval
        (Polynomial.Chebyshev.clenshawCurtisNode n j) := by
  have hn0 : n ≠ 0 := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let q : ℕ := (k + (n - 1)) / (2 * n); let r' : ℕ := (k + (n - 1)) % (2 * n)
  let r : ℤ := (r' : ℤ) - ((n : ℤ) - 1)
  have hkr : (k : ℤ) = 2 * (q : ℤ) * (n : ℤ) + r := by
    have h1 : ((2 * n * q + r' : ℕ) : ℤ) = ((k + (n - 1) : ℕ) : ℤ) :=
      congr_arg Nat.cast (Nat.div_add_mod (k + (n - 1)) (2 * n))
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn
    push_cast at h1; rw [hsub] at h1; dsimp [r]; linarith
  have hm_eq : chebyshevCGLAliasDeg n k = r.natAbs := by
    rw [chebyshevCGLAliasDeg_def, ite_eq_right (fun h ↦ absurd h hn0)]
  rw [hm_eq, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, Polynomial.Chebyshev.T_real_cos,
    Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, Int.cast_natCast]
  have hang : (k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) =
      (r : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) +
        ((2 * (q : ℤ) * (j : ℤ) : ℤ) : ℝ) * Real.pi := by
    have hkR : (k : ℝ) = 2 * (q : ℝ) * (n : ℝ) + (r : ℝ) := by exact_mod_cast hkr
    rw [hkR]; push_cast; field_simp; ring
  have heven : (-1 : ℝ) ^ (2 * (q : ℤ) * (j : ℤ)) = 1 := by
    rw [mul_assoc, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
  rw [hang, Real.cos_add_int_mul_pi, heven, one_mul, show (r.natAbs : ℝ) = |(r : ℝ)| by simp]
  conv_rhs => rw [← abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * Real.pi / (n : ℝ)),
    ← abs_mul, Real.cos_abs]

/-- The degree-`≤ n` CGL interpolant of `T_k` equals `T_{chebyshevCGLAliasDeg n k}` for `1 ≤ n`. -/
theorem chebyshevCGLInterpolant_chebyshevT {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    chebyshevCGLInterpolant n (fun x ↦ (Polynomial.Chebyshev.T ℝ k).eval x) =
      Polynomial.Chebyshev.T ℝ (chebyshevCGLAliasDeg n k) := by
  rw [chebyshevCGLInterpolant_eq_of_eq_on_nodes n
    (g := fun x ↦ (Polynomial.Chebyshev.T ℝ (chebyshevCGLAliasDeg n k)).eval x)
    (eval_chebyshevT_eq_eval_chebyshevT_chebyshevCGLAliasDeg hn k)]
  refine chebyshevCGLInterpolant_poly n ?_
  rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr (chebyshevCGLAliasDeg_le n k)

/-- For `1 ≤ n` and `m ≤ n`, the degree-`≤ n` CGL interpolant of `T_{n + m}` equals `T_{n - m}`. -/
theorem chebyshevCGLInterpolant_chebyshevT_add {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    chebyshevCGLInterpolant n (fun x ↦ (Polynomial.Chebyshev.T ℝ (n + m : ℕ)).eval x) =
      Polynomial.Chebyshev.T ℝ (n - m) := by
  rw [chebyshevCGLInterpolant_chebyshevT hn (n + m), chebyshevCGLAliasDeg_add hn hm,
    Nat.cast_sub hm]

end CGLInterpolation

/-! ### Section 3: Bernstein-Ellipse Spectral Convergence for Values and Iterated Derivatives -/

section SpectralConvergence

private lemma continuousOn_re_comp_ofReal {ρ : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ)) :
    ContinuousOn (fun y : ℝ ↦ (F (y : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
  Complex.reCLM.continuous.comp_continuousOn
    (hF_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun y hy ↦ Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨y, hy, rfl⟩))

private lemma bernsteinChebyshevCoeff_abs_le {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M) (m : ℕ) :
    |Polynomial.Chebyshev.bernsteinChebyshevCoeff F m| ≤ 2 * M * ρ ^ (-(m : ℤ)) := by
  have hco := continuousOn_re_comp_ofReal hρ hF_diff
  rw [continuousOn_iff_continuous_domRestrict] at hco
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun y ↦ (F (y.1 : ℂ)).re, hco⟩
  have hF_ext : ∀ y : Set.Icc (-1 : ℝ) 1, F (y.1 : ℂ) = (g y : ℂ) :=
    fun y ↦ Complex.ext rfl (hF_real y.1 y.2)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  rcases eq_or_ne m 0 with rfl | hm0
  · have h0 := Polynomial.Chebyshev.abs_bernsteinChebyshevCoeff_zero_le
      hρ g hF_diff hF_ext hF_bound
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]; linarith
  · exact Polynomial.Chebyshev.abs_bernsteinChebyshevCoeff_le
      hρ g hF_diff hF_ext hF_bound (Nat.one_le_iff_ne_zero.mpr hm0)

/-- **Uniform spectral convergence (`k = 0`)**: on `Set.Icc (-1 : ℝ) 1`,
`|f x - (chebyshevCGLInterpolant n f).eval x| ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)`. -/
theorem chebyshevCGLInterpolant_sub_norm_le {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = (F (x : ℂ)).re)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |f x - (chebyshevCGLInterpolant n f).eval x| ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  have hco := continuousOn_re_comp_ofReal hρ hF_diff
  rw [continuousOn_iff_continuous_domRestrict] at hco
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun y ↦ f y.1, hco.congr fun y ↦ (hf y.1 y.2).symm⟩
  have hF_ext : ∀ y : Set.Icc (-1 : ℝ) 1, F (y.1 : ℂ) = (g y : ℂ) :=
    fun y ↦ Complex.ext (hf y.1 y.2).symm (hF_real y.1 y.2)
  have hval : (chebyshevCGLInterpolant n f).eval x =
      Polynomial.Chebyshev.clenshawCurtisProjector n g ⟨x, hx⟩ := by
    simpa [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply] using
      ContinuousMap.congr_fun (toContinuousMapOn_chebyshevCGLInterpolant n f g fun _ ↦ rfl) ⟨x, hx⟩
  rw [hval, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm (g - Polynomial.Chebyshev.clenshawCurtisProjector n g)
    ⟨x, hx⟩).trans
    (Polynomial.Chebyshev.norm_sub_clenshawCurtisProjector_le hρ g hF_diff hF_ext hF_bound hn)

private lemma hasSum_bernsteinChebyshevCoeff_of_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    {y : ℝ} (hy : (y : ℂ) ∈ Complex.bernsteinEllipse ρ) :
    HasSum (fun m : ℕ ↦
      Polynomial.Chebyshev.bernsteinChebyshevCoeff F m * (Polynomial.Chebyshev.T ℝ m).eval y)
      (F (y : ℂ)).re := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hone_lt : ENNReal.ofReal 1 < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ
  let A : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹
  have hA_sub : ∀ z ∈ A, ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := fun z hz ↦
    ⟨lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2),
      ENNReal.coe_lt_ofReal.mp
        (by simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hz.1)⟩
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have := (hA_sub 0 h0).1; simp only [norm_zero] at this; linarith [inv_pos.mpr hρ0]
  have hser := (hF_diff.comp (Complex.differentiableOn_joukowsky h0_notMem) fun z hz ↦
    Complex.joukowsky_mem_bernsteinEllipse (hA_sub z hz).1
      (hA_sub z hz).2).hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρ0.le) hinv_lt hone_lt
  set c := TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
  have hser_neg : TauCeti.HasLaurentSeriesOnAnnulus (F ∘ Complex.joukowsky) (fun n ↦ c (-n)) 0 ρ⁻¹
      (ENNReal.ofReal ρ) := by
    rw [TauCeti.hasLaurentSeriesOnAnnulus_iff]
    refine ⟨inv_nonneg.mpr hρ0.le, hser.r_lt, fun w hw ↦ ?_⟩; have hw_b := hA_sub w hw
    have hwinv_mem : w⁻¹ ∈ A := ⟨by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact ENNReal.coe_lt_ofReal.mpr (by
        change ‖w⁻¹‖ < ρ; rw [norm_inv]
        exact (inv_lt_comm₀ hρ0 ((inv_pos.mpr hρ0).trans hw_b.1)).mp hw_b.1),
      by rw [Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
         exact inv_strictAnti₀ ((inv_pos.mpr hρ0).trans hw_b.1) hw_b.2⟩
    rw [← (by simp [Complex.joukowsky_inv] :
      (F ∘ Complex.joukowsky) w⁻¹ = (F ∘ Complex.joukowsky) w), ← (Equiv.neg ℤ).hasSum_iff]
    exact (hser.hasSum hwinv_mem).congr_fun fun n ↦ by simp
  have hc_even : ∀ n : ℤ, c (-n) = c n := fun n ↦ congr_fun (hser_neg.coeff_unique hser) n
  have hG_real : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ((F ∘ Complex.joukowsky) z).im = 0 := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
    have hjz : Complex.joukowsky z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [Complex.joukowsky_def, Complex.inv_re, Complex.inv_im, hnsq]
    simp only [Function.comp_apply, hjz, hF_real z.re (abs_le.mp (hz1 ▸ Complex.abs_re_le_norm z))]
  have hc_im : ∀ n : ℤ, (c n).im = 0 := fun n ↦ by
    refine Complex.conj_eq_iff_im.mp ((TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere
      (a := fun k ↦ starRingEnd ℂ (c k)) zero_lt_one (fun z hz ↦ ?_)
      ((hser.summable_norm_mul_zpow hinv_lt hone_lt).congr fun k ↦ by simp) n).symm.trans
      (hser.circleLaurentCoeff_eq hinv_lt hone_lt n))
    have hz_ann := TauCeti.sphere_subset_eball_sdiff_closedBall hinv_lt hone_lt hz
    have hsum_z := (hser.hasSum hz_ann).map Complex.conjCLE.toContinuousLinearMap
      Complex.conjCLE.continuous
    have hGz : Complex.conjCLE ((F ∘ Complex.joukowsky) z) = (F ∘ Complex.joukowsky) z :=
      Complex.conj_eq_iff_im.mpr (hG_real z hz)
    have hzinveq : starRingEnd ℂ z = z⁻¹ := by
      rw [mem_sphere_zero_iff_norm] at hz
      have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      rw [Complex.inv_def, hnsq, inv_one, Complex.ofReal_one, mul_one]
    have hsum_conj : HasSum (fun k : ℤ ↦ (z - 0) ^ (-k) • starRingEnd ℂ (c k))
        ((F ∘ Complex.joukowsky) z) := (hGz ▸ hsum_z).congr_fun fun k ↦ by simp [hzinveq]
    rw [← (Equiv.neg ℤ).hasSum_iff] at hsum_conj
    exact hsum_conj.congr_fun fun k ↦ by simp [hc_even k]
  rw [Complex.bernsteinEllipse_def] at hy; rcases hy with ⟨z, ⟨hz1, hz2⟩, hzy⟩
  have hzA : z ∈ A := ⟨by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]; exact ENNReal.coe_lt_ofReal.mpr hz2,
    by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hz1⟩
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hρ0).trans hz1).ne'
  have hneg' : HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℂ) else z ^ (-(m : ℤ)) * c m)
      (TauCeti.laurentNegPart c 0 z) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, ↓reduceIte, sub_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact (hser.hasSum_laurentNegPart hzA.2).congr_fun fun m ↦ by
      rw [sub_zero, smul_eq_mul, Nat.cast_succ, hc_even ((m : ℤ) + 1)]
  have hcomb := (hser.hasSum_laurentPosPart hzA.1).add hneg'
  rw [← hser.eq_laurentPosPart_add_laurentNegPart hzA,
    (by simp [hzy] : (F ∘ Complex.joukowsky) z = F (y : ℂ))] at hcomb
  refine (hcomb.map Complex.reCLM Complex.reCLM.continuous).congr_fun fun m ↦ ?_
  simp only [Function.comp_def, Complex.reCLM_apply, sub_zero, smul_eq_mul]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Polynomial.Chebyshev.bernsteinChebyshevCoeff_zero, c]
  · simp only [Polynomial.Chebyshev.bernsteinChebyshevCoeff_def, hm0, ↓reduceIte, c]
    have hTm : (((Polynomial.Chebyshev.T ℝ m).eval y : ℝ) : ℂ) =
        (z ^ (m : ℤ) + z ^ (-(m : ℤ))) / 2 := by
      rw [(by simp : (((Polynomial.Chebyshev.T ℝ m).eval y : ℝ) : ℂ) =
        (Polynomial.Chebyshev.T ℂ m).eval (y : ℂ)), ← hzy, Complex.eval_chebyshevT_joukowsky hz0]
    have hcm : c m = ((c m).re : ℂ) := Complex.ext rfl ((hc_im m).trans (Complex.ofReal_im _).symm)
    have hterm : z ^ m * c m + z ^ (-(m : ℤ)) * c m =
        ((2 * (c m).re * (Polynomial.Chebyshev.T ℝ m).eval y : ℝ) : ℂ) := by
      conv_lhs => rw [hcm, ← zpow_natCast z m]
      rw [← add_mul, show z ^ (m : ℤ) + z ^ (-(m : ℤ)) =
        2 * (((Polynomial.Chebyshev.T ℝ m).eval y : ℝ) : ℂ) by rw [hTm]; ring]; push_cast; ring
    rw [hterm, Complex.ofReal_re]

private lemma bernsteinSemiMajor_strictMono {ρ₀ ρ₁ : ℝ} (hρ₀ : 1 < ρ₀) (hρ₁ : ρ₀ < ρ₁) :
    Complex.bernsteinSemiMajor ρ₀ < Complex.bernsteinSemiMajor ρ₁ := by
  have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans hρ₀
  have hρ₁_pos : 0 < ρ₁ := zero_lt_one.trans (hρ₀.trans hρ₁)
  have hdiff : Complex.bernsteinSemiMajor ρ₁ - Complex.bernsteinSemiMajor ρ₀ =
      (ρ₁ - ρ₀) * (ρ₀ * ρ₁ - 1) / (2 * ρ₀ * ρ₁) := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]; field_simp; ring
  have hmul : 1 < ρ₀ * ρ₁ := by nlinarith
  linarith [div_pos (mul_pos (sub_pos.mpr hρ₁) (sub_pos.mpr hmul))
    (mul_pos (mul_pos two_pos hρ₀_pos) hρ₁_pos)]

private lemma ofReal_mem_bernsteinEllipse_of_abs_lt {ρ : ℝ} (hρ : 1 < ρ) {y : ℝ}
    (hy : |y| < Complex.bernsteinSemiMajor ρ) : (y : ℂ) ∈ Complex.bernsteinEllipse ρ := by
  have ha_pos : 0 < Complex.bernsteinSemiMajor ρ :=
    Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  rw [Complex.mem_bernsteinEllipse_iff hρ]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [div_pow, ← sq_abs]
  exact (div_lt_one (sq_pos_of_pos ha_pos)).mpr (sq_lt_sq' (by linarith [abs_nonneg y]) hy)

private lemma abs_iteratedDeriv_chebyshevT_le_on_Icc {ρ₀ ρ₁ : ℝ} (hρ₀ : 1 < ρ₀) (hρ₁ : ρ₀ < ρ₁)
    (m k : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (-Complex.bernsteinSemiMajor ρ₀) (Complex.bernsteinSemiMajor ρ₀)) :
    |iteratedDeriv k (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval t) y| ≤
      (m : ℝ) ^ (2 * k) * ρ₁ ^ m := by
  have h1ρ₁ : 1 < ρ₁ := hρ₀.trans hρ₁; have hρ₁_pos : 0 < ρ₁ := zero_lt_one.trans h1ρ₁
  have hy_ell : (y : ℂ) ∈ Complex.bernsteinEllipse ρ₁ :=
    ofReal_mem_bernsteinEllipse_of_abs_lt h1ρ₁
      ((abs_le.mpr hy).trans_lt (bernsteinSemiMajor_strictMono hρ₀ hρ₁))
  rw [Polynomial.iteratedDeriv_eval]
  by_cases hk : m < k
  · have hdeg : (Polynomial.Chebyshev.T ℝ (m : ℤ)).degree < k := by
      rw [Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]; exact Nat.cast_lt.mpr hk
    rw [Polynomial.iterate_derivative_eq_zero_of_degree_lt hdeg, Polynomial.eval_zero, abs_zero]
    positivity
  · have hspan := Submodule.span_mono (Set.image_mono (Set.Icc_subset_Icc_right (Nat.sub_le m k)))
      (Polynomial.Chebyshev.T_iterate_derivative_mem_span_T (R := ℝ) m k)
    have hind : ∀ q ∈ Submodule.span ℕ ((fun j : ℕ ↦ Polynomial.Chebyshev.T ℝ j) '' Set.Icc 0 m),
        |q.eval y| ≤ q.eval 1 * ρ₁ ^ m := fun q hq ↦ by
      induction hq using Submodule.span_induction with
      | mem _ hmem => rcases hmem with ⟨j, hj, rfl⟩
                      have hreal : (((Polynomial.Chebyshev.T ℝ j).eval y : ℝ) : ℂ) =
                          (Polynomial.Chebyshev.T ℂ j).eval (y : ℂ) := by simp
                      rw [Polynomial.Chebyshev.T_eval_one, one_mul, ← Real.norm_eq_abs,
                        ← Complex.norm_real, hreal]
                      exact (norm_chebyshevT_bernsteinEllipse_le_pow h1ρ₁ j hy_ell).trans
                        (pow_le_pow_right₀ h1ρ₁.le hj.2)
      | zero => simp
      | add p r _ _ hp hr => rw [Polynomial.eval_add, Polynomial.eval_add, add_mul]
                             exact (abs_add_le _ _).trans (add_le_add hp hr)
      | smul c p _ hp =>
          rw [Polynomial.eval_smul, Polynomial.eval_smul, nsmul_eq_mul, nsmul_eq_mul,
            abs_mul, Nat.abs_cast, mul_assoc]
          exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg c)
    exact (hind _ hspan).trans (mul_le_mul_of_nonneg_right
      (iterate_derivative_T_eval_one_le m k (not_lt.mp hk)) (pow_nonneg hρ₁_pos.le m))

/-- Termwise `k`-th derivative convergence of the Bernstein-ellipse Chebyshev series on
`Set.Icc (-1 : ℝ) 1`. -/
theorem hasSum_bernsteinChebyshevCoeff_iteratedDeriv {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → f x = (F (x : ℂ)).re)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ Polynomial.Chebyshev.bernsteinChebyshevCoeff F m *
      iteratedDeriv k (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval y) x)
      (iteratedDeriv k f x) := by
  let ρ₀ : ℝ := (1 + ρ) / 2; let ρ₁ : ℝ := (ρ₀ + ρ) / 2
  have h1ρ₀ : 1 < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀ρ₁ : ρ₀ < ρ₁ := by dsimp [ρ₀, ρ₁]; linarith
  have hρ₁ρ : ρ₁ < ρ := by dsimp [ρ₀, ρ₁]; linarith
  have h1ρ₁ : 1 < ρ₁ := h1ρ₀.trans hρ₀ρ₁; have hρ₁_pos : 0 < ρ₁ := zero_lt_one.trans h1ρ₁
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ; let R : ℝ := Complex.bernsteinSemiMajor ρ₀
  have h1R : 1 < R := Complex.one_lt_bernsteinSemiMajor h1ρ₀; let s : Set ℝ := Set.Ioo (-R) R
  have hIcc_sub : Set.Icc (-1 : ℝ) 1 ⊆ s := fun y hy ↦
    ⟨by dsimp [R]; linarith [hy.1, h1R], by dsimp [R]; linarith [hy.2, h1R]⟩
  have hs_ell : ∀ y ∈ s, (y : ℂ) ∈ Complex.bernsteinEllipse ρ := fun y hy ↦
    ofReal_mem_bernsteinEllipse_of_abs_lt hρ
      ((abs_lt.mpr hy).trans (bernsteinSemiMajor_strictMono h1ρ₀ (by linarith)))
  let a : ℕ → ℝ := Polynomial.Chebyshev.bernsteinChebyshevCoeff F
  let g : ℕ → ℝ → ℝ := fun j y ↦
    ∑' m : ℕ, a m * iteratedDeriv j (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval t) y
  have hsumm : ∀ j : ℕ, Summable (fun m : ℕ ↦ 2 * M * (m : ℝ) ^ (2 * j) * (ρ₁ / ρ) ^ m) :=
    fun j ↦ by
      have hnorm_lt : ‖ρ₁ / ρ‖ < 1 := by
        rw [Real.norm_of_nonneg (div_nonneg hρ₁_pos.le hρ_pos.le)]
        exact (div_lt_one hρ_pos).mpr hρ₁ρ
      simpa only [mul_assoc] using
        (summable_pow_mul_geometric_of_norm_lt_one (2 * j) hnorm_lt).mul_left (2 * M)
  have hterm_bound : ∀ (j m : ℕ) (y : ℝ), y ∈ s →
      ‖a m * iteratedDeriv j (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval t) y‖ ≤
        2 * M * (m : ℝ) ^ (2 * j) * (ρ₁ / ρ) ^ m := fun j m y hy ↦ by
    have hpow : ρ ^ (-(m : ℤ)) * ρ₁ ^ m = (ρ₁ / ρ) ^ m := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, inv_mul_eq_div]
    have hprod := mul_le_mul (bernsteinChebyshevCoeff_abs_le hρ hF_diff hF_real hF_bound m)
      (abs_iteratedDeriv_chebyshevT_le_on_Icc h1ρ₀ hρ₀ρ₁ m j ⟨hy.1.le, hy.2.le⟩) (abs_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two
        ((norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))))
        (zpow_nonneg hρ_pos.le _))
    rw [Real.norm_eq_abs, abs_mul]; exact hprod.trans_eq (by rw [← hpow]; ring)
  have hunif : ∀ j : ℕ, TendstoUniformlyOn (fun N : ℕ ↦ fun y : ℝ ↦ ∑ m ∈ Finset.range N,
      a m * iteratedDeriv j (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval t) y) (g j) atTop s :=
    fun j ↦ tendstoUniformlyOn_tsum_nat (hsumm j) (hterm_bound j)
  have hderiv_ind : ∀ j : ℕ, ∀ y ∈ s, iteratedDeriv j f y = g j y := by
    intro j; induction j with
    | zero => intro y hy; rw [iteratedDeriv_zero, hf y (hs_ell y hy)]
              exact (hasSum_bernsteinChebyshevCoeff_of_mem_bernsteinEllipse hρ hF_diff hF_real
                (hs_ell y hy)).tsum_eq.symm
    | succ j ih =>
        intro y hy
        rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) ih).deriv_eq]
        refine (hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hunif (j + 1))
          (Eventually.of_forall fun N z _ ↦ ?_) (fun z hz ↦ (hunif j).tendsto_at hz) hy).deriv
        have hterm : ∀ m ∈ Finset.range N, HasDerivAt
            (fun w : ℝ ↦ a m * iteratedDeriv j (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval t) w)
            (a m * iteratedDeriv (j + 1) (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval t) z) z :=
          fun m _ ↦ by
            have hdiff_m : DifferentiableAt ℝ
                (iteratedDeriv j (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval t)) z :=
              ((Polynomial.Chebyshev.contDiff_eval_T (m : ℤ) (j + 1)).differentiable_iteratedDeriv
                j (by norm_cast; omega)).differentiableAt
            simpa only [← iteratedDeriv_succ] using hdiff_m.hasDerivAt.const_mul (a m)
        simpa using HasDerivAt.fun_sum hterm
  rw [hderiv_ind k x (hIcc_sub hx)]
  exact (Summable.of_norm_bounded (hsumm k) fun m ↦ hterm_bound k m x (hIcc_sub hx)).hasSum

private lemma hasSum_sub_chebyshevCGLInterpolant_iteratedDeriv {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → f x = (F (x : ℂ)).re)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun s : ℕ ↦
      Polynomial.Chebyshev.bernsteinChebyshevCoeff F (s + (n + 1)) *
        (iteratedDeriv k (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ (s + (n + 1) : ℕ)).eval y) x -
          iteratedDeriv k (fun y : ℝ ↦
            (Polynomial.Chebyshev.T ℝ (chebyshevCGLAliasDeg n (s + (n + 1)))).eval y) x))
      (iteratedDeriv k f x -
        iteratedDeriv k (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x) := by
  let nodes := Polynomial.Chebyshev.clenshawCurtisNode n
  let basis := Lagrange.basis (Finset.univ : Finset (Fin (n + 1))) nodes
  let w : Fin (n + 1) → ℝ := fun j ↦ iteratedDeriv k (fun y : ℝ ↦ (basis j).eval y) x
  have hlin : ∀ h : ℝ → ℝ, iteratedDeriv k (fun y : ℝ ↦ (chebyshevCGLInterpolant n h).eval y) x =
      ∑ j : Fin (n + 1), h (nodes j) * w j := fun h ↦ by
    have hfun : (fun y : ℝ ↦ (chebyshevCGLInterpolant n h).eval y) =
        ∑ j : Fin (n + 1), fun y : ℝ ↦ h (nodes j) * (basis j).eval y := by
      ext y; simp only [chebyshevCGLInterpolant_def, Lagrange.interpolate_apply,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_apply,
        nodes, basis]
    rw [hfun, iteratedDeriv_sum]
    · exact Finset.sum_congr rfl fun j _ ↦
        iteratedDeriv_const_mul (h (nodes j)) (Polynomial.contDiff_eval (basis j) k).contDiffAt
    · exact fun j _ ↦ ((Polynomial.contDiff_eval (basis j) k).const_smul (h (nodes j))).contDiffAt
  have hsum_j : ∀ j : Fin (n + 1), HasSum (fun m : ℕ ↦
      (Polynomial.Chebyshev.bernsteinChebyshevCoeff F m *
        (Polynomial.Chebyshev.T ℝ m).eval (nodes j)) * w j) (f (nodes j) * w j) := fun j ↦ by
    have hj_ell : (nodes j : ℂ) ∈ Complex.bernsteinEllipse ρ :=
      Complex.ofReal_Icc_subset_bernsteinEllipse hρ
        ⟨nodes j, Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n j, rfl⟩
    have hbase := hasSum_bernsteinChebyshevCoeff_of_mem_bernsteinEllipse hρ hF_diff hF_real hj_ell
    rw [← hf (nodes j) hj_ell] at hbase; exact hbase.mul_right (w j)
  have h2 : HasSum (fun m : ℕ ↦ Polynomial.Chebyshev.bernsteinChebyshevCoeff F m * iteratedDeriv k
      (fun y : ℝ ↦
        (chebyshevCGLInterpolant n (fun t ↦ (Polynomial.Chebyshev.T ℝ m).eval t)).eval y) x)
      (iteratedDeriv k (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x) := by
    have htot := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (n + 1)))) ↦ hsum_j j
    rw [← hlin f] at htot; refine htot.congr_fun fun m ↦ ?_
    rw [hlin (fun t ↦ (Polynomial.Chebyshev.T ℝ m).eval t), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 := hasSum_bernsteinChebyshevCoeff_iteratedDeriv hρ hF_diff hF_real hF_bound hf k hx
  have htail := (hasSum_nat_add_iff' (n + 1)).mpr (h1.sub h2)
  have hvanish : ∑ m ∈ Finset.range (n + 1),
      (Polynomial.Chebyshev.bernsteinChebyshevCoeff F m *
        iteratedDeriv k (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval y) x -
      Polynomial.Chebyshev.bernsteinChebyshevCoeff F m * iteratedDeriv k (fun y : ℝ ↦
        (chebyshevCGLInterpolant n (fun t ↦ (Polynomial.Chebyshev.T ℝ m).eval t)).eval y) x) =
      0 := Finset.sum_eq_zero fun m hm ↦ by
    rw [chebyshevCGLInterpolant_chebyshevT hn m,
      chebyshevCGLAliasDeg_of_le hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), sub_self]
  rw [hvanish, sub_zero] at htail
  exact htail.congr_fun fun s ↦ by
    rw [chebyshevCGLInterpolant_chebyshevT hn (s + (n + 1)), ← mul_sub]

private lemma norm_sub_chebyshevCGLInterpolant_iteratedDeriv_le_of_bound
    {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → f x = (F (x : ℂ)).re)
    {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {g : ℕ → ℝ} {S : ℝ} (hg : HasSum g S)
    (hle : ∀ s : ℕ, 4 * M * ((s + (n + 1) : ℕ) : ℝ) ^ (2 * k) *
      ρ ^ (-((s + (n + 1) : ℕ) : ℤ)) ≤ g s) :
    |iteratedDeriv k f x - iteratedDeriv k (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
      S := by
  rw [← Real.norm_eq_abs]
  refine (hasSum_sub_chebyshevCGLInterpolant_iteratedDeriv
    hρ hF_diff hF_real hF_bound hf hn k hx).norm_le_of_bounded hg fun s ↦ ?_
  set m : ℕ := s + (n + 1)
  have hd2 : |iteratedDeriv k
      (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ (chebyshevCGLAliasDeg n m)).eval y) x| ≤
      (m : ℝ) ^ (2 * k) :=
    (abs_iteratedDeriv_chebyshevT_le (chebyshevCGLAliasDeg n m) k hx).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr ((chebyshevCGLAliasDeg_le n m).trans (by omega))) (2 * k))
  have hdiff_le : |iteratedDeriv k (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval y) x -
      iteratedDeriv k
        (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ (chebyshevCGLAliasDeg n m)).eval y) x| ≤
      2 * (m : ℝ) ^ (2 * k) :=
    (abs_sub _ _).trans (by linarith [abs_iteratedDeriv_chebyshevT_le m k hx])
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (bernsteinChebyshevCoeff_abs_le hρ hF_diff hF_real hF_bound m) hdiff_le
    (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two
      ((norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))))
      (zpow_nonneg (zero_lt_one.trans hρ).le _))).trans ?_
  exact ((by ring : (2 * M * ρ ^ (-(m : ℤ))) * (2 * (m : ℝ) ^ (2 * k)) =
    4 * M * (m : ℝ) ^ (2 * k) * ρ ^ (-(m : ℤ))).trans_le (hle s))

private lemma add_one_pow_le_descFactorial (s d : ℕ) : (s + 1) ^ d ≤ (s + d).descFactorial d := by
  rw [Nat.descFactorial_eq_prod_range]
  calc (s + 1) ^ d = ∏ _i ∈ Finset.range d, (s + 1) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range d, (s + d - i) :=
        Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega

private lemma hasSum_descFactorial_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    HasSum (fun s : ℕ ↦ ((s + d).descFactorial d : ℝ) * r ^ s)
      ((d.factorial : ℝ) / (1 - r) ^ (d + 1)) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hbase := hasSum_descFactorial_mul_geometric_of_norm_lt_one d hnorm
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rcases eq_or_ne d 0 with rfl | hd0
    · simpa using hbase
    · have h1 : (fun s : ℕ ↦ ((s + d).descFactorial d : ℝ) * (0 : ℝ) ^ s) =
          fun s : ℕ ↦ if s = 0 then (d.factorial : ℝ) else 0 := by
        ext s; rcases eq_or_ne s 0 with rfl | hs0 <;> simp [Nat.descFactorial_self, *]
      rw [h1]; simp [hasSum_ite_eq]
  · have hshift := (hasSum_nat_add_iff' d).mpr hbase
    have hzero : ∑ m ∈ Finset.range d, ((m.descFactorial d : ℝ) * r ^ m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm), Nat.cast_zero, zero_mul]
    rw [hzero, sub_zero] at hshift
    have hmul := hshift.mul_left ((r ^ d)⁻¹)
    rw [mul_div_assoc', mul_left_comm, inv_mul_cancel₀ (pow_ne_zero d hr_pos.ne'), mul_one] at hmul
    refine hmul.congr_fun fun s ↦ ?_
    rw [pow_add, mul_comm (r ^ s) (r ^ d), ← mul_assoc (r ^ d)⁻¹,
      mul_comm (r ^ d)⁻¹ ((s + d).descFactorial d : ℝ), mul_assoc ((s + d).descFactorial d : ℝ),
      ← mul_assoc (r ^ d)⁻¹, inv_mul_cancel₀ (pow_ne_zero d hr_pos.ne'), one_mul]

/-- Explicit upper bound on `|iteratedDeriv k f x|` over `x ∈ [-1, 1]` for functions extending
holomorphically to `Complex.bernsteinEllipse ρ` (`1 < ρ`) with modulus at most `M`. -/
noncomputable def bernsteinIteratedDerivBound (k : ℕ) (ρ M : ℝ) : ℝ :=
  if k = 0 then M else 2 * ((2 * k).factorial : ℝ) * M * ρ ^ (2 * k) / (ρ - 1) ^ (2 * k + 1)

/-- Definitional formula for `bernsteinIteratedDerivBound`. -/
theorem bernsteinIteratedDerivBound_def (k : ℕ) (ρ M : ℝ) :
    bernsteinIteratedDerivBound k ρ M =
      if k = 0 then M
      else 2 * ((2 * k).factorial : ℝ) * M * ρ ^ (2 * k) / (ρ - 1) ^ (2 * k + 1) := rfl

/-- Uniform bound `|iteratedDeriv k f x| ≤ bernsteinIteratedDerivBound k ρ M` on `[-1, 1]`
derived directly from the Bernstein-ellipse Chebyshev series. -/
theorem abs_iteratedDeriv_le_bernsteinIteratedDerivBound {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → f x = (F (x : ℂ)).re)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |iteratedDeriv k f x| ≤ bernsteinIteratedDerivBound k ρ M := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [bernsteinIteratedDerivBound_def, ↓reduceIte, iteratedDeriv_zero]
    have hx_ell := Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩
    rw [hf x hx_ell]; exact (Complex.abs_re_le_norm _).trans (hF_bound _ hx_ell)
  · simp only [bernsteinIteratedDerivBound_def, hk0, ↓reduceIte]
    have hsum := (hasSum_nat_add_iff' 1).mpr
      (hasSum_bernsteinChebyshevCoeff_iteratedDeriv hρ hF_diff hF_real hF_bound hf k hx)
    have h0 : ∑ m ∈ Finset.range 1, Polynomial.Chebyshev.bernsteinChebyshevCoeff F m *
        iteratedDeriv k (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval y) x = 0 := by
      rw [Finset.sum_range_one, Nat.cast_zero, Polynomial.Chebyshev.T_zero]
      simp [iteratedDeriv_const, hk0]
    rw [h0, sub_zero] at hsum
    let A : ℝ := 2 * M * ρ⁻¹
    have hmaj := (hasSum_descFactorial_tail
      (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ) (2 * k)).mul_left A
    have hrhs : A * (((2 * k).factorial : ℝ) / (1 - ρ⁻¹) ^ (2 * k + 1)) =
        2 * ((2 * k).factorial : ℝ) * M * ρ ^ (2 * k) / (ρ - 1) ^ (2 * k + 1) := by
      rw [show 1 - ρ⁻¹ = (ρ - 1) / ρ by rw [sub_div, div_self hρ0.ne', one_div],
        div_pow, div_div_eq_mul_div, pow_succ' ρ (2 * k)]; dsimp [A]; field_simp
    rw [hrhs] at hmaj; rw [← Real.norm_eq_abs]
    refine hsum.norm_le_of_bounded hmaj fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have ha := bernsteinChebyshevCoeff_abs_le hρ hF_diff hF_real hF_bound (s + 1)
    have hd : |iteratedDeriv k (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ (s + 1 : ℕ)).eval y) x| ≤
        (((s + 2 * k).descFactorial (2 * k)) : ℝ) :=
      (abs_iteratedDeriv_chebyshevT_le (s + 1) k hx).trans
        (by exact_mod_cast add_one_pow_le_descFactorial s (2 * k))
    have hz : ρ ^ (-((s : ℤ) + 1)) = ρ⁻¹ * (ρ⁻¹) ^ s := by
      rw [show -((s : ℤ) + 1) = (-1 : ℤ) + -(s : ℤ) by omega,
        zpow_add₀ hρ0.ne', zpow_neg_one, zpow_neg, zpow_natCast, inv_pow]
    exact (mul_le_mul ha hd (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp [A]; push_cast at *; rw [hz]; ring)

/-- **Repaired `k`-th derivative spectral convergence bound (Erratum 4, explicit `k`-only
prefactor)**: on `Set.Icc (-1 : ℝ) 1`,
`|iteratedDeriv k f x - iteratedDeriv k (fun y ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
  4 ^ (k + 1) * (2 * k)! * M * n ^ (2 * k) * ρ ^ (2 * k) * ρ ^ (-n) / (ρ - 1) ^ (2 * k + 1)`. -/
theorem iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → f x = (F (x : ℂ)).re)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |iteratedDeriv k f x - iteratedDeriv k (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
      4 ^ (k + 1) * ((2 * k).factorial : ℝ) * M * (n : ℝ) ^ (2 * k) * ρ ^ (2 * k) *
        ρ ^ (-(n : ℤ)) / (ρ - 1) ^ (2 * k + 1) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  have h2k_pos : 1 ≤ 2 * k := by omega
  let A : ℝ := 4 ^ (k + 1) * M * (n : ℝ) ^ (2 * k) * ρ ^ (-(n : ℤ)) * ρ⁻¹
  have hmaj := (hasSum_descFactorial_tail
    (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ) (2 * k)).mul_left A
  have hrhs : A * (((2 * k).factorial : ℝ) / (1 - ρ⁻¹) ^ (2 * k + 1)) =
      4 ^ (k + 1) * ((2 * k).factorial : ℝ) * M * (n : ℝ) ^ (2 * k) * ρ ^ (2 * k) *
        ρ ^ (-(n : ℤ)) / (ρ - 1) ^ (2 * k + 1) := by
    rw [show 1 - ρ⁻¹ = (ρ - 1) / ρ by rw [sub_div, div_self hρ0.ne', one_div],
      div_pow, div_div_eq_mul_div, pow_succ' ρ (2 * k)]; dsimp [A]; field_simp
  rw [hrhs] at hmaj
  refine norm_sub_chebyshevCGLInterpolant_iteratedDeriv_le_of_bound
    hρ hF_diff hF_real hF_bound hf hn hx hmaj fun s ↦ ?_
  set m : ℕ := s + (n + 1)
  have hm_prod : m ≤ 2 * n * (s + 1) := by
    have h1 : n + 1 ≤ 2 * n := by omega
    have h2 : s ≤ 2 * n * s := by nlinarith
    dsimp [m]; linarith
  have hm_pow : (m : ℝ) ^ (2 * k) ≤
      4 ^ k * (n : ℝ) ^ (2 * k) * ((s + 2 * k).descFactorial (2 * k) : ℝ) := by
    have h1 : (m : ℝ) ≤ 2 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hm_prod
    have h2 : ((s + 1 : ℕ) : ℝ) ^ (2 * k) ≤ ((s + 2 * k).descFactorial (2 * k) : ℝ) := by
      exact_mod_cast add_one_pow_le_descFactorial s (2 * k)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (2 * k)).trans ?_
    rw [mul_pow, mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hzpow : ρ ^ (-(m : ℤ)) = ρ ^ (-(n : ℤ)) * ρ⁻¹ * (ρ⁻¹) ^ s := by
    have hcast : -(m : ℤ) = -(n : ℤ) + (-1 : ℤ) + -(s : ℤ) := by dsimp [m]; omega
    rw [hcast, zpow_add₀ hρ0.ne', zpow_add₀ hρ0.ne', zpow_neg_one]
    simp only [zpow_neg, zpow_natCast, inv_pow]
  have h2k_eq : 2 * k = (2 * k - 1) + 1 := (Nat.sub_add_cancel h2k_pos).symm
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_pow (by positivity))
    (by positivity)).trans_eq ?_
  dsimp [A]; rw [hzpow, pow_succ, h2k_eq]; ring

/-- **Repaired `k`-th derivative spectral convergence bound (Erratum 4, `(k, ρ)`-dependent
prefactor)**: on `Set.Icc (-1 : ℝ) 1`,
`|iteratedDeriv k f x - iteratedDeriv k (fun y ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
  C * M * n ^ (2 * k) * ρ ^ (-n) / (ρ - 1) ^ (k + 1)`. -/
theorem exists_iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le {k : ℕ} (hk : 1 ≤ k)
    {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C > 0, ∀ {M : ℝ} {F : ℂ → ℂ}, DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0) →
      (∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M) → ∀ {f : ℝ → ℝ},
      (∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → f x = (F (x : ℂ)).re) →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      |iteratedDeriv k f x - iteratedDeriv k (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
        C * M * (n : ℝ) ^ (2 * k) * ρ ^ (-(n : ℤ)) / (ρ - 1) ^ (k + 1) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  refine ⟨4 ^ (k + 1) * ((2 * k).factorial : ℝ) * ρ ^ (2 * k) / (ρ - 1) ^ k, by positivity, ?_⟩
  intro M F hF_diff hF_real hF_bound f hf n hn x hx
  refine (iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le
    hρ hF_diff hF_real hF_bound hf hn hk hx).trans_eq ?_
  have hpow : (ρ - 1) ^ (2 * k + 1) = (ρ - 1) ^ k * (ρ - 1) ^ (k + 1) := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
  rw [hpow, ← div_div]; ring

/-- **Repaired `k`-th derivative spectral convergence bound on a sub-ellipse (`1 < ρ₁ < ρ`)**:
`|iteratedDeriv k f x - iteratedDeriv k (fun y ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
  C * M * ρ₁ ^ (-n)` on `Set.Icc (-1 : ℝ) 1`. -/
theorem iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le_subradius
    {ρ ρ₁ : ℝ} (hρ₁ : 1 < ρ₁) (hρ₁ρ : ρ₁ < ρ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {M : ℝ} {F : ℂ → ℂ}, DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0) →
      (∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M) → ∀ {f : ℝ → ℝ},
      (∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → f x = (F (x : ℂ)).re) →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      |iteratedDeriv k f x - iteratedDeriv k (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
        C * M * ρ₁ ^ (-(n : ℤ)) := by
  have hρ : 1 < ρ := hρ₁.trans hρ₁ρ; have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ₁0 : 0 < ρ₁ := zero_lt_one.trans hρ₁; have h2k_pos : 1 ≤ 2 * k := by omega
  let q : ℝ := ρ₁ / ρ
  have hnorm_q : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hρ₁0.le hρ0.le)]; exact (div_lt_one hρ0).mpr hρ₁ρ
  have hsumm : Summable (fun m : ℕ ↦ (m : ℝ) ^ (2 * k) * q ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one (2 * k) hnorm_q
  let S : ℝ := ∑' m : ℕ, (m : ℝ) ^ (2 * k) * q ^ m
  have hS_pos : 0 < S := lt_of_lt_of_le (by dsimp [q]; positivity)
    (hsumm.le_tsum 1 fun m _ ↦ by dsimp [q]; positivity)
  refine ⟨4 * S, by positivity, ?_⟩
  intro M F hF_diff hF_real hF_bound f hf n hn x hx
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  have hsumm_shift : Summable (fun s : ℕ ↦
      4 * M * ρ₁ ^ (-(n : ℤ)) * (((s + (n + 1) : ℕ) : ℝ) ^ (2 * k) * q ^ (s + (n + 1)))) :=
    ((summable_nat_add_iff (n + 1)).mpr hsumm).mul_left (4 * M * ρ₁ ^ (-(n : ℤ)))
  have htsum_le : (∑' s : ℕ,
      4 * M * ρ₁ ^ (-(n : ℤ)) * (((s + (n + 1) : ℕ) : ℝ) ^ (2 * k) * q ^ (s + (n + 1)))) ≤
      4 * S * M * ρ₁ ^ (-(n : ℤ)) := by
    rw [tsum_mul_left]
    have htail_le : (∑' s : ℕ, (((s + (n + 1) : ℕ) : ℝ) ^ (2 * k) * q ^ (s + (n + 1)))) ≤ S := by
      have hsplit := hsumm.sum_add_tsum_nat_add (n + 1)
      have hnonneg : 0 ≤ ∑ m ∈ Finset.range (n + 1), (m : ℝ) ^ (2 * k) * q ^ m :=
        Finset.sum_nonneg fun m _ ↦ by dsimp [q]; positivity
      dsimp [S]; linarith
    exact (mul_le_mul_of_nonneg_left htail_le (by positivity)).trans_eq (by ring)
  refine (norm_sub_chebyshevCGLInterpolant_iteratedDeriv_le_of_bound
    hρ hF_diff hF_real hF_bound hf hn hx hsumm_shift.hasSum fun s ↦ ?_).trans htsum_le
  set m : ℕ := s + (n + 1)
  have hzpow_le : ρ₁ ^ (-(m : ℤ)) ≤ ρ₁ ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hρ₁0 n) (pow_le_pow_right₀ hρ₁.le (by dsimp [m]; omega))
  have hsplit_pow : ρ ^ (-(m : ℤ)) = q ^ m * ρ₁ ^ (-(m : ℤ)) := by
    dsimp [q]; rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv,
      mul_comm (ρ₁ ^ m) (ρ ^ m)⁻¹, mul_assoc (ρ ^ m)⁻¹,
      mul_inv_cancel₀ (pow_ne_zero m hρ₁0.ne'), mul_one]
  have h2k_eq : 2 * k = (2 * k - 1) + 1 := (Nat.sub_add_cancel h2k_pos).symm
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzpow_le (by positivity))
    (by dsimp [q]; positivity)).trans_eq' ?_
  rw [hsplit_pow, h2k_eq]; ring

/-- **Repaired `k`-th derivative spectral convergence bound on a larger ellipse (`1 < ρ < ρ'`)**:
`|iteratedDeriv k f x - iteratedDeriv k (fun y ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
  C * M' * ρ ^ (-n) / (ρ - 1) ^ (k + 1)` on `Set.Icc (-1 : ℝ) 1`. -/
theorem iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le_largerEllipse
    {ρ ρ' : ℝ} (hρ : 1 < ρ) (hρρ' : ρ < ρ') {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {M' : ℝ} {F : ℂ → ℂ}, DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ') →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0) →
      (∀ z ∈ Complex.bernsteinEllipse ρ', ‖F z‖ ≤ M') → ∀ {f : ℝ → ℝ},
      (∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ' → f x = (F (x : ℂ)).re) →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      |iteratedDeriv k f x - iteratedDeriv k (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
        C * M' * ρ ^ (-(n : ℤ)) / (ρ - 1) ^ (k + 1) := by
  obtain ⟨C₁, hC₁_pos, hsub⟩ :=
    iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le_subradius hρ hρρ' hk
  have hρ1_pos : 0 < ρ - 1 := sub_pos.mpr hρ
  refine ⟨C₁ * (ρ - 1) ^ (k + 1), by positivity, ?_⟩
  intro M' F hF_diff hF_real hF_bound f hf n hn x hx
  have hdiv : C₁ * (ρ - 1) ^ (k + 1) * M' * ρ ^ (-(n : ℤ)) / (ρ - 1) ^ (k + 1) =
      C₁ * M' * ρ ^ (-(n : ℤ)) := by field_simp
  rw [hdiv]; exact hsub hF_diff hF_real hF_bound hf hn hx

private lemma eval_chebyshevT_complex_ofReal (m : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.T ℂ m).eval (x : ℂ) =
      (((Polynomial.Chebyshev.T ℝ m).eval x : ℝ) : ℂ) := by simp

private lemma abs_sub_deriv_chebyshevCGLInterpolant_T_succ_at_one {m : ℕ} (hm : 1 ≤ m) :
    |iteratedDeriv 1 (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (m + 1 : ℕ)).eval x) 1 -
      iteratedDeriv 1 (fun y : ℝ ↦
        (chebyshevCGLInterpolant m
          (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (m + 1 : ℕ)).eval x)).eval y) 1| =
      4 * (m : ℝ) := by
  have hinterp : chebyshevCGLInterpolant m
      (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (m + 1 : ℕ)).eval x) =
      Polynomial.Chebyshev.T ℝ (m - 1) :=
    chebyshevCGLInterpolant_chebyshevT_add hm (by omega : 1 ≤ m)
  have hd_f : iteratedDeriv 1 (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (m + 1 : ℕ)).eval x) 1 =
      ((m + 1 : ℕ) : ℝ) ^ 2 := by
    rw [iteratedDeriv_one]; exact Polynomial.Chebyshev.deriv_eval_T_one (m + 1)
  have hd_p : iteratedDeriv 1 (fun y : ℝ ↦
      (chebyshevCGLInterpolant m
        (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (m + 1 : ℕ)).eval x)).eval y) 1 =
      ((m - 1 : ℕ) : ℝ) ^ 2 := by
    have hsubZ : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
    rw [iteratedDeriv_one, hinterp, ← hsubZ]; exact Polynomial.Chebyshev.deriv_eval_T_one (m - 1)
  rw [hd_f, hd_p, Nat.cast_sub hm, Nat.cast_one]; push_cast
  rw [show ((m : ℝ) + 1) ^ 2 - ((m : ℝ) - 1) ^ 2 = 4 * (m : ℝ) by ring,
    abs_of_nonneg (by positivity)]

/-- **Erratum 4 counterexample (unrepaired bound without `n ^ (2 * k)`)**: for `k = 1`, `ρ = 2`,
no `n`-independent `C` bounds `|deriv f 1 - deriv (chebyshevCGLInterpolant n f) 1|` by
`C * M * 2 ^ (-n) / (2 - 1) ^ 2`. -/
theorem not_spectral_convergence_deriv_unrepaired :
    ¬ ∃ C : ℝ, ∀ {M : ℝ} {F : ℂ → ℂ},
      DifferentiableOn ℂ F (Complex.bernsteinEllipse 2) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0) →
      (∀ z ∈ Complex.bernsteinEllipse 2, ‖F z‖ ≤ M) → ∀ {f : ℝ → ℝ},
      (∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse 2 → f x = (F (x : ℂ)).re) →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      |iteratedDeriv 1 f x - iteratedDeriv 1 (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
        C * M * (2 : ℝ) ^ (-(n : ℤ)) / (2 - 1 : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩; let n : ℕ := Nat.ceil (|C| + 1)
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hn_ge : |C| + 1 ≤ (n : ℝ) := Nat.le_ceil _
  have hineq := hC (M := (2 : ℝ) ^ (n + 1))
    (F := fun z ↦ (Polynomial.Chebyshev.T ℂ (n + 1 : ℕ)).eval z)
    (fun z _ ↦ (Polynomial.Chebyshev.T ℂ (n + 1 : ℕ)).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ congr_arg Complex.im (eval_chebyshevT_complex_ofReal (n + 1) x))
    (fun z hz ↦ norm_chebyshevT_bernsteinEllipse_le_pow (by norm_num : (1 : ℝ) < 2) (n + 1) hz)
    (f := fun x ↦ (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval x)
    (fun x _ ↦ (congr_arg Complex.re (eval_chebyshevT_complex_ofReal (n + 1) x)).symm)
    hn (x := 1) ⟨by norm_num, by norm_num⟩
  have hrhs : C * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(n : ℤ)) / (2 - 1 : ℝ) ^ 2 = 2 * C := by
    rw [pow_succ, zpow_neg, zpow_natCast, show (2 - 1 : ℝ) ^ 2 = 1 by norm_num, div_one,
      mul_assoc C, mul_assoc (2 ^ n), mul_comm 2 (2 ^ n)⁻¹, ← mul_assoc (2 ^ n),
      mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul, mul_comm]
  rw [abs_sub_deriv_chebyshevCGLInterpolant_T_succ_at_one hn, hrhs] at hineq
  linarith [le_abs_self C]

/-- **Erratum 4 counterexample (necessity of `ρ ^ (2 * k) / (ρ - 1) ^ (2 * k + 1)` when `C_k`
depends only on `k`)**: for `k = 1`, no `(ρ, n)`-independent `C` bounds
`|deriv f 1 - deriv (chebyshevCGLInterpolant n f) 1|` by
`C * M * n ^ 2 * ρ ^ (-n) / (ρ - 1) ^ 2`. -/
theorem not_spectral_convergence_deriv_const_k_only_denom_succ :
    ¬ ∃ C : ℝ, ∀ {ρ M : ℝ}, 1 < ρ → ∀ {F : ℂ → ℂ},
      DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0) →
      (∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M) → ∀ {f : ℝ → ℝ},
      (∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → f x = (F (x : ℂ)).re) →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      |iteratedDeriv 1 f x - iteratedDeriv 1 (fun y : ℝ ↦ (chebyshevCGLInterpolant n f).eval y) x| ≤
        C * M * (n : ℝ) ^ 2 * ρ ^ (-(n : ℤ)) / (ρ - 1) ^ 2 := by
  rintro ⟨C, hC⟩; let ρ : ℝ := max C 0 + 2
  have hρ : 1 < ρ := by dsimp [ρ]; linarith [le_max_right C 0]
  have hineq := hC hρ (M := ρ ^ 2)
    (F := fun z ↦ (Polynomial.Chebyshev.T ℂ (2 : ℕ)).eval z)
    (fun z _ ↦ (Polynomial.Chebyshev.T ℂ (2 : ℕ)).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ congr_arg Complex.im (eval_chebyshevT_complex_ofReal 2 x))
    (fun z hz ↦ norm_chebyshevT_bernsteinEllipse_le_pow hρ 2 hz)
    (f := fun x ↦ (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval x)
    (fun x _ ↦ (congr_arg Complex.re (eval_chebyshevT_complex_ofReal 2 x)).symm)
    (n := 1) le_rfl (x := 1) ⟨by norm_num, by norm_num⟩
  have hlhs := abs_sub_deriv_chebyshevCGLInterpolant_T_succ_at_one (m := 1) le_rfl
  rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_one, mul_one] at hlhs
  have hρ_ne : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have hρ1_pos : 0 < ρ - 1 := sub_pos.mpr hρ
  have hrhs_eq : C * ρ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * ρ ^ (-(1 : ℤ)) / (ρ - 1) ^ 2 =
      C * ρ / (ρ - 1) ^ 2 := by
    rw [Nat.cast_one, one_pow, mul_one, zpow_neg_one, sq, mul_assoc C, mul_assoc ρ,
      mul_inv_cancel₀ hρ_ne, mul_one]
  have hrhs_le : C * ρ ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * ρ ^ (-(1 : ℤ)) / (ρ - 1) ^ 2 < 1 := by
    rw [hrhs_eq, div_lt_one (sq_pos_of_pos hρ1_pos)]
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hC_nn : 0 ≤ max C 0 := le_max_right C 0
    have hprod_le : C * ρ ≤ max C 0 * (max C 0 + 2) :=
      mul_le_mul_of_nonneg_right hC_le (by dsimp [ρ]; linarith)
    have hsq_eq : (ρ - 1) ^ 2 = (max C 0 + 1) ^ 2 := by dsimp [ρ]; ring
    nlinarith
  rw [hlhs] at hineq; linarith

end SpectralConvergence

/-! ### Section 4: Quadratic Least-Squares Gradient Descent Convergence -/

section LeastSquaresGD

/-- Empirical mean-squared error objective
`L(θ) = (1 / m) * ∑ i, (∑ j, A i j * θ j - b i) ^ 2`. -/
noncomputable def leastSquaresObj (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (θ : Fin p → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, (∑ j : Fin p, A i j * θ j - b i) ^ 2

/-- Definitional formula for `leastSquaresObj`. -/
theorem leastSquaresObj_def (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (θ : Fin p → ℝ) : leastSquaresObj m A b θ =
    (1 / (m : ℝ)) * ∑ i : Fin m, (∑ j : Fin p, A i j * θ j - b i) ^ 2 := rfl

/-- Euclidean norm-squared representation `leastSquaresObj m A b θ = (1 / m) * ‖A *ᵥ θ - b‖₂^2`. -/
theorem leastSquaresObj_eq_norm_sq (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (θ : Fin p → ℝ) :
    leastSquaresObj m A b θ = (1 / (m : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ θ - b)‖ ^ 2 := by
  rw [leastSquaresObj_def, EuclideanSpace.real_norm_sq_eq]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct])

/-- Exact Euclidean gradient `(2 / m) • (Aᵀ *ᵥ (A *ᵥ θ - b))` of `leastSquaresObj m A b`. -/
noncomputable def leastSquaresGrad (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (θ : Fin p → ℝ) : Fin p → ℝ :=
  (2 / (m : ℝ)) • (Aᵀ *ᵥ (A *ᵥ θ - b))

/-- Definitional formula for `leastSquaresGrad`. -/
theorem leastSquaresGrad_def (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (θ : Fin p → ℝ) :
    leastSquaresGrad m A b θ = (2 / (m : ℝ)) • (Aᵀ *ᵥ (A *ᵥ θ - b)) := rfl

/-- Exact Fréchet gradient of `leastSquaresObj m A b` on `EuclideanSpace ℝ (Fin p)`. -/
theorem hasGradientAt_leastSquaresObj (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (θ : Fin p → ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin p) ↦ leastSquaresObj m A b x.ofLp)
      (WithLp.toLp 2 (leastSquaresGrad m A b θ)) (WithLp.toLp 2 θ) := by
  rw [hasGradientAt_iff_hasFDerivAt]; refine hasFDerivAt_iff_isLittleO.mpr ?_
  have hrem : (fun x : EuclideanSpace ℝ (Fin p) ↦
      leastSquaresObj m A b x.ofLp - leastSquaresObj m A b θ -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (WithLp.toLp 2 (leastSquaresGrad m A b θ))) (x - WithLp.toLp 2 θ)) =
      fun x : EuclideanSpace ℝ (Fin p) ↦
        (1 / (m : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ (x.ofLp - θ))‖ ^ 2 := by
    ext x; let r : Fin m → ℝ := A *ᵥ θ - b; let d : Fin p → ℝ := x.ofLp - θ
    have hsplit : A *ᵥ x.ofLp - b = r + A *ᵥ d := by
      ext i; simp only [r, d, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct]
      have hsum : ∑ j : Fin p, A i j * x.ofLp j =
          ∑ j : Fin p, A i j * θ j + ∑ j : Fin p, A i j * (x.ofLp j - θ j) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (WithLp.toLp 2 (leastSquaresGrad m A b θ))) (x - WithLp.toLp 2 θ) =
        (2 / (m : ℝ)) * dotProduct r (A *ᵥ d) := by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, leastSquaresGrad_def]
      simp only [WithLp.ofLp_sub, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm d (Aᵀ *ᵥ r), Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    rw [leastSquaresObj_eq_norm_sq, leastSquaresObj_eq_norm_sq, hsplit, hdual,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [Pi.add_apply, dotProduct]
    have hsum_sq : ∑ i : Fin m, (r i + (A *ᵥ d) i) ^ 2 =
        ∑ i : Fin m, r i ^ 2 + 2 * ∑ i : Fin m, r i * (A *ᵥ d) i + ∑ i : Fin m, (A *ᵥ d) i ^ 2 := by
      simp_rw [fun i : Fin m ↦ (by ring : (r i + (A *ᵥ d) i) ^ 2 =
        r i ^ 2 + 2 * (r i * (A *ᵥ d) i) + (A *ᵥ d) i ^ 2)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_sq]; ring
  rw [hrem, Asymptotics.isLittleO_iff]; intro c hc
  let C : ℝ := (1 / (m : ℝ)) * ‖A‖ ^ 2
  have hquad : ∀ x : EuclideanSpace ℝ (Fin p),
      (1 / (m : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ (x.ofLp - θ))‖ ^ 2 ≤
        C * ‖x - WithLp.toLp 2 θ‖ ^ 2 := fun x ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec _) 2)
      (by positivity)).trans_eq (by dsimp [C]; ring)
  rcases (by positivity : 0 ≤ C).eq_or_lt with hC0 | hC_pos
  · filter_upwards with x
    have hzero : (1 / (m : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ (x.ofLp - θ))‖ ^ 2 = 0 :=
      le_antisymm (by simpa [← hC0] using hquad x) (by positivity)
    rw [hzero, norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)
  · filter_upwards [Metric.ball_mem_nhds (WithLp.toLp 2 θ) (div_pos hc hC_pos)] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx; rw [Real.norm_of_nonneg (by positivity)]
    exact (hquad x).trans ((by ring : C * ‖x - WithLp.toLp 2 θ‖ ^ 2 =
      (C * ‖x - WithLp.toLp 2 θ‖) * ‖x - WithLp.toLp 2 θ‖).trans_le
      (mul_le_mul_of_nonneg_right ((lt_div_iff₀' hC_pos).mp hx).le (norm_nonneg _)))

/-- Gradient descent sequence `θ_{t + 1} = θ_t - η • leastSquaresGrad m A b θ_t`. -/
noncomputable def leastSquaresGD (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (η : ℝ) (θ₀ : Fin p → ℝ) : ℕ → (Fin p → ℝ)
  | 0 => θ₀
  | t + 1 => leastSquaresGD m A b η θ₀ t - η • leastSquaresGrad m A b (leastSquaresGD m A b η θ₀ t)

/-- Base iterate `leastSquaresGD m A b η θ₀ 0 = θ₀`. -/
@[simp, grind =]
theorem leastSquaresGD_zero (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ)
    (η : ℝ) (θ₀ : Fin p → ℝ) : leastSquaresGD m A b η θ₀ 0 = θ₀ := rfl

/-- Inductive step `leastSquaresGD m A b η θ₀ (t + 1) = θ_t - η • leastSquaresGrad m A b θ_t`. -/
@[simp, grind =]
theorem leastSquaresGD_succ (m : ℕ) {p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ)
    (η : ℝ) (θ₀ : Fin p → ℝ) (t : ℕ) :
    leastSquaresGD m A b η θ₀ (t + 1) =
      leastSquaresGD m A b η θ₀ t - η • leastSquaresGrad m A b (leastSquaresGD m A b η θ₀ t) := rfl

private lemma transpose_mul_self_isSymm {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    (Aᵀ * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma posDef_transpose_mul_self_lambdaMin_pos {m p : ℕ} (hp : 1 ≤ p)
    {A : Matrix (Fin m) (Fin p) ℝ} (hPosDef : (Aᵀ * A).PosDef) : 0 < (Aᵀ * A).lambdaMin := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := hPosDef.isHermitian.exists_eigenvalues_eq_lambdaMin
  rw [← hi]; exact hPosDef.eigenvalues_pos i

/-- Existence and uniqueness of the normal-equation solution `Aᵀ *ᵥ (A *ᵥ θHat) = Aᵀ *ᵥ b`
when `Aᵀ * A` is positive definite. -/
theorem existsUnique_leastSquares_normalEq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hPosDef : (Aᵀ * A).PosDef) (b : Fin m → ℝ) :
    ∃! θHat : Fin p → ℝ, Aᵀ *ᵥ (A *ᵥ θHat) = Aᵀ *ᵥ b := by
  let hinv := hPosDef.isUnit.invertible; refine ⟨(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b), ?_, ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) Aᵀ A,
      Matrix.mulVec_mulVec (Aᵀ *ᵥ b) (Aᵀ * A) (Aᵀ * A)⁻¹,
      Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  · intro θ hθ; rw [← Matrix.one_mulVec θ, ← Matrix.inv_mul_of_invertible (Aᵀ * A),
      ← Matrix.mulVec_mulVec, (Matrix.mulVec_mulVec θ Aᵀ A).symm.trans hθ]

private lemma norm_toLp_sub_mulVec_le_of_step {p : ℕ} (hp : 1 ≤ p)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsSymm) {lamMin α : ℝ} (hlamMin : lamMin ≤ G.lambdaMin)
    (hα_pos : 0 < α) (hα_le : α * G.lambdaMax ≤ 1) (v : Fin p → ℝ) :
    ‖WithLp.toLp 2 (v - α • (G *ᵥ v))‖ ≤ (1 - α * lamMin) * ‖WithLp.toLp 2 v‖ := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩; let M : Matrix (Fin p) (Fin p) ℝ := 1 - α • G
  have hMv : v - α • (G *ᵥ v) = M *ᵥ v := by
    simp [M, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hM_symm : M.IsSymm := Matrix.isSymm_one.sub (hG.smul α)
  have hlamMax_ge : lamMin ≤ G.lambdaMax := hlamMin.trans hG.lambdaMin_le_lambdaMax
  have hG_lo : (G - lamMin • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    Matrix.le_iff.mp ((hG.le_lambdaMin_iff_smul_one_le lamMin).mp hlamMin)
  have hG_hi : (G.lambdaMax • (1 : Matrix (Fin p) (Fin p) ℝ) - G).PosSemidef :=
    Matrix.le_iff.mp ((hG.lambdaMax_le_iff_le_smul_one G.lambdaMax).mp le_rfl)
  have hM_le : M.lambdaMax ≤ 1 - α * lamMin := by
    rw [hM_symm.lambdaMax_le_iff_le_smul_one, Matrix.le_iff,
      show (1 - α * lamMin) • (1 : Matrix (Fin p) (Fin p) ℝ) - M =
        α • (G - lamMin • (1 : Matrix (Fin p) (Fin p) ℝ)) by dsimp [M]; module]
    exact hG_lo.smul hα_pos.le
  have hnegM_le : (-M).lambdaMax ≤ 1 - α * lamMin := by
    rw [hM_symm.neg.lambdaMax_le_iff_le_smul_one, Matrix.le_iff,
      show (1 - α * lamMin) • (1 : Matrix (Fin p) (Fin p) ℝ) - -M =
        (2 - α * (G.lambdaMax + lamMin)) • (1 : Matrix (Fin p) (Fin p) ℝ) +
          α • (G.lambdaMax • (1 : Matrix (Fin p) (Fin p) ℝ) - G) by dsimp [M]; module]
    exact (Matrix.PosSemidef.one.smul (by nlinarith)).add (hG_hi.smul hα_pos.le)
  rw [hMv]; exact (M.l2_opNorm_mulVec (WithLp.toLp 2 v)).trans (mul_le_mul_of_nonneg_right
    ((hM_symm.norm_le_iff_lambdaMax_le (1 - α * lamMin)).mpr ⟨hM_le, hnegM_le⟩) (norm_nonneg _))

private lemma leastSquaresGD_norm_sub_le_of_le_lambdaMin {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ) (θ₀ θHat : Fin p → ℝ)
    (hSol : Aᵀ *ᵥ (A *ᵥ θHat) = Aᵀ *ᵥ b)
    {lamMin : ℝ} (hlamMin_pos : 0 < lamMin) (hlamMin : lamMin ≤ (Aᵀ * A).lambdaMin)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ (m : ℝ) / (2 * (Aᵀ * A).lambdaMax)) (t : ℕ) :
    ‖WithLp.toLp 2 (leastSquaresGD m A b η θ₀ t - θHat)‖ ≤
        (1 - 2 * η * lamMin / (m : ℝ)) ^ t * ‖WithLp.toLp 2 (θ₀ - θHat)‖ ∧
      (1 - 2 * η * lamMin / (m : ℝ)) ^ t * ‖WithLp.toLp 2 (θ₀ - θHat)‖ ≤
        Real.exp (-(2 * η * lamMin / (m : ℝ)) * (t : ℝ)) * ‖WithLp.toLp 2 (θ₀ - θHat)‖ := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hSymm := transpose_mul_self_isSymm A
  have hlamMax_pos : 0 < (Aᵀ * A).lambdaMax :=
    hlamMin_pos.trans_le (hlamMin.trans hSymm.lambdaMin_le_lambdaMax)
  let α : ℝ := 2 * η / (m : ℝ); have hα_pos : 0 < α := by positivity
  have hα_le : α * (Aᵀ * A).lambdaMax ≤ 1 := by
    have h1 : η * (2 * (Aᵀ * A).lambdaMax) ≤ (m : ℝ) := (le_div_iff₀ (by positivity)).mp hη_le
    dsimp [α]; rw [div_mul_eq_mul_div, div_le_one hm_pos]; linarith
  let γ : ℝ := 2 * η * lamMin / (m : ℝ); have hαγ : α * lamMin = γ := by dsimp [α, γ]; ring
  let Δ : ℕ → ℝ := fun j ↦ ‖WithLp.toLp 2 (leastSquaresGD m A b η θ₀ j - θHat)‖
  have hstep : ∀ j ≥ 0, γ * Δ j ≤ Δ j - Δ (j + 1) := fun j _ ↦ by
    have herr : leastSquaresGD m A b η θ₀ (j + 1) - θHat =
        (leastSquaresGD m A b η θ₀ j - θHat) -
          α • ((Aᵀ * A) *ᵥ (leastSquaresGD m A b η θ₀ j - θHat)) := by
      rw [leastSquaresGD_succ, leastSquaresGrad_def]
      have hgrad : Aᵀ *ᵥ (A *ᵥ leastSquaresGD m A b η θ₀ j - b) =
          (Aᵀ * A) *ᵥ (leastSquaresGD m A b η θ₀ j - θHat) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← hSol,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hgrad, smul_smul, show η * (2 / (m : ℝ)) = α by dsimp [α]; ring]; abel
    have hcontr : Δ (j + 1) ≤ (1 - γ) * Δ j := by
      change ‖WithLp.toLp 2 (leastSquaresGD m A b η θ₀ (j + 1) - θHat)‖ ≤
        (1 - γ) * ‖WithLp.toLp 2 (leastSquaresGD m A b η θ₀ j - θHat)‖
      rw [herr, ← hαγ]; exact norm_toLp_sub_mulVec_le_of_step hp hSymm hlamMin hα_pos hα_le _
    linarith
  have hpow : Δ t ≤ (1 - γ) ^ t * Δ 0 := by
    simpa only [Nat.sub_zero] using
      Optimization.linear_descent_le_pow (k₀ := 0) (fun j _ ↦ norm_nonneg _) hstep (Nat.zero_le t)
  have hγ_le_one : γ ≤ 1 := hαγ ▸
    (mul_le_mul_of_nonneg_left (hlamMin.trans hSymm.lambdaMin_le_lambdaMax) hα_pos.le).trans hα_le
  have hexp : (1 - γ) ^ t * Δ 0 ≤ Real.exp (-γ * (t : ℝ)) * Δ 0 := by
    rw [mul_comm (-γ) (t : ℝ), Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-γ)]) t) (norm_nonneg _)
  exact ⟨hpow, hexp⟩

/-- **Quadratic least-squares gradient descent contraction (`boyd2004convex`, `PosDef`)**. -/
theorem leastSquaresGD_norm_sub_le {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (A : Matrix (Fin m) (Fin p) ℝ) (hPosDef : (Aᵀ * A).PosDef)
    (b : Fin m → ℝ) (θ₀ θHat : Fin p → ℝ) (hSol : Aᵀ *ᵥ (A *ᵥ θHat) = Aᵀ *ᵥ b)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ (m : ℝ) / (2 * (Aᵀ * A).lambdaMax)) (t : ℕ) :
    ‖WithLp.toLp 2 (leastSquaresGD m A b η θ₀ t - θHat)‖ ≤
        (1 - 2 * η * (Aᵀ * A).lambdaMin / (m : ℝ)) ^ t * ‖WithLp.toLp 2 (θ₀ - θHat)‖ ∧
      (1 - 2 * η * (Aᵀ * A).lambdaMin / (m : ℝ)) ^ t * ‖WithLp.toLp 2 (θ₀ - θHat)‖ ≤
        Real.exp (-(2 * η * (Aᵀ * A).lambdaMin / (m : ℝ)) * (t : ℝ)) *
          ‖WithLp.toLp 2 (θ₀ - θHat)‖ :=
  leastSquaresGD_norm_sub_le_of_le_lambdaMin hm hp A b θ₀ θHat hSol
    (posDef_transpose_mul_self_lambdaMin_pos hp hPosDef) le_rfl hη_pos hη_le t

private lemma leastSquaresGD_norm_sub_le_optimal_of_le_lambdaMin {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ) (θ₀ θHat : Fin p → ℝ)
    (hSol : Aᵀ *ᵥ (A *ᵥ θHat) = Aᵀ *ᵥ b)
    {lamMin : ℝ} (hlamMin_pos : 0 < lamMin) (hlamMin : lamMin ≤ (Aᵀ * A).lambdaMin) (t : ℕ) :
    let η : ℝ := (m : ℝ) / (2 * (Aᵀ * A).lambdaMax)
    let κSq : ℝ := (Aᵀ * A).lambdaMax / lamMin
    ‖WithLp.toLp 2 (leastSquaresGD m A b η θ₀ t - θHat)‖ ≤
        (1 - 1 / κSq) ^ t * ‖WithLp.toLp 2 (θ₀ - θHat)‖ ∧
      (1 - 1 / κSq) ^ t * ‖WithLp.toLp 2 (θ₀ - θHat)‖ ≤
        Real.exp (-(t : ℝ) / κSq) * ‖WithLp.toLp 2 (θ₀ - θHat)‖ := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlamMax_pos : 0 < (Aᵀ * A).lambdaMax :=
    hlamMin_pos.trans_le (hlamMin.trans (transpose_mul_self_isSymm A).lambdaMin_le_lambdaMax)
  let η : ℝ := (m : ℝ) / (2 * (Aᵀ * A).lambdaMax); have hη_pos : 0 < η := by positivity
  have hbase := leastSquaresGD_norm_sub_le_of_le_lambdaMin hm hp A b θ₀ θHat hSol
    hlamMin_pos hlamMin hη_pos le_rfl t
  have hrate : 2 * η * lamMin / (m : ℝ) = 1 / ((Aᵀ * A).lambdaMax / lamMin) := by
    dsimp [η]; field_simp
  have hexp_arg : -(1 / ((Aᵀ * A).lambdaMax / lamMin)) * (t : ℝ) =
      -(t : ℝ) / ((Aᵀ * A).lambdaMax / lamMin) := by ring
  rw [hrate, hexp_arg] at hbase; exact hbase

/-- **Optimal step-size least-squares GD convergence (`PosDef`)**. -/
theorem leastSquaresGD_norm_sub_le_optimal {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (A : Matrix (Fin m) (Fin p) ℝ) (hPosDef : (Aᵀ * A).PosDef)
    (b : Fin m → ℝ) (θ₀ θHat : Fin p → ℝ)
    (hSol : Aᵀ *ᵥ (A *ᵥ θHat) = Aᵀ *ᵥ b) (t : ℕ) :
    let η : ℝ := (m : ℝ) / (2 * (Aᵀ * A).lambdaMax)
    let κSq : ℝ := (Aᵀ * A).lambdaMax / (Aᵀ * A).lambdaMin
    ‖WithLp.toLp 2 (leastSquaresGD m A b η θ₀ t - θHat)‖ ≤
        (1 - 1 / κSq) ^ t * ‖WithLp.toLp 2 (θ₀ - θHat)‖ ∧
      (1 - 1 / κSq) ^ t * ‖WithLp.toLp 2 (θ₀ - θHat)‖ ≤
        Real.exp (-(t : ℝ) / κSq) * ‖WithLp.toLp 2 (θ₀ - θHat)‖ :=
  leastSquaresGD_norm_sub_le_optimal_of_le_lambdaMin hm hp A b θ₀ θHat hSol
    (posDef_transpose_mul_self_lambdaMin_pos hp hPosDef) le_rfl t

end LeastSquaresGD

end

end Papers.arxiv_2506_23024
