module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "Solution Theory of
   Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces", arXiv:2503.18656,
   https://arxiv.org/abs/2503.18656. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18656.BarronCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cosine Two-Layer Neural Networks, Sobolev `H^k(K)` Norms, and Barron Approximation

This module formalizes cosine-activated two-layer neural networks, Sobolev `H^k(K)` norms on
compact subsets `K ⊂ ℝᵈ`, and Proposition 3.1 (`prop:nn_apprx_spec_barron`) — together with its
vector-valued extension — from Ye Feng and Jianfeng Lu,
*Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
(`arXiv:2503.18656`).

All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_18656.cosineNet`, `Papers.arxiv_2503_18656.cosineNetVec`: scalar and
  vector-valued cosine-activated two-layer neural networks.
* `Papers.arxiv_2503_18656.contDiff_cosineNet`, `Papers.arxiv_2503_18656.contDiff_cosineNetVec`,
  `Papers.arxiv_2503_18656.iteratedFDeriv_cos_inner_add`: smoothness and exact multi-index
  derivatives of cosine neurons.
* `Papers.arxiv_2503_18656.sobolevNormSq`, `Papers.arxiv_2503_18656.sobolevNorm`,
  `Papers.arxiv_2503_18656.sobolevVecNormSq`, `Papers.arxiv_2503_18656.sobolevVecNorm`:
  scalar and vector-valued `H^k(K)` Sobolev norms with triangle inequalities and `C^k` bounds.
* `Papers.arxiv_2503_18656.prop_nn_apprx_spec_barron`,
  `Papers.arxiv_2503_18656.prop_nn_apprx_spec_barron_vec`: Proposition 3.1
  (`prop:nn_apprx_spec_barron`) in scalar and vector-valued form.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

/-! ### Cosine Two-Layer Neural Networks -/

/-- Scalar cosine-activated two-layer neural network with `n` hidden neurons:
`f_n(x) = (1 / n) ∑_{j=1}^n a_j cos(⟨w_j, x⟩ + b_j)`. -/
def cosineNet {d : ℕ} (n : ℕ) (a : Fin n → ℝ) (w : Fin n → Euc d) (b : Fin n → ℝ)
    (x : Euc d) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, a j * Real.cos (⟪w j, x⟫ + b j)

/-- Definitional unfolding of `cosineNet`. -/
theorem cosineNet_def {d : ℕ} (n : ℕ) (a : Fin n → ℝ) (w : Fin n → Euc d) (b : Fin n → ℝ)
    (x : Euc d) :
    cosineNet n a w b x = (1 / (n : ℝ)) * ∑ j : Fin n, a j * Real.cos (⟪w j, x⟫ + b j) := by
  unfold cosineNet; rfl

/-- Vector-valued cosine-activated two-layer neural network with `n` hidden neurons and `m`
outputs: `(u_n(x))_q = (1 / n) ∑_{j=1}^n a_{j,q} cos(⟨w_j, x⟩ + b_j)`. -/
def cosineNetVec {d m : ℕ} (n : ℕ) (a : Fin n → Fin m → ℝ) (w : Fin n → Euc d) (b : Fin n → ℝ)
    (x : Euc d) (q : Fin m) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, a j q * Real.cos (⟪w j, x⟫ + b j)

/-- Definitional unfolding of `cosineNetVec`. -/
theorem cosineNetVec_def {d m : ℕ} (n : ℕ) (a : Fin n → Fin m → ℝ) (w : Fin n → Euc d)
    (b : Fin n → ℝ) (x : Euc d) (q : Fin m) :
    cosineNetVec n a w b x q =
      (1 / (n : ℝ)) * ∑ j : Fin n, a j q * Real.cos (⟪w j, x⟫ + b j) := by
  unfold cosineNetVec; rfl

/-- Each output component of `cosineNetVec` is a scalar `cosineNet`. -/
theorem cosineNetVec_eq_cosineNet {d m : ℕ} (n : ℕ) (a : Fin n → Fin m → ℝ) (w : Fin n → Euc d)
    (b : Fin n → ℝ) (x : Euc d) (q : Fin m) :
    cosineNetVec n a w b x q = cosineNet n (fun j ↦ a j q) w b x := by
  rw [cosineNetVec_def, cosineNet_def]

/-- A single cosine ridge neuron `x ↦ cos(⟨w, x⟩ + b)` is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_cos_inner_add {d : ℕ} (w : Euc d) (b : ℝ) :
    ContDiff ℝ ⊤ (fun x : Euc d ↦ Real.cos (⟪w, x⟫ + b)) :=
  Real.contDiff_cos.comp (((innerSL ℝ w).contDiff).add contDiff_const)

/-- Every scalar cosine two-layer neural network is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_cosineNet {d : ℕ} (n : ℕ) (a : Fin n → ℝ) (w : Fin n → Euc d) (b : Fin n → ℝ) :
    ContDiff ℝ ⊤ (cosineNet n a w b) := by
  have heq : cosineNet n a w b =
      fun x : Euc d ↦ (1 / (n : ℝ)) * ∑ j : Fin n, a j * Real.cos (⟪w j, x⟫ + b j) :=
    funext fun x ↦ cosineNet_def n a w b x
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_cos_inner_add (w j) (b j)))

/-- Every output component of a vector-valued cosine network is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_cosineNetVec {d m : ℕ} (n : ℕ) (a : Fin n → Fin m → ℝ) (w : Fin n → Euc d)
    (b : Fin n → ℝ) (q : Fin m) :
    ContDiff ℝ ⊤ (fun x : Euc d ↦ cosineNetVec n a w b x q) := by
  have heq : (fun x : Euc d ↦ cosineNetVec n a w b x q) = cosineNet n (fun j ↦ a j q) w b :=
    funext fun x ↦ cosineNetVec_eq_cosineNet n a w b x q
  rw [heq]
  exact contDiff_cosineNet n (fun j ↦ a j q) w b

/-- Exact multi-index partial derivative formula for a single cosine neuron `x ↦ cos(⟨w, x⟩ + b)`:
every `r`-th coordinate partial derivative is `(∏ j, w_{α j}) * cos(⟨w, x⟩ + b + r π / 2)`. -/
theorem iteratedFDeriv_cos_inner_add {d : ℕ} (w : Euc d) (b : ℝ) :
    ∀ {r : ℕ} (α : Fin r → Fin d) (x : Euc d),
      iteratedFDeriv ℝ r (fun y : Euc d ↦ Real.cos (⟪w, y⟫ + b)) x
        (fun j ↦ EuclideanSpace.single (α j) 1) =
      (∏ j : Fin r, w.ofLp (α j)) *
        Real.cos (⟪w, x⟫ + b + (r : ℝ) * (Real.pi / 2))
  | 0, _, x => by simp [iteratedFDeriv_zero_apply]
  | r + 1, α, x => by
      have hcd : ContDiff ℝ (r + 1 : ℕ) (fun y : Euc d ↦ Real.cos (⟪w, y⟫ + b)) :=
        (contDiff_cos_inner_add w b).of_le le_top
      have hdiff : DifferentiableAt ℝ
          (iteratedFDeriv ℝ r (fun y : Euc d ↦ Real.cos (⟪w, y⟫ + b))) x :=
        (hcd.differentiable_iteratedFDeriv (by norm_cast; exact Nat.lt_succ_self r)) x
      rw [hdiff.iteratedFDeriv_succ_apply_left']
      have htail : (fun y : Euc d ↦
          iteratedFDeriv ℝ r (fun z : Euc d ↦ Real.cos (⟪w, z⟫ + b)) y
            (Fin.tail fun j ↦ EuclideanSpace.single (α j) 1)) =
          fun y : Euc d ↦ (∏ j : Fin r, w.ofLp (α j.succ)) *
            Real.cos (⟪w, y⟫ + b + (r : ℝ) * (Real.pi / 2)) :=
        funext fun y ↦ iteratedFDeriv_cos_inner_add w b (Fin.tail α) y
      rw [htail]
      set θ : ℝ := b + (r : ℝ) * (Real.pi / 2)
      have hlin : HasFDerivAt (fun y : Euc d ↦ ⟪w, y⟫ + θ) (innerSL ℝ w) x :=
        (innerSL ℝ w).hasFDerivAt.add_const θ
      have hcos : HasFDerivAt (fun y : Euc d ↦ Real.cos (⟪w, y⟫ + θ))
          ((-Real.sin (⟪w, x⟫ + θ)) • innerSL ℝ w) x := by
        refine ((Real.hasDerivAt_cos (⟪w, x⟫ + θ)).hasFDerivAt.comp x hlin).congr_fderiv ?_
        ext v; simp [smul_eq_mul, mul_comm]
      have hmul := hcos.const_mul (∏ j : Fin r, w.ofLp (α j.succ))
      have hrew : (fun y : Euc d ↦ (∏ j : Fin r, w.ofLp (α j.succ)) *
            Real.cos (⟪w, y⟫ + b + (r : ℝ) * (Real.pi / 2))) =
          fun y : Euc d ↦ (∏ j : Fin r, w.ofLp (α j.succ)) * Real.cos (⟪w, y⟫ + θ) :=
        funext fun y ↦ by simp [θ, add_assoc]
      rw [hrew, hmul.fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      have hsingle : ⟪w, EuclideanSpace.single (α 0) (1 : ℝ)⟫ = w.ofLp (α 0) := by
        simp [EuclideanSpace.inner_single_right]
      rw [hsingle, ← Real.cos_add_pi_div_two (⟪w, x⟫ + θ), Fin.prod_univ_succ]
      have hang : ⟪w, x⟫ + θ + Real.pi / 2 =
          ⟪w, x⟫ + b + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
        dsimp only [θ]; push_cast; ring
      rw [hang]; ring

/-- Polar cosine integral representation of `BarronSpace.iterPartialDeriv` for `s ≥ 0`. -/
theorem BarronSpace.eval_iterPartialDeriv_cos {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {r : ℕ}
    (α : Fin r → Fin d) (u : BarronSpace d (s + r)) (x : Euc d) :
    (BarronSpace.iterPartialDeriv (s := s) α u).eval x =
      ∫ ξ : Euc d, ‖u.hat ξ‖ * (∏ j : Fin r, ξ.ofLp (α j)) *
        Real.cos (⟪ξ, x⟫ + Complex.arg (u.hat ξ) + (r : ℝ) * (Real.pi / 2)) := by
  rw [BarronSpace.eval_def]
  have hint := BarronSpace.integrable_exp_mul_hat hs (BarronSpace.iterPartialDeriv (s := s) α u) x
  have hre : (∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
        (BarronSpace.iterPartialDeriv (s := s) α u).hat ξ).re =
      ∫ ξ : Euc d, (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
        (BarronSpace.iterPartialDeriv (s := s) α u).hat ξ).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  refine integral_congr_ae ?_
  filter_upwards [BarronSpace.hat_iterPartialDeriv_ae (s := s) α u] with ξ hξ
  rw [hξ]
  have hprod : (∏ j : Fin r, (Complex.I * (ξ.ofLp (α j) : ℂ))) =
      Complex.I ^ r * ((∏ j : Fin r, ξ.ofLp (α j) : ℝ) : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hIpow : Complex.I ^ r = Complex.exp (((r : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hpolar : u.hat ξ =
      (‖u.hat ξ‖ : ℂ) * Complex.exp ((Complex.arg (u.hat ξ) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (u.hat ξ)).symm
  have hcomm : ⟪x, ξ⟫ = ⟪ξ, x⟫ := real_inner_comm ξ x
  have hexp : Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) *
        Complex.exp ((((r : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg (u.hat ξ) : ℂ) * Complex.I) =
      Complex.exp
        ((((⟪ξ, x⟫ + Complex.arg (u.hat ξ) + (r : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hval : Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
        ((∏ j : Fin r, (Complex.I * (ξ.ofLp (α j) : ℂ))) * u.hat ξ) =
      ((‖u.hat ξ‖ * (∏ j : Fin r, ξ.ofLp (α j)) : ℝ) : ℂ) *
        Complex.exp
          ((((⟪ξ, x⟫ + Complex.arg (u.hat ξ) + (r : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) *
            Complex.I) := by
    rw [hcomm, hprod, hIpow]
    conv_lhs => rw [hpolar]
    rw [← hexp]; push_cast; ring
  rw [hval, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Cosine integral formula for `iteratedFDeriv ℝ r f.eval` when `f ∈ 𝓑^k(ℝᵈ)` and `r ≤ k`. -/
theorem BarronSpace.iteratedFDeriv_eval_single_cos {d : ℕ} {k r : ℕ} (hr : r ≤ k)
    (α : Fin r → Fin d) (f : BarronSpace d (k : ℝ)) (x : Euc d) :
    iteratedFDeriv ℝ r f.eval x (fun j ↦ EuclideanSpace.single (α j) 1) =
      ∫ ξ : Euc d, ‖f.hat ξ‖ * (∏ j : Fin r, ξ.ofLp (α j)) *
        Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2)) := by
  have hle : (0 : ℝ) + (r : ℝ) ≤ (k : ℝ) := by rw [zero_add]; exact_mod_cast hr
  let f' : BarronSpace d ((0 : ℝ) + (r : ℕ)) := BarronSpace.embedCLM hle f
  have heq : f.eval = f'.eval :=
    funext fun y ↦ (BarronSpace.eval_embedCLM (Nat.cast_nonneg k) hle f y).symm
  rw [heq, BarronSpace.iteratedFDeriv_eval_single le_rfl α f' x,
    BarronSpace.eval_iterPartialDeriv_cos le_rfl α f' x]
  refine integral_congr_ae ?_
  filter_upwards [BarronSpace.hat_embedCLM_ae hle f] with ξ hξ
  rw [hξ]

/-! ### Sobolev `H^k(K)` Norm and Inner Product -/

/-- Squared scalar Sobolev `H^k(K)` norm:
`‖h‖_{H^k(K)}^2 = ∑_{r=0}^k ∑_{α : Fin r → Fin d} ∫_K (∂_α h(x))^2 dx`. -/
def sobolevNormSq {d : ℕ} (k : ℕ) (K : Set (Euc d)) (h : Euc d → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
    ∫ x in K, (iteratedFDeriv ℝ r h x (fun j ↦ EuclideanSpace.single (α j) 1)) ^ 2

/-- Definitional unfolding of `sobolevNormSq`. -/
theorem sobolevNormSq_def {d : ℕ} (k : ℕ) (K : Set (Euc d)) (h : Euc d → ℝ) :
    sobolevNormSq k K h =
      ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
        ∫ x in K, (iteratedFDeriv ℝ r h x (fun j ↦ EuclideanSpace.single (α j) 1)) ^ 2 := by
  unfold sobolevNormSq; rfl

/-- Scalar Sobolev `H^k(K)` norm `‖h‖_{H^k(K)} = √(sobolevNormSq k K h)`. -/
def sobolevNorm {d : ℕ} (k : ℕ) (K : Set (Euc d)) (h : Euc d → ℝ) : ℝ :=
  Real.sqrt (sobolevNormSq k K h)

/-- Definitional unfolding of `sobolevNorm`. -/
theorem sobolevNorm_def {d : ℕ} (k : ℕ) (K : Set (Euc d)) (h : Euc d → ℝ) :
    sobolevNorm k K h = Real.sqrt (sobolevNormSq k K h) := by
  unfold sobolevNorm; rfl

/-- Scalar Sobolev `H^k(K)` inner product. -/
def sobolevInner {d : ℕ} (k : ℕ) (K : Set (Euc d)) (g₁ g₂ : Euc d → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
    ∫ x in K, iteratedFDeriv ℝ r g₁ x (fun j ↦ EuclideanSpace.single (α j) 1) *
      iteratedFDeriv ℝ r g₂ x (fun j ↦ EuclideanSpace.single (α j) 1)

/-- Definitional unfolding of `sobolevInner`. -/
theorem sobolevInner_def {d : ℕ} (k : ℕ) (K : Set (Euc d)) (g₁ g₂ : Euc d → ℝ) :
    sobolevInner k K g₁ g₂ =
      ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
        ∫ x in K, iteratedFDeriv ℝ r g₁ x (fun j ↦ EuclideanSpace.single (α j) 1) *
          iteratedFDeriv ℝ r g₂ x (fun j ↦ EuclideanSpace.single (α j) 1) := by
  unfold sobolevInner; rfl

/-- Squared vector-valued Sobolev `H^k(K)` norm `‖u‖_{H^k(K)}^2 = ∑_q ‖u_q‖_{H^k(K)}^2`. -/
def sobolevVecNormSq {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u : Euc d → Fin m → ℝ) : ℝ :=
  ∑ q : Fin m, sobolevNormSq k K (fun x ↦ u x q)

/-- Definitional unfolding of `sobolevVecNormSq`. -/
theorem sobolevVecNormSq_def {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u : Euc d → Fin m → ℝ) :
    sobolevVecNormSq k K u = ∑ q : Fin m, sobolevNormSq k K (fun x ↦ u x q) := by
  unfold sobolevVecNormSq; rfl

/-- Vector-valued Sobolev `H^k(K)` norm `‖u‖_{H^k(K)} = √(sobolevVecNormSq k K u)`. -/
def sobolevVecNorm {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u : Euc d → Fin m → ℝ) : ℝ :=
  Real.sqrt (sobolevVecNormSq k K u)

/-- Definitional unfolding of `sobolevVecNorm`. -/
theorem sobolevVecNorm_def {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u : Euc d → Fin m → ℝ) :
    sobolevVecNorm k K u = Real.sqrt (sobolevVecNormSq k K u) := by
  unfold sobolevVecNorm; rfl

/-- Vector-valued Sobolev `H^k(K)` inner product. -/
def sobolevVecInner {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u v : Euc d → Fin m → ℝ) : ℝ :=
  ∑ q : Fin m, sobolevInner k K (fun x ↦ u x q) (fun x ↦ v x q)

/-- Definitional unfolding of `sobolevVecInner`. -/
theorem sobolevVecInner_def {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u v : Euc d → Fin m → ℝ) :
    sobolevVecInner k K u v = ∑ q : Fin m, sobolevInner k K (fun x ↦ u x q) (fun x ↦ v x q) := by
  unfold sobolevVecInner; rfl

/-- Nonnegativity of `sobolevNormSq`. -/
theorem sobolevNormSq_nonneg {d : ℕ} (k : ℕ) (K : Set (Euc d)) (h : Euc d → ℝ) :
    0 ≤ sobolevNormSq k K h :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `sobolevNorm`. -/
theorem sobolevNorm_nonneg {d : ℕ} (k : ℕ) (K : Set (Euc d)) (h : Euc d → ℝ) :
    0 ≤ sobolevNorm k K h := Real.sqrt_nonneg _

/-- Nonnegativity of `sobolevVecNormSq`. -/
theorem sobolevVecNormSq_nonneg {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u : Euc d → Fin m → ℝ) :
    0 ≤ sobolevVecNormSq k K u :=
  Finset.sum_nonneg fun _ _ ↦ sobolevNormSq_nonneg k K _

/-- Nonnegativity of `sobolevVecNorm`. -/
theorem sobolevVecNorm_nonneg {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u : Euc d → Fin m → ℝ) :
    0 ≤ sobolevVecNorm k K u := Real.sqrt_nonneg _

@[simp]
theorem sobolevNormSq_zero {d : ℕ} (k : ℕ) (K : Set (Euc d)) :
    sobolevNormSq k K (fun _ : Euc d ↦ (0 : ℝ)) = 0 := by simp [sobolevNormSq_def]

@[simp]
theorem sobolevNorm_zero {d : ℕ} (k : ℕ) (K : Set (Euc d)) :
    sobolevNorm k K (fun _ : Euc d ↦ (0 : ℝ)) = 0 := by simp [sobolevNorm_def]

@[simp]
theorem sobolevVecNormSq_zero {d m : ℕ} (k : ℕ) (K : Set (Euc d)) :
    sobolevVecNormSq k K (fun (_ : Euc d) (_ : Fin m) ↦ (0 : ℝ)) = 0 := by
  simp [sobolevVecNormSq_def]

@[simp]
theorem sobolevVecNorm_zero {d m : ℕ} (k : ℕ) (K : Set (Euc d)) :
    sobolevVecNorm k K (fun (_ : Euc d) (_ : Fin m) ↦ (0 : ℝ)) = 0 := by
  simp [sobolevVecNorm_def]

@[simp]
theorem sobolevInner_zero_right {d : ℕ} (k : ℕ) (K : Set (Euc d)) (g : Euc d → ℝ) :
    sobolevInner k K g (fun _ : Euc d ↦ (0 : ℝ)) = 0 := by simp [sobolevInner_def]

/-- `sobolevInner g g = sobolevNormSq g`. -/
theorem sobolevInner_self {d : ℕ} (k : ℕ) (K : Set (Euc d)) (g : Euc d → ℝ) :
    sobolevInner k K g g = sobolevNormSq k K g := by
  rw [sobolevInner_def, sobolevNormSq_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Symmetry of `sobolevInner`. -/
theorem sobolevInner_comm {d : ℕ} (k : ℕ) (K : Set (Euc d)) (g₁ g₂ : Euc d → ℝ) :
    sobolevInner k K g₁ g₂ = sobolevInner k K g₂ g₁ := by
  rw [sobolevInner_def, sobolevInner_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private abbrev basisVec {d r : ℕ} (α : Fin r → Fin d) : Fin r → Euc d :=
  fun j ↦ EuclideanSpace.single (α j) 1

private theorem continuous_iteratedFDeriv_single {d : ℕ} {k r : ℕ} (hr : r ≤ k)
    (α : Fin r → Fin d) {h : Euc d → ℝ} (hh : ContDiff ℝ k h) :
    Continuous (fun x : Euc d ↦ iteratedFDeriv ℝ r h x (basisVec α)) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ Euc d) ℝ (basisVec α)).continuous.comp
    (hh.continuous_iteratedFDeriv (by exact_mod_cast hr))

/-- Quadratic expansion of `sobolevNormSq` for `C^k` functions on compact `K`. -/
theorem sobolevNormSq_add {d : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {g₁ g₂ : Euc d → ℝ} (h₁ : ContDiff ℝ k g₁) (h₂ : ContDiff ℝ k g₂) :
    sobolevNormSq k K (fun x ↦ g₁ x + g₂ x) =
      sobolevNormSq k K g₁ + 2 * sobolevInner k K g₁ g₂ + sobolevNormSq k K g₂ := by
  rw [sobolevNormSq_def, sobolevNormSq_def, sobolevInner_def, sobolevNormSq_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  let d₁ : Euc d → ℝ := fun x ↦ iteratedFDeriv ℝ r g₁ x (basisVec α)
  let d₂ : Euc d → ℝ := fun x ↦ iteratedFDeriv ℝ r g₂ x (basisVec α)
  have hc1 : Continuous d₁ := continuous_iteratedFDeriv_single hrk α h₁
  have hc2 : Continuous d₂ := continuous_iteratedFDeriv_single hrk α h₂
  have hi1 : IntegrableOn (fun x ↦ d₁ x ^ 2) K := (hc1.pow 2).continuousOn.integrableOn_compact hK
  have hi12 : IntegrableOn (fun x ↦ 2 * (d₁ x * d₂ x)) K :=
    (continuous_const.mul (hc1.mul hc2)).continuousOn.integrableOn_compact hK
  have hi2 : IntegrableOn (fun x ↦ d₂ x ^ 2) K := (hc2.pow 2).continuousOn.integrableOn_compact hK
  have hi112 : IntegrableOn (fun x ↦ d₁ x ^ 2 + 2 * (d₁ x * d₂ x)) K := hi1.add hi12
  have hpt : (fun x : Euc d ↦ (iteratedFDeriv ℝ r (fun y ↦ g₁ y + g₂ y) x (basisVec α)) ^ 2) =
      fun x : Euc d ↦ (d₁ x ^ 2 + 2 * (d₁ x * d₂ x)) + d₂ x ^ 2 := funext fun x ↦ by
    have hadd := iteratedFDeriv_add_apply (f := g₁) (g := g₂)
      ((h₁.of_le (by exact_mod_cast hrk)).contDiffAt (x := x))
      ((h₂.of_le (by exact_mod_cast hrk)).contDiffAt (x := x))
    change (iteratedFDeriv ℝ r (g₁ + g₂) x (basisVec α)) ^ 2 = _
    rw [hadd, add_apply]; dsimp only [d₁, d₂]; ring
  change (∫ x in K, (iteratedFDeriv ℝ r (fun y ↦ g₁ y + g₂ y) x (basisVec α)) ^ 2) =
    (∫ x in K, d₁ x ^ 2) + 2 * (∫ x in K, d₁ x * d₂ x) + ∫ x in K, d₂ x ^ 2
  rw [hpt, integral_add hi112 hi2, integral_add hi1 hi12, integral_const_mul]

/-- Scaling law for `sobolevNormSq`. -/
theorem sobolevNormSq_smul {d : ℕ} {k : ℕ} {K : Set (Euc d)} (c : ℝ)
    {g : Euc d → ℝ} (hg : ContDiff ℝ k g) :
    sobolevNormSq k K (fun x ↦ c * g x) = c ^ 2 * sobolevNormSq k K g := by
  rw [sobolevNormSq_def, sobolevNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsm : iteratedFDeriv ℝ r (fun y ↦ c • g y) x = c • iteratedFDeriv ℝ r g x :=
    iteratedFDeriv_const_smul_apply' ((hg.of_le (by exact_mod_cast hrk)).contDiffAt)
  simp_rw [← smul_eq_mul (a := c)]
  rw [hsm, smul_apply, smul_eq_mul]; ring

/-- Negation invariance of `sobolevNormSq`. -/
theorem sobolevNormSq_neg {d : ℕ} (k : ℕ) (K : Set (Euc d)) (g : Euc d → ℝ) :
    sobolevNormSq k K (fun x ↦ -g x) = sobolevNormSq k K g := by
  rw [sobolevNormSq_def, sobolevNormSq_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hneg : iteratedFDeriv ℝ r (fun y ↦ -g y) x = -iteratedFDeriv ℝ r g x :=
    iteratedFDeriv_neg_apply
  rw [hneg, neg_apply, neg_sq]

/-- Scalar linearity of `sobolevInner` in its second argument. -/
theorem sobolevInner_smul_right {d : ℕ} {k : ℕ} {K : Set (Euc d)} (c : ℝ)
    (g₁ : Euc d → ℝ) {g₂ : Euc d → ℝ} (h₂ : ContDiff ℝ k g₂) :
    sobolevInner k K g₁ (fun x ↦ c * g₂ x) = c * sobolevInner k K g₁ g₂ := by
  rw [sobolevInner_def, sobolevInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsm : iteratedFDeriv ℝ r (fun y ↦ c • g₂ y) x = c • iteratedFDeriv ℝ r g₂ x :=
    iteratedFDeriv_const_smul_apply' ((h₂.of_le (by exact_mod_cast hrk)).contDiffAt)
  simp_rw [← smul_eq_mul (a := c)]
  rw [hsm, smul_apply, smul_eq_mul]; ring

/-- Subtraction in the second argument of `sobolevInner`. -/
theorem sobolevInner_sub_right {d : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {g₁ g₂ g₃ : Euc d → ℝ} (h₁ : ContDiff ℝ k g₁) (h₂ : ContDiff ℝ k g₂) (h₃ : ContDiff ℝ k g₃) :
    sobolevInner k K g₁ (fun x ↦ g₂ x - g₃ x) =
      sobolevInner k K g₁ g₂ - sobolevInner k K g₁ g₃ := by
  rw [sobolevInner_def, sobolevInner_def, sobolevInner_def]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  let d₁ : Euc d → ℝ := fun x ↦ iteratedFDeriv ℝ r g₁ x (basisVec α)
  let d₂ : Euc d → ℝ := fun x ↦ iteratedFDeriv ℝ r g₂ x (basisVec α)
  let d₃ : Euc d → ℝ := fun x ↦ iteratedFDeriv ℝ r g₃ x (basisVec α)
  have hi12 : IntegrableOn (fun x ↦ d₁ x * d₂ x) K :=
    ((continuous_iteratedFDeriv_single hrk α h₁).mul
      (continuous_iteratedFDeriv_single hrk α h₂)).continuousOn.integrableOn_compact hK
  have hi13 : IntegrableOn (fun x ↦ d₁ x * d₃ x) K :=
    ((continuous_iteratedFDeriv_single hrk α h₁).mul
      (continuous_iteratedFDeriv_single hrk α h₃)).continuousOn.integrableOn_compact hK
  change (∫ x in K, d₁ x * iteratedFDeriv ℝ r (fun y ↦ g₂ y - g₃ y) x (basisVec α)) =
    (∫ x in K, d₁ x * d₂ x) - ∫ x in K, d₁ x * d₃ x
  rw [← integral_sub hi12 hi13]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsub := iteratedFDeriv_sub_apply (f := g₂) (g := g₃)
    ((h₂.of_le (by exact_mod_cast hrk)).contDiffAt (x := x))
    ((h₃.of_le (by exact_mod_cast hrk)).contDiffAt (x := x))
  change d₁ x * iteratedFDeriv ℝ r (g₂ - g₃) x (basisVec α) = _
  rw [hsub, sub_apply]; dsimp only [d₁, d₂, d₃]; ring

/-- Quadratic expansion of `sobolevNormSq` for differences. -/
theorem sobolevNormSq_sub {d : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {g₁ g₂ : Euc d → ℝ} (h₁ : ContDiff ℝ k g₁) (h₂ : ContDiff ℝ k g₂) :
    sobolevNormSq k K (fun x ↦ g₁ x - g₂ x) =
      sobolevNormSq k K g₁ - 2 * sobolevInner k K g₁ g₂ + sobolevNormSq k K g₂ := by
  have heq : (fun x : Euc d ↦ g₁ x - g₂ x) = fun x ↦ g₁ x + (-1 : ℝ) * g₂ x :=
    funext fun _ ↦ by ring
  rw [heq, sobolevNormSq_add hK h₁ (contDiff_const.mul h₂),
    sobolevInner_smul_right (-1) g₁ h₂, sobolevNormSq_smul (-1) h₂]; ring

/-- Elementary Cauchy-Schwarz / Minkowski inequality from a nonnegative quadratic form. -/
private theorem sqrt_add_le_of_quad {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) :
    Real.sqrt (a + 2 * b + c) ≤ Real.sqrt a + Real.sqrt c := by
  have hsq : b ^ 2 ≤ a * c := by
    by_cases hc0 : c = 0
    · subst hc0
      have hb0 : b = 0 := by
        by_contra hb
        have hlt := hquad (-(a + 1) / (2 * b))
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
        have heval : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
          field_simp [h2b]; ring
        linarith
      simp [hb0]
    · have hmul := mul_nonneg hc (hquad (-b / c))
      have heval : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
        field_simp [hc0]; ring
      linarith
  have hcs : b ≤ Real.sqrt a * Real.sqrt c := by
    calc b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha c
  have hle : a + 2 * b + c ≤ (Real.sqrt a + Real.sqrt c) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hc]; linarith
  calc Real.sqrt (a + 2 * b + c) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt c) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt a + Real.sqrt c :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Triangle inequality for the scalar Sobolev `H^k(K)` norm on `C^k` functions. -/
theorem sobolevNorm_add_le {d : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {g₁ g₂ : Euc d → ℝ} (h₁ : ContDiff ℝ k g₁) (h₂ : ContDiff ℝ k g₂) :
    sobolevNorm k K (fun x ↦ g₁ x + g₂ x) ≤ sobolevNorm k K g₁ + sobolevNorm k K g₂ := by
  simp only [sobolevNorm_def, sobolevNormSq_add hK h₁ h₂]
  refine sqrt_add_le_of_quad (sobolevNormSq_nonneg k K g₁) (sobolevNormSq_nonneg k K g₂) fun t ↦ ?_
  have hq := sobolevNormSq_nonneg k K (fun x ↦ g₁ x + t * g₂ x)
  rw [sobolevNormSq_add hK h₁ (contDiff_const.mul h₂),
    sobolevInner_smul_right t g₁ h₂, sobolevNormSq_smul t h₂] at hq
  linarith

/-- Triangle inequality for differences in the scalar Sobolev `H^k(K)` norm. -/
theorem sobolevNorm_sub_le {d : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {g₁ g₂ : Euc d → ℝ} (h₁ : ContDiff ℝ k g₁) (h₂ : ContDiff ℝ k g₂) :
    sobolevNorm k K (fun x ↦ g₁ x - g₂ x) ≤ sobolevNorm k K g₁ + sobolevNorm k K g₂ := by
  have heq : (fun x : Euc d ↦ g₁ x - g₂ x) = fun x ↦ g₁ x + (-g₂ x) := funext fun _ ↦ by ring
  rw [heq]
  calc sobolevNorm k K (fun x ↦ g₁ x + (-g₂ x))
      ≤ sobolevNorm k K g₁ + sobolevNorm k K (fun x ↦ -g₂ x) :=
        sobolevNorm_add_le hK h₁ h₂.neg
    _ = sobolevNorm k K g₁ + sobolevNorm k K g₂ := by
        simp only [sobolevNorm_def, sobolevNormSq_neg]

/-- Quadratic expansion of `sobolevVecNormSq` for sums. -/
theorem sobolevVecNormSq_add {d m : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {u v : Euc d → Fin m → ℝ} (hu : ∀ q, ContDiff ℝ k (fun x ↦ u x q))
    (hv : ∀ q, ContDiff ℝ k (fun x ↦ v x q)) :
    sobolevVecNormSq k K (fun x q ↦ u x q + v x q) =
      sobolevVecNormSq k K u + 2 * sobolevVecInner k K u v + sobolevVecNormSq k K v := by
  rw [sobolevVecNormSq_def, sobolevVecNormSq_def, sobolevVecInner_def, sobolevVecNormSq_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ sobolevNormSq_add hK (hu q) (hv q)

/-- Quadratic expansion of `sobolevVecNormSq` for differences. -/
theorem sobolevVecNormSq_sub {d m : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {u v : Euc d → Fin m → ℝ} (hu : ∀ q, ContDiff ℝ k (fun x ↦ u x q))
    (hv : ∀ q, ContDiff ℝ k (fun x ↦ v x q)) :
    sobolevVecNormSq k K (fun x q ↦ u x q - v x q) =
      sobolevVecNormSq k K u - 2 * sobolevVecInner k K u v + sobolevVecNormSq k K v := by
  rw [sobolevVecNormSq_def, sobolevVecNormSq_def, sobolevVecInner_def, sobolevVecNormSq_def]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ sobolevNormSq_sub hK (hu q) (hv q)

/-- Scaling law for `sobolevVecNormSq`. -/
theorem sobolevVecNormSq_smul {d m : ℕ} {k : ℕ} {K : Set (Euc d)} (c : ℝ)
    {u : Euc d → Fin m → ℝ} (hu : ∀ q, ContDiff ℝ k (fun x ↦ u x q)) :
    sobolevVecNormSq k K (fun x q ↦ c * u x q) = c ^ 2 * sobolevVecNormSq k K u := by
  rw [sobolevVecNormSq_def, sobolevVecNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ sobolevNormSq_smul c (hu q)

/-- Negation invariance of `sobolevVecNormSq`. -/
theorem sobolevVecNormSq_neg {d m : ℕ} (k : ℕ) (K : Set (Euc d)) (u : Euc d → Fin m → ℝ) :
    sobolevVecNormSq k K (fun x q ↦ -u x q) = sobolevVecNormSq k K u := by
  rw [sobolevVecNormSq_def, sobolevVecNormSq_def]
  exact Finset.sum_congr rfl fun q _ ↦ sobolevNormSq_neg k K (fun x ↦ u x q)

/-- Triangle inequality for the vector-valued Sobolev `H^k(K)` norm on `C^k` functions. -/
theorem sobolevVecNorm_add_le {d m : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {u v : Euc d → Fin m → ℝ} (hu : ∀ q, ContDiff ℝ k (fun x ↦ u x q))
    (hv : ∀ q, ContDiff ℝ k (fun x ↦ v x q)) :
    sobolevVecNorm k K (fun x q ↦ u x q + v x q) ≤
      sobolevVecNorm k K u + sobolevVecNorm k K v := by
  simp only [sobolevVecNorm_def, sobolevVecNormSq_add hK hu hv]
  refine sqrt_add_le_of_quad (sobolevVecNormSq_nonneg k K u) (sobolevVecNormSq_nonneg k K v)
    fun t ↦ ?_
  have hq := sobolevVecNormSq_nonneg k K (fun x q ↦ u x q + t * v x q)
  have hsm : sobolevVecInner k K u (fun x q ↦ t * v x q) = t * sobolevVecInner k K u v := by
    rw [sobolevVecInner_def, sobolevVecInner_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ sobolevInner_smul_right t _ (hv q)
  rw [sobolevVecNormSq_add hK hu (fun q ↦ contDiff_const.mul (hv q)),
    hsm, sobolevVecNormSq_smul t hv] at hq
  linarith

/-- Triangle inequality for differences in the vector-valued Sobolev `H^k(K)` norm. -/
theorem sobolevVecNorm_sub_le {d m : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {u v : Euc d → Fin m → ℝ} (hu : ∀ q, ContDiff ℝ k (fun x ↦ u x q))
    (hv : ∀ q, ContDiff ℝ k (fun x ↦ v x q)) :
    sobolevVecNorm k K (fun x q ↦ u x q - v x q) ≤
      sobolevVecNorm k K u + sobolevVecNorm k K v := by
  have heq : (fun x q ↦ u x q - v x q) = fun x q ↦ u x q + (-v x q) := funext fun _ ↦ by ext _; ring
  rw [heq]
  calc sobolevVecNorm k K (fun x q ↦ u x q + (-v x q))
      ≤ sobolevVecNorm k K u + sobolevVecNorm k K (fun x q ↦ -v x q) :=
        sobolevVecNorm_add_le hK hu (fun q ↦ (hv q).neg)
    _ = sobolevVecNorm k K u + sobolevVecNorm k K v := by
        simp only [sobolevVecNorm_def, sobolevVecNormSq_neg]

private theorem sobolevNormSq_le_of_bound {d : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {h : Euc d → ℝ} (hh : ContDiff ℝ k h) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ (r : ℕ), r ≤ k → ∀ (α : Fin r → Fin d), ∀ x ∈ K,
      |iteratedFDeriv ℝ r h x (basisVec α)| ≤ ε) :
    sobolevNormSq k K h ≤ (volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε ^ 2 := by
  rw [sobolevNormSq_def]
  calc ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
          ∫ x in K, (iteratedFDeriv ℝ r h x (basisVec α)) ^ 2
      ≤ ∑ r ∈ Finset.range (k + 1), ∑ _α : Fin r → Fin d, (volume.real K * ε ^ 2) := by
        refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun α _ ↦ ?_
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hint : IntegrableOn
            (fun x : Euc d ↦ (iteratedFDeriv ℝ r h x (basisVec α)) ^ 2) K :=
          ((continuous_iteratedFDeriv_single hrk α hh).pow 2).continuousOn.integrableOn_compact hK
        calc ∫ x in K, (iteratedFDeriv ℝ r h x (basisVec α)) ^ 2
            ≤ ∫ _x in K, ε ^ 2 :=
              setIntegral_mono_on hint (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
                fun x hx ↦ by
                  have habs := hb r hrk α x hx
                  have h0 := abs_nonneg (iteratedFDeriv ℝ r h x (basisVec α))
                  nlinarith [sq_abs (iteratedFDeriv ℝ r h x (basisVec α))]
          _ = volume.real K * ε ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ = (volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, ← Finset.sum_mul]; ring

/-- Upper bound on `sobolevNorm` from a uniform `C^k(K)` bound on all partial derivatives up to
order `k`. -/
theorem sobolevNorm_le_of_bound {d : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {h : Euc d → ℝ} (hh : ContDiff ℝ k h) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ (r : ℕ), r ≤ k → ∀ (α : Fin r → Fin d), ∀ x ∈ K,
      |iteratedFDeriv ℝ r h x (fun j ↦ EuclideanSpace.single (α j) 1)| ≤ ε) :
    sobolevNorm k K h ≤
      Real.sqrt (volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε := by
  rw [sobolevNorm_def]
  have hnonneg : 0 ≤ volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r :=
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
  calc Real.sqrt (sobolevNormSq k K h)
      ≤ Real.sqrt ((volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε ^ 2) :=
        Real.sqrt_le_sqrt (sobolevNormSq_le_of_bound hK hh hε hb)
    _ = Real.sqrt (volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε := by
        rw [Real.sqrt_mul hnonneg, Real.sqrt_sq hε]

/-- Upper bound on `sobolevVecNorm` from a uniform `C^k(K)` bound on all components and partial
derivatives up to order `k`. -/
theorem sobolevVecNorm_le_of_bound {d m : ℕ} {k : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {u : Euc d → Fin m → ℝ} (hu : ∀ q, ContDiff ℝ k (fun x ↦ u x q)) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ q : Fin m, ∀ (r : ℕ), r ≤ k → ∀ (α : Fin r → Fin d), ∀ x ∈ K,
      |iteratedFDeriv ℝ r (fun x ↦ u x q) x (fun j ↦ EuclideanSpace.single (α j) 1)| ≤ ε) :
    sobolevVecNorm k K u ≤
      Real.sqrt ((m : ℝ) * volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε := by
  have hsq : sobolevVecNormSq k K u ≤
      ((m : ℝ) * volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε ^ 2 := by
    rw [sobolevVecNormSq_def]
    calc ∑ q : Fin m, sobolevNormSq k K (fun x ↦ u x q)
        ≤ ∑ _q : Fin m, ((volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε ^ 2) :=
          Finset.sum_le_sum fun q _ ↦ sobolevNormSq_le_of_bound hK (hu q) hε (hb q)
      _ = ((m : ℝ) * volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [sobolevVecNorm_def]
  have hm : 0 ≤ (m : ℝ) * volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  calc Real.sqrt (sobolevVecNormSq k K u)
      ≤ Real.sqrt (((m : ℝ) * volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((m : ℝ) * volume.real K * ∑ r ∈ Finset.range (k + 1), (d : ℝ) ^ r) * ε := by
        rw [Real.sqrt_mul hm, Real.sqrt_sq hε]

/-! ### Proposition 3.1: Neural Network Approximation of Spectral Barron Functions -/

/-- Key algebraic inequality for Proposition 3.1:
`∑_{r=0}^k x^{2r} ≤ (1 + x)^{2k}` for every `k : ℕ` and `x ≥ 0`. -/
theorem sum_rpow_two_le_one_add_pow (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ r ∈ Finset.range (k + 1), x ^ (2 * r) ≤ (1 + x) ^ (2 * k) := by
  have hbin : (1 + x) ^ (2 * k) =
      ∑ j ∈ Finset.range (2 * k + 1), ((2 * k).choose j : ℝ) * x ^ j := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [hbin]
  have hinj : Set.InjOn (fun r : ℕ ↦ 2 * r) (Finset.range (k + 1)) := fun a _ b _ hab ↦ by
    dsimp only at hab; omega
  have hsub : (Finset.range (k + 1)).image (fun r ↦ 2 * r) ⊆ Finset.range (2 * k + 1) := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr ⊢; omega
  calc ∑ r ∈ Finset.range (k + 1), x ^ (2 * r)
      ≤ ∑ r ∈ Finset.range (k + 1), ((2 * k).choose (2 * r) : ℝ) * x ^ (2 * r) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrk : 2 * r ≤ 2 * k := by have := Finset.mem_range.mp hr; omega
        have hch : (1 : ℝ) ≤ ((2 * k).choose (2 * r) : ℝ) := by exact_mod_cast Nat.choose_pos hrk
        simpa [one_mul] using mul_le_mul_of_nonneg_right hch (pow_nonneg hx (2 * r))
    _ = ∑ j ∈ (Finset.range (k + 1)).image (fun r ↦ 2 * r),
          ((2 * k).choose j : ℝ) * x ^ j :=
        (Finset.sum_image (f := fun j ↦ ((2 * k).choose j : ℝ) * x ^ j) hinj).symm
    _ ≤ ∑ j ∈ Finset.range (2 * k + 1), ((2 * k).choose j : ℝ) * x ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by positivity

private theorem sum_prod_coord_sq {d : ℕ} (r : ℕ) (ξ : Euc d) :
    ∑ α : Fin r → Fin d, (∏ j : Fin r, ξ.ofLp (α j)) ^ 2 = ‖ξ‖ ^ (2 * r) := by
  have h1 : ∀ α : Fin r → Fin d,
      (∏ j : Fin r, ξ.ofLp (α j)) ^ 2 = ∏ j : Fin r, (ξ.ofLp (α j)) ^ 2 :=
    fun α ↦ (Finset.prod_pow Finset.univ 2 (fun j ↦ ξ.ofLp (α j))).symm
  simp_rw [h1]
  rw [← Fintype.sum_pow (fun i : Fin d ↦ (ξ.ofLp i) ^ 2) r]
  have hnorm : ∑ i : Fin d, (ξ.ofLp i) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm, ← pow_mul]

/-- Unnormalized cosine Barron atom `ψ_ξ(x) = (1 + ‖ξ‖)^{-k} cos(⟨ξ, x⟩ + arg(f̂(ξ)))`. -/
private def barronAtom {d : ℕ} (k : ℕ) (f : BarronSpace d (k : ℝ)) (ξ x : Euc d) : ℝ :=
  ((1 + ‖ξ‖) ^ k)⁻¹ * Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ))

private theorem contDiff_barronAtom {d : ℕ} (k : ℕ) (f : BarronSpace d (k : ℝ)) (ξ : Euc d) :
    ContDiff ℝ ⊤ (barronAtom k f ξ) :=
  contDiff_const.mul (contDiff_cos_inner_add ξ (Complex.arg (f.hat ξ)))

private theorem iteratedFDeriv_barronAtom {d : ℕ} (k : ℕ) (f : BarronSpace d (k : ℝ)) (ξ : Euc d)
    {r : ℕ} (α : Fin r → Fin d) (x : Euc d) :
    iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α) =
      ((1 + ‖ξ‖) ^ k)⁻¹ * (∏ j : Fin r, ξ.ofLp (α j)) *
        Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2)) := by
  have hcd : ContDiffAt ℝ r (fun y : Euc d ↦ Real.cos (⟪ξ, y⟫ + Complex.arg (f.hat ξ))) x :=
    ((contDiff_cos_inner_add ξ (Complex.arg (f.hat ξ))).of_le le_top).contDiffAt
  have hsm : iteratedFDeriv ℝ r
      (fun y : Euc d ↦ ((1 + ‖ξ‖) ^ k)⁻¹ • Real.cos (⟪ξ, y⟫ + Complex.arg (f.hat ξ))) x =
      ((1 + ‖ξ‖) ^ k)⁻¹ •
        iteratedFDeriv ℝ r (fun y : Euc d ↦ Real.cos (⟪ξ, y⟫ + Complex.arg (f.hat ξ))) x :=
    iteratedFDeriv_const_smul_apply' hcd
  have hfn : barronAtom k f ξ =
      fun y : Euc d ↦ ((1 + ‖ξ‖) ^ k)⁻¹ • Real.cos (⟪ξ, y⟫ + Complex.arg (f.hat ξ)) :=
    funext fun _ ↦ rfl
  rw [hfn, hsm, smul_apply, smul_eq_mul,
    iteratedFDeriv_cos_inner_add ξ (Complex.arg (f.hat ξ)) α x, mul_assoc]

private theorem abs_iteratedFDeriv_barronAtom_le_one {d : ℕ} {k r : ℕ} (hr : r ≤ k)
    (f : BarronSpace d (k : ℝ)) (ξ : Euc d) (α : Fin r → Fin d) (x : Euc d) :
    |iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)| ≤ 1 := by
  rw [iteratedFDeriv_barronAtom, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) k))]
  have hprod : |∏ j : Fin r, ξ.ofLp (α j)| ≤ (1 + ‖ξ‖) ^ k := by
    rw [Finset.abs_prod]
    calc ∏ j : Fin r, |ξ.ofLp (α j)|
        ≤ ∏ _j : Fin r, ‖ξ‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ PiLp.norm_apply_le ξ (α j)
      _ = ‖ξ‖ ^ r := by simp
      _ ≤ (1 + ‖ξ‖) ^ r := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) r
      _ ≤ (1 + ‖ξ‖) ^ k := pow_le_pow_right₀ (one_le_one_add_norm ξ) hr
  have hcos := Real.abs_cos_le_one (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2))
  have hden : 0 < (1 + ‖ξ‖) ^ k := by positivity
  calc ((1 + ‖ξ‖) ^ k)⁻¹ * |∏ j : Fin r, ξ.ofLp (α j)| *
          |Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2))|
      ≤ ((1 + ‖ξ‖) ^ k)⁻¹ * (1 + ‖ξ‖) ^ k * 1 := by gcongr
    _ = 1 := by rw [mul_one, inv_mul_cancel₀ hden.ne']

private theorem sobolevNormSq_barronAtom_le {d : ℕ} (k : ℕ) (f : BarronSpace d (k : ℝ))
    {K : Set (Euc d)} (hK : IsCompact K) (ξ : Euc d) :
    sobolevNormSq k K (barronAtom k f ξ) ≤ volume.real K := by
  rw [sobolevNormSq_def]
  have hint : ∀ r ∈ Finset.range (k + 1), ∀ α : Fin r → Fin d,
      IntegrableOn (fun x : Euc d ↦ (iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ^ 2)
        K := fun r hr α ↦
    ((continuous_iteratedFDeriv_single (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) α
      ((contDiff_barronAtom k f ξ).of_le le_top)).pow 2).continuousOn.integrableOn_compact hK
  have hsum_int : ∀ r ∈ Finset.range (k + 1),
      ∑ α : Fin r → Fin d,
          ∫ x in K, (iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ^ 2 =
        ∫ x in K, ∑ α : Fin r → Fin d,
          (iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ^ 2 :=
    fun r hr ↦ (integral_finsetSum Finset.univ fun α _ ↦ hint r hr α).symm
  rw [Finset.sum_congr rfl hsum_int,
    ← integral_finsetSum (Finset.range (k + 1)) fun r hr ↦
      integrable_finsetSum Finset.univ fun α _ ↦ hint r hr α]
  have htot : IntegrableOn (fun x : Euc d ↦ ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
      (iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ^ 2) K :=
    integrable_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun α _ ↦ hint r hr α
  calc ∫ x in K, ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
          (iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ^ 2
      ≤ ∫ _x in K, (1 : ℝ) := by
        refine setIntegral_mono_on htot (integrableOn_const hK.measure_lt_top.ne)
          hK.measurableSet fun x _ ↦ ?_
        have hterm : ∀ r ∈ Finset.range (k + 1),
            ∑ α : Fin r → Fin d, (iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ^ 2 ≤
              (((1 + ‖ξ‖) ^ k) ^ 2)⁻¹ * ‖ξ‖ ^ (2 * r) := fun r _ ↦ by
          have hrew : ∀ α : Fin r → Fin d,
              (iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ^ 2 =
              ((((1 + ‖ξ‖) ^ k) ^ 2)⁻¹ *
                (Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2))) ^ 2) *
                (∏ j : Fin r, ξ.ofLp (α j)) ^ 2 := fun α ↦ by
            rw [iteratedFDeriv_barronAtom]; ring
          simp_rw [hrew, ← Finset.mul_sum, sum_prod_coord_sq r ξ]
          have hc := Real.abs_cos_le_one (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2))
          have hcos2 : (Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) +
              (r : ℝ) * (Real.pi / 2))) ^ 2 ≤ 1 := by
            nlinarith [sq_abs (Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) +
              (r : ℝ) * (Real.pi / 2))),
              abs_nonneg (Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2)))]
          calc (((1 + ‖ξ‖) ^ k) ^ 2)⁻¹ *
                  (Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2))) ^ 2 *
                  ‖ξ‖ ^ (2 * r)
              ≤ (((1 + ‖ξ‖) ^ k) ^ 2)⁻¹ * 1 * ‖ξ‖ ^ (2 * r) := by gcongr
            _ = (((1 + ‖ξ‖) ^ k) ^ 2)⁻¹ * ‖ξ‖ ^ (2 * r) := by rw [mul_one]
        calc ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
                (iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ^ 2
            ≤ ∑ r ∈ Finset.range (k + 1), (((1 + ‖ξ‖) ^ k) ^ 2)⁻¹ * ‖ξ‖ ^ (2 * r) :=
              Finset.sum_le_sum hterm
          _ = (((1 + ‖ξ‖) ^ k) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), ‖ξ‖ ^ (2 * r) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (((1 + ‖ξ‖) ^ k) ^ 2)⁻¹ * (1 + ‖ξ‖) ^ (2 * k) :=
              mul_le_mul_of_nonneg_left
                (sum_rpow_two_le_one_add_pow k ‖ξ‖ (norm_nonneg ξ)) (by positivity)
          _ = 1 := by
              have hpow : ((1 + ‖ξ‖) ^ k) ^ 2 = (1 + ‖ξ‖) ^ (2 * k) := by rw [← pow_mul, mul_comm]
              rw [hpow, inv_mul_cancel₀ (by positivity)]
    _ = volume.real K := by rw [setIntegral_const, smul_eq_mul, mul_one]

/-- Joint measurability of `(ξ, x) ↦ ∂_α (barronAtom k f ξ) x` on `volume × volume.restrict K`. -/
private theorem aestronglyMeasurable_barronAtom_deriv_prod {d : ℕ} (k r : ℕ)
    (f : BarronSpace d (k : ℝ)) (K : Set (Euc d)) (α : Fin r → Fin d) :
    AEStronglyMeasurable
      (fun p : Euc d × Euc d ↦ iteratedFDeriv ℝ r (barronAtom k f p.1) p.2 (basisVec α))
      (volume.prod (volume.restrict K)) := by
  have heq : (fun p : Euc d × Euc d ↦ iteratedFDeriv ℝ r (barronAtom k f p.1) p.2 (basisVec α)) =
      fun p : Euc d × Euc d ↦
        ((1 + ‖p.1‖) ^ k)⁻¹ * (∏ j : Fin r, p.1.ofLp (α j)) *
          Real.cos (⟪p.1, p.2⟫ + Complex.arg (f.hat p.1) + (r : ℝ) * (Real.pi / 2)) :=
    funext fun ⟨ξ, x⟩ ↦ iteratedFDeriv_barronAtom k f ξ α x
  rw [heq]
  have h1 : Continuous (fun p : Euc d × Euc d ↦
      ((1 + ‖p.1‖) ^ k)⁻¹ * (∏ j : Fin r, p.1.ofLp (α j))) := by
    refine Continuous.mul ?_ ?_
    · exact ((continuous_const.add (continuous_norm.comp continuous_fst)).pow k).inv₀
        fun p ↦ ne_of_gt (by positivity : (0 : ℝ) < (1 + ‖p.1‖) ^ k)
    · have hprod : ∀ s : Finset (Fin r),
          Continuous (fun p : Euc d × Euc d ↦ ∏ j ∈ s, p.1.ofLp (α j)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a t ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (α a)).comp continuous_fst).mul ih
      exact hprod Finset.univ
  have harg0 : AEStronglyMeasurable (fun ξ : Euc d ↦ Complex.arg (f.hat ξ)) volume :=
    (Complex.measurable_arg.comp_aemeasurable
      (BarronSpace.aestronglyMeasurable_hat f).aemeasurable).aestronglyMeasurable
  have harg : AEStronglyMeasurable (fun p : Euc d × Euc d ↦ Complex.arg (f.hat p.1))
      (volume.prod (volume.restrict K)) :=
    harg0.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hcos : AEStronglyMeasurable
      (fun p : Euc d × Euc d ↦
        Real.cos (⟪p.1, p.2⟫ + Complex.arg (f.hat p.1) + (r : ℝ) * (Real.pi / 2)))
      (volume.prod (volume.restrict K)) :=
    Real.continuous_cos.comp_aestronglyMeasurable
      (((continuous_fst.inner continuous_snd).aestronglyMeasurable.add harg).add
        aestronglyMeasurable_const)
  exact h1.aestronglyMeasurable.mul hcos

private theorem integrable_barronWeight_nat {d : ℕ} (k : ℕ) (f : BarronSpace d (k : ℝ)) :
    Integrable (fun ξ : Euc d ↦ ‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) :=
  (BarronSpace.integrable_norm_hat_mul_weight f).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.rpow_natCast])

private theorem integral_barronWeight_nat {d : ℕ} (k : ℕ) (f : BarronSpace d (k : ℝ)) :
    ∫ ξ : Euc d, ‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k = ‖f‖ := by
  rw [BarronSpace.norm_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.rpow_natCast])

private theorem integrable_weight_mul_sobolevNormSq_barronAtom {d : ℕ} (k : ℕ)
    (f : BarronSpace d (k : ℝ)) {K : Set (Euc d)} (hK : IsCompact K) :
    Integrable (fun ξ : Euc d ↦
      (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) * sobolevNormSq k K (barronAtom k f ξ)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hmeas_sq : AEStronglyMeasurable (fun ξ : Euc d ↦ sobolevNormSq k K (barronAtom k f ξ))
      volume := by
    have hsum := Finset.aestronglyMeasurable_sum (Finset.range (k + 1)) fun r _ ↦
      Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin r → Fin d)) fun α _ ↦
        ((aestronglyMeasurable_barronAtom_deriv_prod k r f K α).pow 2).integral_prod_right'
    refine hsum.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [sobolevNormSq_def]
  refine ((integrable_barronWeight_nat k f).mul_const (volume.real K)).mono'
    ((integrable_barronWeight_nat k f).aestronglyMeasurable.mul hmeas_sq)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (sobolevNormSq_nonneg k K _))]
  exact mul_le_mul_of_nonneg_left (sobolevNormSq_barronAtom_le k f hK ξ) (by positivity)

/-- Fubini expectation identity for the unnormalized Barron atom:
`∫ ξ, (‖f.hat ξ‖ * (1 + ‖ξ‖)^k) * sobolevInner k K S (barronAtom k f ξ) =
sobolevInner k K S f.eval`. -/
private theorem integrable_and_integral_weight_mul_sobolevInner_barronAtom {d : ℕ} (k : ℕ)
    (f : BarronSpace d (k : ℝ)) {K : Set (Euc d)} (hK : IsCompact K)
    {S : Euc d → ℝ} (hS : ContDiff ℝ k S) :
    Integrable (fun ξ : Euc d ↦
        (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) * sobolevInner k K S (barronAtom k f ξ)) ∧
      ∫ ξ : Euc d, (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) * sobolevInner k K S (barronAtom k f ξ) =
        sobolevInner k K S f.eval := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hterm : ∀ r ∈ Finset.range (k + 1), ∀ α : Fin r → Fin d,
      Integrable (fun ξ : Euc d ↦ (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) *
        ∫ x in K, iteratedFDeriv ℝ r S x (basisVec α) *
          iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) ∧
      ∫ ξ : Euc d, (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) *
        (∫ x in K, iteratedFDeriv ℝ r S x (basisVec α) *
          iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) =
      ∫ x in K, iteratedFDeriv ℝ r S x (basisVec α) *
        iteratedFDeriv ℝ r f.eval x (basisVec α) := by
    intro r hr α
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hcontS := continuous_iteratedFDeriv_single hrk α hS
    obtain ⟨M, hM0, hMb⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K,
        |iteratedFDeriv ℝ r S x (basisVec α)| ≤ M := by
      rcases hK.exists_bound_of_continuousOn hcontS.continuousOn with ⟨M, hM⟩
      exact ⟨max M 0, le_max_right _ _, fun x hx ↦ by
        simpa [Real.norm_eq_abs] using (hM x hx).trans (le_max_left M 0)⟩
    have hprod_int : Integrable (fun p : Euc d × Euc d ↦
        (‖f.hat p.1‖ * (1 + ‖p.1‖) ^ k) *
          (iteratedFDeriv ℝ r S p.2 (basisVec α) *
            iteratedFDeriv ℝ r (barronAtom k f p.1) p.2 (basisVec α)))
        (volume.prod (volume.restrict K)) := by
      have hmeas_w : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
          ‖f.hat p.1‖ * (1 + ‖p.1‖) ^ k) (volume.prod (volume.restrict K)) :=
        (integrable_barronWeight_nat k f).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      have hmeas := hmeas_w.mul ((hcontS.comp continuous_snd).aestronglyMeasurable.mul
        (aestronglyMeasurable_barronAtom_deriv_prod k r f K α))
      have hdom : Integrable (fun p : Euc d × Euc d ↦
          (‖f.hat p.1‖ * (1 + ‖p.1‖) ^ k) * M) (volume.prod (volume.restrict K)) :=
        (integrable_barronWeight_nat k f).mul_prod (integrable_const (μ := volume.restrict K) M)
      refine hdom.mono' hmeas ?_
      have haeK : ∀ᵐ p : Euc d × Euc d ∂(volume.prod (volume.restrict K)), p.2 ∈ K :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK.measurableSet)
      filter_upwards [haeK] with ⟨ξ, x⟩ hx
      simp only [Real.norm_eq_abs, abs_mul, abs_norm,
        abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖) k)]
      have hSbd := hMb x hx
      have hAbd := abs_iteratedFDeriv_barronAtom_le_one hrk f ξ α x
      calc ‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k *
              (|iteratedFDeriv ℝ r S x (basisVec α)| *
                |iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)|)
          ≤ ‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k * (M * 1) := by gcongr
        _ = ‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k * M := by ring
    refine ⟨hprod_int.integral_prod_left.congr (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [integral_const_mul]), ?_⟩
    calc ∫ ξ : Euc d, (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) *
            (∫ x in K, iteratedFDeriv ℝ r S x (basisVec α) *
              iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α))
        = ∫ ξ : Euc d, ∫ x in K, (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) *
            (iteratedFDeriv ℝ r S x (basisVec α) *
              iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm)
      _ = ∫ x in K, ∫ ξ : Euc d, (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) *
            (iteratedFDeriv ℝ r S x (basisVec α) *
              iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α)) :=
          integral_integral_swap hprod_int
      _ = ∫ x in K, iteratedFDeriv ℝ r S x (basisVec α) *
            iteratedFDeriv ℝ r f.eval x (basisVec α) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          have hinner : (fun ξ : Euc d ↦ (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) *
                (iteratedFDeriv ℝ r S x (basisVec α) *
                  iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α))) =
              fun ξ : Euc d ↦ iteratedFDeriv ℝ r S x (basisVec α) *
                (‖f.hat ξ‖ * (∏ j : Fin r, ξ.ofLp (α j)) *
                  Real.cos (⟪ξ, x⟫ + Complex.arg (f.hat ξ) + (r : ℝ) * (Real.pi / 2))) :=
            funext fun ξ ↦ by
              rw [iteratedFDeriv_barronAtom]
              have hpos : (1 + ‖ξ‖) ^ k ≠ 0 := ne_of_gt (by positivity)
              field_simp [hpos]
          rw [hinner, integral_const_mul, BarronSpace.iteratedFDeriv_eval_single_cos hrk α f x]
  have hrew : (fun ξ : Euc d ↦
        (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) * sobolevInner k K S (barronAtom k f ξ)) =
      fun ξ : Euc d ↦ ∑ r ∈ Finset.range (k + 1), ∑ α : Fin r → Fin d,
        (‖f.hat ξ‖ * (1 + ‖ξ‖) ^ k) *
          ∫ x in K, iteratedFDeriv ℝ r S x (basisVec α) *
            iteratedFDeriv ℝ r (barronAtom k f ξ) x (basisVec α) :=
    funext fun _ ↦ by simp only [sobolevInner_def, Finset.mul_sum]
  refine ⟨by rw [hrew]; exact integrable_finsetSum _ fun r hr ↦
      integrable_finsetSum _ fun α _ ↦ (hterm r hr α).1, ?_⟩
  rw [hrew, integral_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun α _ ↦ (hterm r hr α).1,
    sobolevInner_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [integral_finsetSum _ fun α _ ↦ (hterm r hr α).1]
  exact Finset.sum_congr rfl fun α _ ↦ (hterm r hr α).2

/-- Probabilistic-method extraction for a discrete-continuous mixture density. -/
private theorem exists_le_of_sum_integral_le {d m : ℕ}
    (ρ G : Fin m → Euc d → ℝ) (C : ℝ)
    (hρ_nonneg : ∀ q ξ, 0 ≤ ρ q ξ) (hρ_int : ∀ q, Integrable (ρ q))
    (hρ_one : ∑ q : Fin m, ∫ ξ : Euc d, ρ q ξ = 1)
    (hG_int : ∀ q, Integrable (fun ξ ↦ ρ q ξ * G q ξ))
    (hG_le : ∑ q : Fin m, ∫ ξ : Euc d, ρ q ξ * G q ξ ≤ C) :
    ∃ (q : Fin m) (ξ : Euc d), G q ξ ≤ C := by
  by_contra hall
  push Not at hall
  have hdiff_nonneg : ∀ q ξ, 0 ≤ ρ q ξ * (G q ξ - C) :=
    fun q ξ ↦ mul_nonneg (hρ_nonneg q ξ) (sub_pos.mpr (hall q ξ)).le
  have hdiff_int : ∀ q, Integrable (fun ξ ↦ ρ q ξ * (G q ξ - C)) := fun q ↦ by
    have heq : (fun ξ ↦ ρ q ξ * (G q ξ - C)) = fun ξ ↦ ρ q ξ * G q ξ - C * ρ q ξ :=
      funext fun _ ↦ by ring
    rw [heq]; exact (hG_int q).sub ((hρ_int q).const_mul C)
  have hsum_nonpos : ∑ q : Fin m, ∫ ξ : Euc d, ρ q ξ * (G q ξ - C) ≤ 0 := by
    have hq : ∀ q : Fin m, ∫ ξ : Euc d, ρ q ξ * (G q ξ - C) =
        (∫ ξ : Euc d, ρ q ξ * G q ξ) - C * (∫ ξ : Euc d, ρ q ξ) := fun q ↦ by
      have heq : (fun ξ ↦ ρ q ξ * (G q ξ - C)) = fun ξ ↦ ρ q ξ * G q ξ - C * ρ q ξ :=
        funext fun _ ↦ by ring
      rw [heq, integral_sub (hG_int q) ((hρ_int q).const_mul C), integral_const_mul]
    simp_rw [hq, Finset.sum_sub_distrib, ← Finset.mul_sum, hρ_one, mul_one]; linarith
  have hsum_zero : ∑ q : Fin m, ∫ ξ : Euc d, ρ q ξ * (G q ξ - C) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg fun q _ ↦ integral_nonneg (hdiff_nonneg q))
  have hρ_zero : ∀ q : Fin m, ∫ ξ : Euc d, ρ q ξ = 0 := fun q ↦ by
    have hterm : ∫ ξ : Euc d, ρ q ξ * (G q ξ - C) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ integral_nonneg (hdiff_nonneg p))).mp
        hsum_zero q (Finset.mem_univ q)
    have hρae : ρ q =ᵐ[volume] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (hdiff_nonneg q) (hdiff_int q)).mp hterm]
        with ξ hξ
      exact (mul_eq_zero.mp hξ).resolve_right (ne_of_gt (sub_pos.mpr (hall q ξ)))
    rw [integral_congr_ae hρae]; simp
  have : ∑ q : Fin m, ∫ ξ : Euc d, ρ q ξ = 0 := Finset.sum_eq_zero fun q _ ↦ hρ_zero q
  linarith

private theorem sqrt_le_of_sq_le_div {A B : ℝ} {n : ℕ} (hn : 0 < n) (hB : 0 ≤ B)
    (h : A ≤ B / (n : ℝ)) :
    Real.sqrt A ≤ Real.sqrt B * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc Real.sqrt A ≤ Real.sqrt (B / (n : ℝ)) := Real.sqrt_le_sqrt h
    _ = Real.sqrt B / Real.sqrt (n : ℝ) := Real.sqrt_div hB (n : ℝ)
    _ = Real.sqrt B * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_neg hn_pos.le]

/-- **Vector-valued Proposition 3.1** (`prop:nn_apprx_spec_barron`): every vector-valued spectral
Barron function `u : Fin m → 𝓑^k(ℝᵈ)` has `C^k` components and admits, for every compact
`K ⊂ ℝᵈ` and `n > 0`, a cosine-activated two-layer neural network with `n` hidden neurons
achieving `‖u_n - u‖_{H^k(K)} ≤ √|K| · ‖u‖_{𝓑^k} · n^{-1/2}`. -/
theorem prop_nn_apprx_spec_barron_vec {d m : ℕ} (k : ℕ) (u : Fin m → BarronSpace d (k : ℝ))
    {K : Set (Euc d)} (hK : IsCompact K) {n : ℕ} (hn : 0 < n) :
    (∀ q, ContDiff ℝ k (u q).eval) ∧
      ∃ (a : Fin n → Fin m → ℝ) (w : Fin n → Euc d) (b : Fin n → ℝ),
        sobolevVecNorm k K (fun x q ↦ cosineNetVec n a w b x q - (u q).eval x) ≤
          Real.sqrt (volume.real K) * vecNorm u * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hu_cd : ∀ q : Fin m, ContDiff ℝ k (u q).eval :=
    fun q ↦ BarronSpace.contDiff_eval_nat k le_rfl (u q)
  refine ⟨hu_cd, ?_⟩
  by_cases hV0 : vecNorm u = 0
  · refine ⟨0, 0, 0, ?_⟩
    have hq0 : ∀ q : Fin m, (u q).eval = fun _ ↦ 0 := fun q ↦ by
      rw [vecNorm_def] at hV0
      have huq : u q = 0 := norm_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ norm_nonneg (u p)).mp
          hV0 q (Finset.mem_univ q))
      exact funext fun x ↦ by rw [huq, BarronSpace.eval_zero]
    have hzero : (fun x q ↦ cosineNetVec n (0 : Fin n → Fin m → ℝ) 0 0 x q - (u q).eval x) =
        fun _ _ ↦ (0 : ℝ) := funext fun x ↦ funext fun q ↦ by simp [cosineNetVec_def, hq0 q]
    rw [hzero, sobolevVecNorm_zero, hV0, mul_zero, zero_mul]
  · set V : ℝ := vecNorm u
    have hV_pos : 0 < V := lt_of_le_of_ne (vecNorm_nonneg u) (Ne.symm hV0)
    let uEval : Euc d → Fin m → ℝ := fun x p ↦ (u p).eval x
    let ρ : Fin m → Euc d → ℝ := fun q ξ ↦ (‖(u q).hat ξ‖ * (1 + ‖ξ‖) ^ k) / V
    let Φ : Fin m → Euc d → Euc d → Fin m → ℝ :=
      fun q ξ x p ↦ if p = q then V * barronAtom k (u q) ξ x else 0
    have hΦ_cd : ∀ q ξ p, ContDiff ℝ k (fun x ↦ Φ q ξ x p) := fun q ξ p ↦ by
      dsimp only [Φ]; split_ifs
      · exact contDiff_const.mul ((contDiff_barronAtom k (u q) ξ).of_le le_top)
      · exact contDiff_const
    have hρ_nonneg : ∀ q ξ, 0 ≤ ρ q ξ := fun q ξ ↦ div_nonneg (by positivity) hV_pos.le
    have hρ_int : ∀ q, Integrable (ρ q) := fun q ↦
      (integrable_barronWeight_nat k (u q)).div_const V
    have hρ_one : ∑ q : Fin m, ∫ ξ : Euc d, ρ q ξ = 1 := by
      simp_rw [ρ, integral_div, integral_barronWeight_nat, ← Finset.sum_div, ← vecNorm_def]
      exact div_self hV_pos.ne'
    have hΦ_inner : ∀ (S : Euc d → Fin m → ℝ), (∀ p, ContDiff ℝ k (fun x ↦ S x p)) →
        (∀ q, Integrable (fun ξ ↦ ρ q ξ * sobolevVecInner k K S (Φ q ξ))) ∧
        ∑ q : Fin m, ∫ ξ : Euc d, ρ q ξ * sobolevVecInner k K S (Φ q ξ) =
          sobolevVecInner k K S uEval := fun S hS ↦ by
      have hpt : ∀ q ξ, ρ q ξ * sobolevVecInner k K S (Φ q ξ) =
          (‖(u q).hat ξ‖ * (1 + ‖ξ‖) ^ k) *
            sobolevInner k K (fun x ↦ S x q) (barronAtom k (u q) ξ) := fun q ξ ↦ by
        have hvec : sobolevVecInner k K S (Φ q ξ) =
            V * sobolevInner k K (fun x ↦ S x q) (barronAtom k (u q) ξ) := by
          rw [sobolevVecInner_def, Finset.sum_eq_single q]
          · dsimp only [Φ]; simp only [ite_true]
            exact sobolevInner_smul_right V _ ((contDiff_barronAtom k (u q) ξ).of_le le_top)
          · intro p _ hpq; dsimp only [Φ]; simp [hpq]
          · intro hq; exact (hq (Finset.mem_univ q)).elim
        rw [hvec]; dsimp only [ρ]; field_simp [hV_pos.ne']
      simp_rw [hpt]
      refine ⟨fun q ↦ (integrable_and_integral_weight_mul_sobolevInner_barronAtom k (u q) hK
          (hS q)).1, ?_⟩
      rw [sobolevVecInner_def]
      exact Finset.sum_congr rfl fun q _ ↦
        (integrable_and_integral_weight_mul_sobolevInner_barronAtom k (u q) hK (hS q)).2
    have hΦ_sq : ∀ q ξ, sobolevVecNormSq k K (Φ q ξ) =
        V ^ 2 * sobolevNormSq k K (barronAtom k (u q) ξ) := fun q ξ ↦ by
      rw [sobolevVecNormSq_def, Finset.sum_eq_single q]
      · dsimp only [Φ]; simp only [ite_true]
        exact sobolevNormSq_smul V ((contDiff_barronAtom k (u q) ξ).of_le le_top)
      · intro p _ hpq; dsimp only [Φ]; simp [hpq]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    have hD_int_and_le :
        (∀ q, Integrable (fun ξ ↦
          ρ q ξ * sobolevVecNormSq k K (fun x p ↦ Φ q ξ x p - uEval x p))) ∧
        ∑ q : Fin m, ∫ ξ : Euc d,
          ρ q ξ * sobolevVecNormSq k K (fun x p ↦ Φ q ξ x p - uEval x p) ≤
            volume.real K * V ^ 2 := by
      let f1 : Fin m → Euc d → ℝ := fun q ξ ↦
        V * ((‖(u q).hat ξ‖ * (1 + ‖ξ‖) ^ k) * sobolevNormSq k K (barronAtom k (u q) ξ))
      let f2 : Fin m → Euc d → ℝ := fun q ξ ↦ 2 * (ρ q ξ * sobolevVecInner k K uEval (Φ q ξ))
      let f3 : Fin m → Euc d → ℝ := fun q ξ ↦ sobolevVecNormSq k K uEval * ρ q ξ
      have hexp : ∀ q ξ,
          ρ q ξ * sobolevVecNormSq k K (fun x p ↦ Φ q ξ x p - uEval x p) =
          (f1 q ξ - f2 q ξ) + f3 q ξ := fun q ξ ↦ by
        rw [sobolevVecNormSq_sub hK (hΦ_cd q ξ) hu_cd, hΦ_sq q ξ]
        have hcomm : sobolevVecInner k K (Φ q ξ) uEval = sobolevVecInner k K uEval (Φ q ξ) := by
          rw [sobolevVecInner_def, sobolevVecInner_def]
          exact Finset.sum_congr rfl fun p _ ↦ sobolevInner_comm k K _ _
        rw [hcomm]; dsimp only [ρ, f1, f2, f3]; field_simp [hV_pos.ne']; rfl
      have hinner_u := hΦ_inner uEval hu_cd
      have hi1 : ∀ q, Integrable (f1 q) := fun q ↦
        (integrable_weight_mul_sobolevNormSq_barronAtom k (u q) hK).const_mul V
      have hi2 : ∀ q, Integrable (f2 q) := fun q ↦ (hinner_u.1 q).const_mul 2
      have hi3 : ∀ q, Integrable (f3 q) := fun q ↦ (hρ_int q).const_mul _
      have hi12 : ∀ q, Integrable (fun ξ ↦ f1 q ξ - f2 q ξ) := fun q ↦ (hi1 q).sub (hi2 q)
      refine ⟨fun q ↦ by simp_rw [hexp q]; exact (hi12 q).add (hi3 q), ?_⟩
      simp_rw [hexp]
      have hstep : ∀ q, ∫ ξ : Euc d, ((f1 q ξ - f2 q ξ) + f3 q ξ) =
          (V * ∫ ξ : Euc d, (‖(u q).hat ξ‖ * (1 + ‖ξ‖) ^ k) *
              sobolevNormSq k K (barronAtom k (u q) ξ)) -
          2 * (∫ ξ : Euc d, ρ q ξ * sobolevVecInner k K uEval (Φ q ξ)) +
          sobolevVecNormSq k K uEval * (∫ ξ : Euc d, ρ q ξ) := fun q ↦ by
        rw [integral_add (hi12 q) (hi3 q), integral_sub (hi1 q) (hi2 q)]
        dsimp only [f1, f2, f3]
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hinner_u.2, hρ_one, mul_one]
      have hself : sobolevVecInner k K uEval uEval = sobolevVecNormSq k K uEval := by
        rw [sobolevVecInner_def, sobolevVecNormSq_def]
        exact Finset.sum_congr rfl fun p _ ↦ sobolevInner_self k K _
      rw [hself]
      have hfirst : V * ∑ q : Fin m, ∫ ξ : Euc d,
          (‖(u q).hat ξ‖ * (1 + ‖ξ‖) ^ k) * sobolevNormSq k K (barronAtom k (u q) ξ) ≤
          volume.real K * V ^ 2 := by
        calc V * ∑ q : Fin m, ∫ ξ : Euc d,
                (‖(u q).hat ξ‖ * (1 + ‖ξ‖) ^ k) * sobolevNormSq k K (barronAtom k (u q) ξ)
            ≤ V * ∑ q : Fin m, ∫ ξ : Euc d, (‖(u q).hat ξ‖ * (1 + ‖ξ‖) ^ k) * volume.real K := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) hV_pos.le
              exact integral_mono (integrable_weight_mul_sobolevNormSq_barronAtom k (u q) hK)
                ((integrable_barronWeight_nat k (u q)).mul_const _) fun ξ ↦
                mul_le_mul_of_nonneg_left (sobolevNormSq_barronAtom_le k (u q) hK ξ) (by positivity)
          _ = V * ((∑ q : Fin m, ‖u q‖) * volume.real K) := by
              simp_rw [integral_mul_const, integral_barronWeight_nat, ← Finset.sum_mul]
          _ = volume.real K * V ^ 2 := by rw [← vecNorm_def]; dsimp only [V]; ring
      linarith [sobolevVecNormSq_nonneg k K uEval]
    -- Greedy / Maurey induction on `N : ℕ`
    have hind : ∀ N : ℕ, ∃ (qs : Fin N → Fin m) (ξs : Fin N → Euc d),
        sobolevVecNormSq k K (fun x p ↦ ∑ j : Fin N, (Φ (qs j) (ξs j) x p - uEval x p)) ≤
          (N : ℝ) * (volume.real K * V ^ 2) := by
      intro N
      induction N with
      | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
      | succ N ih =>
          rcases ih with ⟨qs, ξs, hN⟩
          let S : Euc d → Fin m → ℝ :=
            fun x p ↦ ∑ j : Fin N, (Φ (qs j) (ξs j) x p - uEval x p)
          have hS_cd : ∀ p, ContDiff ℝ k (fun x ↦ S x p) := fun p ↦
            ContDiff.sum fun j _ ↦ (hΦ_cd (qs j) (ξs j) p).sub (hu_cd p)
          let G : Fin m → Euc d → ℝ := fun q ξ ↦
            sobolevVecNormSq k K (fun x p ↦ S x p + (Φ q ξ x p - uEval x p))
          have hinner_S := hΦ_inner S hS_cd
          let g1 : Fin m → Euc d → ℝ := fun q ξ ↦ sobolevVecNormSq k K S * ρ q ξ
          let g2 : Fin m → Euc d → ℝ := fun q ξ ↦
            2 * (ρ q ξ * sobolevVecInner k K S (Φ q ξ) - sobolevVecInner k K S uEval * ρ q ξ)
          let g3 : Fin m → Euc d → ℝ := fun q ξ ↦
            ρ q ξ * sobolevVecNormSq k K (fun x p ↦ Φ q ξ x p - uEval x p)
          have hG_exp : ∀ q ξ, ρ q ξ * G q ξ = (g1 q ξ + g2 q ξ) + g3 q ξ := fun q ξ ↦ by
            dsimp only [G, g1, g2, g3]
            rw [sobolevVecNormSq_add hK hS_cd (fun p ↦ (hΦ_cd q ξ p).sub (hu_cd p))]
            have hsub_in : sobolevVecInner k K S (fun x p ↦ Φ q ξ x p - uEval x p) =
                sobolevVecInner k K S (Φ q ξ) - sobolevVecInner k K S uEval := by
              rw [sobolevVecInner_def, sobolevVecInner_def, sobolevVecInner_def,
                ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun p _ ↦
                sobolevInner_sub_right hK (hS_cd p) (hΦ_cd q ξ p) (hu_cd p)
            rw [hsub_in]; ring
          have hi1 : ∀ q, Integrable (g1 q) := fun q ↦ (hρ_int q).const_mul _
          have hi2 : ∀ q, Integrable (g2 q) := fun q ↦
            ((hinner_S.1 q).sub ((hρ_int q).const_mul _)).const_mul 2
          have hi12 : ∀ q, Integrable (fun ξ ↦ g1 q ξ + g2 q ξ) := fun q ↦ (hi1 q).add (hi2 q)
          have hG_int : ∀ q, Integrable (fun ξ ↦ ρ q ξ * G q ξ) := fun q ↦ by
            simp_rw [hG_exp q]; exact (hi12 q).add (hD_int_and_le.1 q)
          have hG_le : ∑ q : Fin m, ∫ ξ : Euc d, ρ q ξ * G q ξ ≤
              ((N + 1 : ℕ) : ℝ) * (volume.real K * V ^ 2) := by
            simp_rw [hG_exp]
            have hq : ∀ q, ∫ ξ : Euc d, ((g1 q ξ + g2 q ξ) + g3 q ξ) =
                sobolevVecNormSq k K S * (∫ ξ : Euc d, ρ q ξ) +
                2 * ((∫ ξ : Euc d, ρ q ξ * sobolevVecInner k K S (Φ q ξ)) -
                  sobolevVecInner k K S uEval * (∫ ξ : Euc d, ρ q ξ)) +
                ∫ ξ : Euc d, g3 q ξ := fun q ↦ by
              rw [integral_add (hi12 q) (hD_int_and_le.1 q), integral_add (hi1 q) (hi2 q)]
              dsimp only [g1, g2]
              rw [integral_const_mul, integral_const_mul,
                integral_sub (hinner_S.1 q) ((hρ_int q).const_mul _), integral_const_mul]
            simp_rw [hq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              ← Finset.mul_sum, hinner_S.2, hρ_one, mul_one, sub_self, mul_zero, add_zero]
            push_cast; linarith [hN, hD_int_and_le.2]
          rcases exists_le_of_sum_integral_le ρ G (((N + 1 : ℕ) : ℝ) * (volume.real K * V ^ 2))
            hρ_nonneg hρ_int hρ_one hG_int hG_le with ⟨q_new, ξ_new, hnew⟩
          refine ⟨Fin.cons (α := fun _ ↦ Fin m) q_new qs,
            Fin.cons (α := fun _ ↦ Euc d) ξ_new ξs, ?_⟩
          have hsum : (fun x p ↦ ∑ j : Fin (N + 1),
                (Φ (Fin.cons (α := fun _ ↦ Fin m) q_new qs j)
                  (Fin.cons (α := fun _ ↦ Euc d) ξ_new ξs j) x p - uEval x p)) =
              fun x p ↦ S x p + (Φ q_new ξ_new x p - uEval x p) := funext fun x ↦ funext fun p ↦ by
            rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, S]; ring
          rw [hsum]; exact hnew
    rcases hind n with ⟨qs, ξs, hbound⟩
    let a : Fin n → Fin m → ℝ :=
      fun j p ↦ if p = qs j then V * ((1 + ‖ξs j‖) ^ k)⁻¹ else 0
    refine ⟨a, ξs, fun j ↦ Complex.arg ((u (qs j)).hat (ξs j)), ?_⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hdiff_eq : (fun x p ↦ cosineNetVec n a ξs
          (fun j ↦ Complex.arg ((u (qs j)).hat (ξs j))) x p - uEval x p) =
        fun x p ↦ (1 / (n : ℝ)) * ∑ j : Fin n, (Φ (qs j) (ξs j) x p - uEval x p) := by
      ext x p
      rw [cosineNetVec_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]
      have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * uEval x p) = uEval x p := by field_simp [hn_ne]
      rw [hcancel]; congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a, Φ, barronAtom]; split_ifs <;> ring
    have hS_cd : ∀ p, ContDiff ℝ k
        (fun x ↦ ∑ j : Fin n, (Φ (qs j) (ξs j) x p - uEval x p)) := fun p ↦
      ContDiff.sum fun j _ ↦ (hΦ_cd (qs j) (ξs j) p).sub (hu_cd p)
    have hsq_le : sobolevVecNormSq k K (fun x p ↦ cosineNetVec n a ξs
          (fun j ↦ Complex.arg ((u (qs j)).hat (ξs j))) x p - uEval x p) ≤
        (volume.real K * V ^ 2) / (n : ℝ) := by
      rw [hdiff_eq, sobolevVecNormSq_smul (1 / (n : ℝ)) hS_cd]
      calc (1 / (n : ℝ)) ^ 2 *
              sobolevVecNormSq k K (fun x p ↦ ∑ j : Fin n, (Φ (qs j) (ξs j) x p - uEval x p))
          ≤ (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (volume.real K * V ^ 2)) :=
            mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
        _ = (volume.real K * V ^ 2) / (n : ℝ) := by field_simp [hn_ne]
    rw [sobolevVecNorm_def]
    have hK_nonneg : 0 ≤ volume.real K := ENNReal.toReal_nonneg
    calc Real.sqrt (sobolevVecNormSq k K _)
        ≤ Real.sqrt (volume.real K * V ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          sqrt_le_of_sq_le_div hn (mul_nonneg hK_nonneg (sq_nonneg V)) hsq_le
      _ = Real.sqrt (volume.real K) * V * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_mul hK_nonneg, Real.sqrt_sq hV_pos.le]

/-- **Proposition 3.1** (`prop:nn_apprx_spec_barron`): if `f ∈ 𝓑^k(ℝᵈ)` for `k ∈ ℕ`, then
`f ∈ C^k(ℝᵈ)` and for every compact `K ⊂ ℝᵈ` and `n > 0` there exists a cosine-activated
two-layer neural network `f_n` with `n` hidden neurons such that
`‖f_n - f‖_{H^k(K)} ≤ √|K| · ‖f‖_{𝓑^k} · n^{-1/2}`. -/
theorem prop_nn_apprx_spec_barron {d : ℕ} (k : ℕ) (f : BarronSpace d (k : ℝ))
    {K : Set (Euc d)} (hK : IsCompact K) {n : ℕ} (hn : 0 < n) :
    ContDiff ℝ k f.eval ∧
      ∃ (a : Fin n → ℝ) (w : Fin n → Euc d) (b : Fin n → ℝ),
        sobolevNorm k K (fun x ↦ cosineNet n a w b x - f.eval x) ≤
          Real.sqrt (volume.real K) * ‖f‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hvec := prop_nn_apprx_spec_barron_vec k (fun _ : Fin 1 ↦ f) hK hn
  refine ⟨hvec.1 0, ?_⟩
  rcases hvec.2 with ⟨a, w, b, hb⟩
  refine ⟨fun j ↦ a j 0, w, b, ?_⟩
  have hnorm_eq : sobolevNorm k K (fun x ↦ cosineNet n (fun j ↦ a j 0) w b x - f.eval x) =
      sobolevVecNorm k K (fun x q ↦ cosineNetVec n a w b x q - f.eval x) := by
    rw [sobolevNorm_def, sobolevVecNorm_def, sobolevVecNormSq_def]
    simp [cosineNetVec_eq_cosineNet]
  have hvecNorm : vecNorm (fun _ : Fin 1 ↦ f) = ‖f‖ := by simp [vecNorm_def]
  rw [hnorm_eq, ← hvecNorm]
  exact hb

end Papers.arxiv_2503_18656

end
end
