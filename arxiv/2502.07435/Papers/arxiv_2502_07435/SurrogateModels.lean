module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothé Taminiau, Estelle Massart, Geovani
   Nunes Grapiglia, "Enhancing finite-difference based derivative-free optimization methods with
   machine learning", arXiv:2502.07435, https://arxiv.org/abs/2502.07435. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07435.Defs
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import TauCeti.Analysis.Calculus.Morse.Linearization

import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sobolev Curvature Regularization and Surrogate Models

Formalization of Section 3 and
Appendix Table 1 from Taminiau, Massart, and Grapiglia (2025),
*Enhancing finite-difference-based derivative-free optimization methods with machine learning*
(`arXiv:2502.07435`), together with concrete intended-domain instantiation witnesses.

## Main declarations

- `Papers.arxiv_2502_07435.hessianDiag`: diagonal second partial derivative `[∇²m(x)]_{ll}`
  and its agreement with `TauCeti.hessianOperator`.
- `Papers.arxiv_2502_07435.sobolev_curvature_regularization`: Proposition 3.1,
  showing that when `m` is `C²` and interpolates `f` at `z` and `z + h e_l` for `l = 1, ..., n`,
  the squared gradient-matching residual `‖g_h(z) - ∇m(z)‖₂²` equals
  `(h² / 4) ∑_l [∇²m(z + h ζ_l e_l)]_{ll}²` for some `ζ_1, ..., ζ_n ∈ [0, 1]`.
- `Papers.arxiv_2502_07435.ShallowNNParams`, `Papers.arxiv_2502_07435.shallowNNModel`,
  `Papers.arxiv_2502_07435.logisticSigmoid`, `Papers.arxiv_2502_07435.siluAct`,
  `Papers.arxiv_2502_07435.table1Sigmoid`, `Papers.arxiv_2502_07435.table1Silu`:
  one-hidden-layer neural network surrogates and `C²` smoothness for SoftPlus, Sigmoid, and
  SiLU activations (both standard `-t` and literal Table 1 `+t` forms).
- `Papers.arxiv_2502_07435.RBFParams`, `Papers.arxiv_2502_07435.rbfModel`,
  `Papers.arxiv_2502_07435.gaussianRBFKernel`,
  `Papers.arxiv_2502_07435.multiquadraticRBFKernel`, `Papers.arxiv_2502_07435.cubicRBFKernel`:
  radial basis function surrogates and `C²` smoothness for Gaussian, multiquadratic, and cubic
  kernels.
- `Papers.arxiv_2502_07435.quadratic_objective_assumptions` and
  `Papers.arxiv_2502_07435.gaussianRBF_sobolev_curvature_witness`: concrete non-degenerate
  instantiation witnesses under standard Lean axioms.

## Source correspondence

- `preprint.tex:527-550`:
  Proposition 3.1 (Sobolev learning as curvature regularization).
- `preprint.tex:556-568` and `preprint.tex:705-723`: shallow neural network and RBF surrogate
  families.

## Formalization Notes

- In Appendix Table 1 (`\label{table:otherModel}`, `preprint.tex:713-714`), Sigmoid NN and SiLU NN
  are printed as `[\phi(x)]_i = 1 / (1 + e^{[x]_i})` and `[\phi(x)]_i = [x]_i / (1 + e^{[x]_i})`
  with `+[x]_i` rather than the standard `-[x]_i` exponent. Both the standard `-[x]_i` definitions
  (`logisticSigmoid`, `siluAct`) and the literal printed `+[x]_i` formulas (`table1Sigmoid`,
  `table1Silu`) are formalized and shown to be `C²`.
-/

@[expose] public section

namespace Papers.arxiv_2502_07435

open scoped NNReal InnerProductSpace Topology

/-! ### Diagonal Hessian Entry and Proposition 3.1 -/

/-- Diagonal Hessian entry `[∇²m(x)]_{ll} = D²m(x)(e_l, e_l)` at `x` along coordinate `l`. -/
noncomputable def hessianDiag {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (l : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.single l 1) (EuclideanSpace.single l 1)

theorem hessianDiag_def {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    hessianDiag m x l =
      fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.single l 1) (EuclideanSpace.single l 1) :=
  rfl

/-- For a function `C²` at `x`, `hessianDiag m x l` coincides with the `(l, l)` coordinate of
`TauCeti.hessianOperator m x (EuclideanSpace.single l 1)`. -/
theorem hessianDiag_eq_hessianOperator_apply {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hm : ContDiffAt ℝ 2 m x) (l : Fin n) :
    hessianDiag m x l = TauCeti.hessianOperator m x (EuclideanSpace.single l 1) l :=
  (TauCeti.hessianOperator_single_apply hm l l).symm

/-- Coordinatewise second-order Lagrange Taylor expansion along `t ↦ z + t • (h • e_l)` on
`[0, 1]`. -/
private theorem exists_taylor_coord_remainder {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ContDiff ℝ 2 m) (z : EuclideanSpace ℝ (Fin n)) (h : ℝ) (l : Fin n) :
    ∃ ζ ∈ Set.Icc (0 : ℝ) 1,
      m (z + h • EuclideanSpace.single l 1) - m z -
          h * ⟪gradient m z, EuclideanSpace.single l 1⟫_ℝ =
        (h ^ 2 / 2) * hessianDiag m (z + (h * ζ) • EuclideanSpace.single l 1) l := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single l 1
  let v : EuclideanSpace ℝ (Fin n) := h • e
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z + t • v
  let g : ℝ → ℝ := m ∘ γ
  have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg : ContDiff ℝ 2 g := hm.comp hγ
  obtain ⟨ζ, hζ_oo, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := 1) (n := 1)
      zero_ne_one hg.contDiffOn
  have hζ_cc : ζ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le zero_le_one] at hζ_oo
    exact Set.Ioo_subset_Icc_self hζ_oo
  have h_deriv_γ : ∀ t : ℝ, deriv γ t = v := by
    intro t
    have hd : HasDerivAt γ ((1 : ℝ) • v) t :=
      ((hasDerivAt_id t).smul_const v).const_add z
    simpa using hd.deriv
  have h_deriv_g0 : deriv g 0 = h * ⟪gradient m z, e⟫_ℝ := by
    have hm_diff : DifferentiableAt ℝ m (γ 0) :=
      (hm.differentiable (by decide)).differentiableAt
    have hγ_diff : HasDerivAt γ v 0 := by
      have hd : HasDerivAt γ ((1 : ℝ) • v) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      rwa [one_smul] at hd
    have hg0 : HasDerivAt g (fderiv ℝ m (γ 0) v) 0 :=
      hm_diff.hasFDerivAt.comp_hasDerivAt 0 hγ_diff
    rw [hg0.deriv]
    simp only [γ, zero_smul, add_zero, v, map_smul, smul_eq_mul]
    congr 1
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h_iter2_γ : iteratedDeriv 2 γ ζ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp [funext h_deriv_γ]
  have h_iter2 : iteratedDeriv 2 g ζ = h ^ 2 * hessianDiag m (z + (h * ζ) • e) l := by
    rw [TauCeti.iteratedDeriv_two_comp hm.contDiffAt hγ.contDiffAt, h_iter2_γ]
    simp only [map_zero, add_zero, h_deriv_γ ζ]
    simp only [γ, v, smul_smul, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hessianDiag_def, e]
    ring_nf
  have h_taylor :
      taylorWithinEval g 1 (Set.uIcc 0 1) 0 1 = g 0 + deriv g 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, sub_zero, mul_one,
      iteratedDerivWithin_zero, one_smul, Nat.factorial_one, pow_one,
      iteratedDerivWithin_one, Set.uIcc_of_le zero_le_one]
    congr 1
    exact (hg.differentiable (by decide)).differentiableAt.derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) 0 (Set.left_mem_Icc.mpr zero_le_one))
  refine ⟨ζ, hζ_cc, ?_⟩
  rw [h_taylor, h_deriv_g0, h_iter2] at hrem
  have hg1 : g 1 = m (z + h • e) := by simp [g, γ, v]
  have hg0 : g 0 = m z := by simp [g, γ]
  rw [hg1, hg0] at hrem
  linarith

/-- **Proposition 3.1** (`\label{prop1}`, `preprint.tex:527-550`): if `m : ℝⁿ → ℝ` is `C²` and
interpolates `f` at `z` and at `z + h e_l` for all `l = 1, ..., n` with `h ≠ 0`, then there
exist `ζ_1, ..., ζ_n ∈ [0, 1]` such that
`‖g_h(z) - ∇m(z)‖₂² = (h² / 4) ∑_{l=1}^n [∇²m(z + h ζ_l e_l)]_{ll}²`. -/
theorem sobolev_curvature_regularization {n : ℕ}
    {m f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)} {h : ℝ}
    (hm : ContDiff ℝ 2 m) (hh : h ≠ 0)
    (h0 : m z = f z)
    (hstep : ∀ l : Fin n, m (z + h • EuclideanSpace.single l 1) =
      f (z + h • EuclideanSpace.single l 1)) :
    ∃ ζ : Fin n → ℝ, (∀ l, ζ l ∈ Set.Icc (0 : ℝ) 1) ∧
      ‖fwdDiffGrad f h z - gradient m z‖ ^ 2 =
        (h ^ 2 / 4) * ∑ l : Fin n,
          (hessianDiag m (z + (h * ζ l) • EuclideanSpace.single l 1) l) ^ 2 := by
  classical
  choose ζ hζ_mem hζ_eq using fun l : Fin n ↦ exists_taylor_coord_remainder hm z h l
  refine ⟨ζ, hζ_mem, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcoord :
      (fwdDiffGrad f h z - gradient m z) l =
        (h / 2) * hessianDiag m (z + (h * ζ l) • EuclideanSpace.single l 1) l := by
    have hinner : ⟪gradient m z, EuclideanSpace.single l 1⟫_ℝ = gradient m z l := by
      rw [EuclideanSpace.inner_single_right]
      simp
    have hrel := hζ_eq l
    rw [hinner] at hrel
    simp only [PiLp.sub_apply, fwdDiffGrad_apply, ← hstep l, ← h0]
    field_simp [hh] at hrel ⊢
    linarith
  rw [Real.norm_eq_abs, sq_abs, hcoord]
  ring

/-! ### Shallow Neural Network Surrogates -/

/-- Parameters `θ = (W₁, b₁, W₂, b₂)` of a one-hidden-layer shallow neural network
(`preprint.tex:558-561`) with input dimension `n` and hidden width `q`. -/
structure ShallowNNParams (n q : ℕ) where
  /-- Input-to-hidden weight rows `W₁ ∈ ℝ^{q × n}`. -/
  W₁ : Fin q → EuclideanSpace ℝ (Fin n)
  /-- Hidden layer bias vector `b₁ ∈ ℝ^q`. -/
  b₁ : Fin q → ℝ
  /-- Hidden-to-output weight vector `W₂ ∈ ℝ^q`. -/
  W₂ : Fin q → ℝ
  /-- Scalar output bias `b₂ ∈ ℝ`. -/
  b₂ : ℝ

/-- One-hidden-layer neural network surrogate
`m_θ(x) = ∑_{j=1}^q [W₂]_j φ(⟪[W₁]_j, x⟫ + [b₁]_j) + b₂`
(`\label{eq:nnModel}`, `preprint.tex:559`). -/
noncomputable def shallowNNModel {n q : ℕ} (act : ℝ → ℝ) (θ : ShallowNNParams n q)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin q, θ.W₂ j * act (⟪θ.W₁ j, x⟫_ℝ + θ.b₁ j)) + θ.b₂

theorem shallowNNModel_def {n q : ℕ} (act : ℝ → ℝ) (θ : ShallowNNParams n q)
    (x : EuclideanSpace ℝ (Fin n)) :
    shallowNNModel act θ x =
      (∑ j : Fin q, θ.W₂ j * act (⟪θ.W₁ j, x⟫_ℝ + θ.b₁ j)) + θ.b₂ :=
  rfl

/-- Standard logistic sigmoid activation `σ(t) = (1 + exp(-t))⁻¹` (intended form of Sigmoid NN
in `\label{table:otherModel}`, where `preprint.tex:713` omits the minus sign in the exponent). -/
noncomputable def logisticSigmoid (t : ℝ) : ℝ :=
  1 / (1 + Real.exp (-t))

theorem logisticSigmoid_def (t : ℝ) : logisticSigmoid t = 1 / (1 + Real.exp (-t)) :=
  rfl

/-- Standard Sigmoid Linear Unit (SiLU) activation `silu(t) = t / (1 + exp(-t))` (intended form of
SiLU NN in `\label{table:otherModel}`, where `preprint.tex:714` omits the minus sign). -/
noncomputable def siluAct (t : ℝ) : ℝ :=
  t / (1 + Real.exp (-t))

theorem siluAct_def (t : ℝ) : siluAct t = t / (1 + Real.exp (-t)) :=
  rfl

/-- Literal printed Table 1 Sigmoid expression `t ↦ 1 / (1 + exp(t))` (`preprint.tex:713`). -/
noncomputable def table1Sigmoid (t : ℝ) : ℝ :=
  1 / (1 + Real.exp t)

theorem table1Sigmoid_def (t : ℝ) : table1Sigmoid t = 1 / (1 + Real.exp t) :=
  rfl

/-- Literal printed Table 1 SiLU expression `t ↦ t / (1 + exp(t))` (`preprint.tex:714`). -/
noncomputable def table1Silu (t : ℝ) : ℝ :=
  t / (1 + Real.exp t)

theorem table1Silu_def (t : ℝ) : table1Silu t = t / (1 + Real.exp t) :=
  rfl

/-- Any shallow neural network with a `C²` activation function defines a `C²` surrogate on `ℝⁿ`. -/
theorem contDiff_shallowNNModel {n q : ℕ} {act : ℝ → ℝ} (hact : ContDiff ℝ 2 act)
    (θ : ShallowNNParams n q) :
    ContDiff ℝ 2 (shallowNNModel act θ) := by
  unfold shallowNNModel
  refine (ContDiff.sum fun j _ ↦ ?_).add contDiff_const
  have hlin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪θ.W₁ j, x⟫_ℝ + θ.b₁ j) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (θ.W₁ j)).contDiff.add contDiff_const
  exact contDiff_const.mul (hact.comp hlin)

/-- The SoftPlus activation `t ↦ log(1 + exp(t))` is `C²` on `ℝ`. -/
theorem contDiff_softplus : ContDiff ℝ 2 Real.softplus := by
  have h_eq : Real.softplus = fun t : ℝ ↦ Real.log (1 + Real.exp t) := funext Real.softplus_def
  rw [h_eq]
  exact ((contDiff_const.add Real.contDiff_exp).log fun t ↦ by positivity).of_le le_top

/-- The logistic sigmoid activation `t ↦ 1 / (1 + exp(-t))` is `C²` on `ℝ`. -/
theorem contDiff_logisticSigmoid : ContDiff ℝ 2 logisticSigmoid := by
  unfold logisticSigmoid
  have hden : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ 1 + Real.exp (-t)) :=
    contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)
  exact (contDiff_const.div hden fun t ↦ by positivity).of_le le_top

/-- The SiLU activation `t ↦ t / (1 + exp(-t))` is `C²` on `ℝ`. -/
theorem contDiff_siluAct : ContDiff ℝ 2 siluAct := by
  unfold siluAct
  have hden : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ 1 + Real.exp (-t)) :=
    contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)
  exact (contDiff_id.div hden fun t ↦ by positivity).of_le le_top

/-- The literal Table 1 sigmoid expression `t ↦ 1 / (1 + exp(t))` is `C²` on `ℝ`. -/
theorem contDiff_table1Sigmoid : ContDiff ℝ 2 table1Sigmoid := by
  unfold table1Sigmoid
  have hden : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ 1 + Real.exp t) :=
    contDiff_const.add Real.contDiff_exp
  exact (contDiff_const.div hden fun t ↦ by positivity).of_le le_top

/-- The literal Table 1 SiLU expression `t ↦ t / (1 + exp(t))` is `C²` on `ℝ`. -/
theorem contDiff_table1Silu : ContDiff ℝ 2 table1Silu := by
  unfold table1Silu
  have hden : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ 1 + Real.exp t) :=
    contDiff_const.add Real.contDiff_exp
  exact (contDiff_id.div hden fun t ↦ by positivity).of_le le_top

/-- Shallow neural network surrogates with SoftPlus activation are `C²`. -/
theorem contDiff_softplusNN {n q : ℕ} (θ : ShallowNNParams n q) :
    ContDiff ℝ 2 (shallowNNModel Real.softplus θ) :=
  contDiff_shallowNNModel contDiff_softplus θ

/-- Shallow neural network surrogates with standard sigmoid activation are `C²`. -/
theorem contDiff_sigmoidNN {n q : ℕ} (θ : ShallowNNParams n q) :
    ContDiff ℝ 2 (shallowNNModel logisticSigmoid θ) :=
  contDiff_shallowNNModel contDiff_logisticSigmoid θ

/-- Shallow neural network surrogates with standard SiLU activation are `C²`. -/
theorem contDiff_siluNN {n q : ℕ} (θ : ShallowNNParams n q) :
    ContDiff ℝ 2 (shallowNNModel siluAct θ) :=
  contDiff_shallowNNModel contDiff_siluAct θ

/-- Shallow neural network surrogates with literal Table 1 sigmoid `t ↦ 1 / (1 + exp(t))`
are `C²`. -/
theorem contDiff_table1SigmoidNN {n q : ℕ} (θ : ShallowNNParams n q) :
    ContDiff ℝ 2 (shallowNNModel table1Sigmoid θ) :=
  contDiff_shallowNNModel contDiff_table1Sigmoid θ

/-- Shallow neural network surrogates with literal Table 1 SiLU `t ↦ t / (1 + exp(t))`
are `C²`. -/
theorem contDiff_table1SiluNN {n q : ℕ} (θ : ShallowNNParams n q) :
    ContDiff ℝ 2 (shallowNNModel table1Silu θ) :=
  contDiff_shallowNNModel contDiff_table1Silu θ

/-! ### Radial Basis Function Surrogates -/

/-- Parameters `θ = (y, α, β, δ)` of a radial basis function (RBF) surrogate model
(`\label{eq:rbf}`, `preprint.tex:564-567`) with `N` centers in `ℝⁿ`. -/
structure RBFParams (n N : ℕ) where
  /-- Kernel centers `y_1, ..., y_N ∈ ℝⁿ`. -/
  centers : Fin N → EuclideanSpace ℝ (Fin n)
  /-- Kernel weights `α_1, ..., α_N ∈ ℝ`. -/
  weights : Fin N → ℝ
  /-- Linear tail vector `β ∈ ℝⁿ`. -/
  linear : EuclideanSpace ℝ (Fin n)
  /-- Constant offset `δ ∈ ℝ`. -/
  bias : ℝ

/-- Radial basis function surrogate `m_θ(x) = ∑_{i=1}^N α_i ψ(‖x - y_i‖₂) + ⟪β, x⟫ + δ`
(`\label{eq:rbf}`, `preprint.tex:565`). -/
noncomputable def rbfModel {n N : ℕ} (ψ : ℝ → ℝ) (θ : RBFParams n N)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin N, θ.weights i * ψ ‖x - θ.centers i‖) + ⟪θ.linear, x⟫_ℝ + θ.bias

theorem rbfModel_def {n N : ℕ} (ψ : ℝ → ℝ) (θ : RBFParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    rbfModel ψ θ x =
      (∑ i : Fin N, θ.weights i * ψ ‖x - θ.centers i‖) + ⟪θ.linear, x⟫_ℝ + θ.bias :=
  rfl

/-- Gaussian radial basis kernel `ψ(r) = exp(-r²)`. -/
noncomputable def gaussianRBFKernel (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2)

theorem gaussianRBFKernel_def (r : ℝ) : gaussianRBFKernel r = Real.exp (-r ^ 2) :=
  rfl

/-- Multiquadratic radial basis kernel `ψ(r) = -√(1 + r²)`. -/
noncomputable def multiquadraticRBFKernel (r : ℝ) : ℝ :=
  -Real.sqrt (1 + r ^ 2)

theorem multiquadraticRBFKernel_def (r : ℝ) :
    multiquadraticRBFKernel r = -Real.sqrt (1 + r ^ 2) :=
  rfl

/-- Cubic radial basis kernel `ψ(r) = r³`. -/
def cubicRBFKernel (r : ℝ) : ℝ :=
  r ^ 3

theorem cubicRBFKernel_def (r : ℝ) : cubicRBFKernel r = r ^ 3 :=
  rfl

/-- If `x ↦ ψ ‖x - c‖` is `C²` for every center `c`, then `rbfModel ψ θ` is `C²`. -/
theorem contDiff_rbfModel_of_radial {n N : ℕ} {ψ : ℝ → ℝ}
    (hψ : ∀ c : EuclideanSpace ℝ (Fin n), ContDiff ℝ 2 (fun x ↦ ψ ‖x - c‖))
    (θ : RBFParams n N) :
    ContDiff ℝ 2 (rbfModel ψ θ) := by
  unfold rbfModel
  have hlin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪θ.linear, x⟫_ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) θ.linear).contDiff
  exact ((ContDiff.sum fun i _ ↦ contDiff_const.mul (hψ (θ.centers i))).add hlin).add contDiff_const

private theorem contDiff_norm_sq_sub {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - c‖ ^ 2) := by
  have h_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - c‖ ^ 2) =
      fun x ↦ ⟪x - c, x - c⟫_ℝ := funext fun x ↦ (real_inner_self_eq_norm_sq (x - c)).symm
  rw [h_eq]
  exact ContDiff.inner (𝕜 := ℝ) (contDiff_id.sub contDiff_const) (contDiff_id.sub contDiff_const)

private theorem hasFDerivAt_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v) v := by
  have h_eq : (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) =
      fun u ↦ ⟪u, u⟫_ℝ := funext fun u ↦ (real_inner_self_eq_norm_sq u).symm
  rw [h_eq]
  refine (HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id v) (hasFDerivAt_id v)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [real_inner_comm, two_mul]

/-- Gaussian RBF surrogate models are `C²` on `ℝⁿ`. -/
theorem contDiff_gaussianRBF {n N : ℕ} (θ : RBFParams n N) :
    ContDiff ℝ 2 (rbfModel gaussianRBFKernel θ) := by
  refine contDiff_rbfModel_of_radial (fun c ↦ ?_) θ
  simpa [gaussianRBFKernel_def] using (contDiff_norm_sq_sub c).neg.exp.of_le le_top

/-- Multiquadratic RBF surrogate models are `C²` on `ℝⁿ`. -/
theorem contDiff_multiquadraticRBF {n N : ℕ} (θ : RBFParams n N) :
    ContDiff ℝ 2 (rbfModel multiquadraticRBFKernel θ) := by
  refine contDiff_rbfModel_of_radial (fun c ↦ ?_) θ
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖x - c‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq_sub c)
  have hpos : ∀ x : EuclideanSpace ℝ (Fin n), 1 + ‖x - c‖ ^ 2 ≠ 0 := fun x ↦ by positivity
  simpa [multiquadraticRBFKernel_def] using (h1.sqrt hpos).neg.of_le le_top

private noncomputable def radialLinearDeriv {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ‖v‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
    ‖v‖⁻¹ • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).smulRight v)

private theorem hasFDerivAt_norm_smul_self {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ • u) (radialLinearDeriv v) v := by
  by_cases hv : v = 0
  · subst hv
    have h0 : radialLinearDeriv (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
      ContinuousLinearMap.ext fun w ↦ by simp [radialLinearDeriv]
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero]
    have h_o : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ • h) =o[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
        (fun h ↦ h) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hc] with h hh
      rw [mem_ball_zero_iff] at hh
      rw [norm_smul, Real.norm_eq_abs, abs_norm]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    simpa using h_o
  · have hnorm_sqrt : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ √(‖u‖ ^ 2))
        ((1 / (2 * √(‖v‖ ^ 2))) •
          ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v)) v :=
      (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))).comp_hasFDerivAt v
        (hasFDerivAt_norm_sq v)
    have hnorm_fun : (fun u : EuclideanSpace ℝ (Fin n) ↦ √(‖u‖ ^ 2)) = fun u ↦ ‖u‖ :=
      funext fun u ↦ Real.sqrt_sq (norm_nonneg u)
    have hnorm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖)
        ((2 * ‖v‖)⁻¹ • ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v)) v := by
      rw [hnorm_fun, Real.sqrt_sq (norm_nonneg v), one_div] at hnorm_sqrt
      exact hnorm_sqrt
    have hprod := hnorm.smul (hasFDerivAt_id v)
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp only [radialLinearDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, smul_smul, id_eq]
    congr 1
    refine congrArg (fun c : ℝ ↦ c • v) ?_
    simp only [smul_eq_mul]
    field_simp [hnorm_ne]

private theorem contDiff_norm_smul_self {n : ℕ} :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ • u) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_norm_smul_self u).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ • u) = radialLinearDeriv :=
    funext fun u ↦ (hasFDerivAt_norm_smul_self u).fderiv
  rw [hfderiv, continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun u hu ↦ ?_⟩
    rw [dist_zero_right] at hu
    have h0 : radialLinearDeriv (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
      ContinuousLinearMap.ext fun w ↦ by simp [radialLinearDeriv]
    rw [h0, dist_zero_right]
    have hbound : ‖radialLinearDeriv u‖ ≤ 2 * ‖u‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      by_cases hu0 : u = 0
      · subst hu0
        simp [radialLinearDeriv]
      · have hunorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
        calc ‖radialLinearDeriv u w‖
            ≤ ‖‖u‖ • w‖ +
                ‖‖u‖⁻¹ • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).smulRight
                  u w)‖ := norm_add_le _ _
          _ = ‖u‖ * ‖w‖ + ‖u‖⁻¹ * (|⟪u, w⟫_ℝ| * ‖u‖) := by
              simp [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.smulRight_apply,
                InnerProductSpace.toDual_apply_apply]
          _ ≤ ‖u‖ * ‖w‖ + ‖u‖⁻¹ * ((‖u‖ * ‖w‖) * ‖u‖) := by
              gcongr
              exact abs_real_inner_le_norm u w
          _ = (2 * ‖u‖) * ‖w‖ := by
              field_simp [hunorm]
              ring
    linarith
  · have hnorm_cont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖) := continuous_norm
    have hinv_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖⁻¹) v :=
      hnorm_cont.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)
    have hpart1 : ContinuousAt
        (fun u : EuclideanSpace ℝ (Fin n) ↦
          ‖u‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v :=
      hnorm_cont.continuousAt.smul continuousAt_const
    have hdual_cont : ContinuousAt
        (fun u : EuclideanSpace ℝ (Fin n) ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).smulRight u) v := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let B : ℝ := 2 * ‖v‖ + 1
      have hB : 0 < B := by positivity
      refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun u hu ↦ ?_⟩
      rw [lt_min_iff, dist_eq_norm] at hu
      rw [dist_eq_norm]
      have hu_norm : ‖u‖ ≤ ‖v‖ + 1 := by
        calc ‖u‖ = ‖(u - v) + v‖ := congrArg norm (sub_add_cancel u v).symm
          _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
          _ ≤ ‖v‖ + 1 := by linarith [hu.1]
      have hop : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).smulRight u -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).smulRight v‖ ≤
            B * ‖u - v‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        have hdecomp : ⟪u, w⟫_ℝ • u - ⟪v, w⟫_ℝ • v =
            ⟪u - v, w⟫_ℝ • u + ⟪v, w⟫_ℝ • (u - v) := by
          rw [inner_sub_left, sub_smul, smul_sub]
          abel
        calc ‖((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).smulRight u -
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).smulRight v) w‖
            = ‖⟪u, w⟫_ℝ • u - ⟪v, w⟫_ℝ • v‖ := by
                simp [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]
          _ = ‖⟪u - v, w⟫_ℝ • u + ⟪v, w⟫_ℝ • (u - v)‖ := by rw [hdecomp]
          _ ≤ ‖⟪u - v, w⟫_ℝ • u‖ + ‖⟪v, w⟫_ℝ • (u - v)‖ := norm_add_le _ _
          _ = |⟪u - v, w⟫_ℝ| * ‖u‖ + |⟪v, w⟫_ℝ| * ‖u - v‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ (‖u - v‖ * ‖w‖) * ‖u‖ + (‖v‖ * ‖w‖) * ‖u - v‖ := by
              gcongr
              · exact abs_real_inner_le_norm (u - v) w
              · exact abs_real_inner_le_norm v w
          _ = (‖u‖ + ‖v‖) * ‖u - v‖ * ‖w‖ := by ring
          _ ≤ (B * ‖u - v‖) * ‖w‖ := by
              have hle : ‖u‖ + ‖v‖ ≤ B := by dsimp [B]; linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _)
      calc ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).smulRight u -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).smulRight v‖
          ≤ B * ‖u - v‖ := hop
        _ < B * (ε / B) := mul_lt_mul_of_pos_left hu.2 hB
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hB)
    exact hpart1.add (hinv_cont.smul hdual_cont)

/-- Cubic RBF surrogate models `m_θ(x) = ∑ α_i ‖x - y_i‖³ + ⟪β, x⟫ + δ` are `C²` on `ℝⁿ`. -/
theorem contDiff_cubicRBF {n N : ℕ} (θ : RBFParams n N) :
    ContDiff ℝ 2 (rbfModel cubicRBFKernel θ) := by
  refine contDiff_rbfModel_of_radial (fun c ↦ ?_) θ
  simp only [cubicRBFKernel_def]
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 3)
        ((3 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (‖x - c‖ • (x - c))) x := by
    intro x
    by_cases hx : x = c
    · subst hx
      have h0 : ((3 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (‖x - x‖ • (x - x))) = 0 := by simp
      rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero]
      have h_o : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖x + h - x‖ ^ 3) =o[𝓝 0] (fun h ↦ h) := by
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
          (Real.sqrt_pos.mpr hε)] with h hh
        rw [mem_ball_zero_iff] at hh
        simp only [add_sub_cancel_left, Real.norm_eq_abs, abs_pow, abs_norm]
        have hsq : ‖h‖ ^ 2 ≤ ε := by
          have h1 : ‖h‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
            pow_lt_pow_left₀ hh (norm_nonneg h) (by decide)
          rw [Real.sq_sqrt hε.le] at h1
          exact h1.le
        calc ‖h‖ ^ 3 = ‖h‖ ^ 2 * ‖h‖ := by ring
          _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg h)
      simpa using h_o
    · have hne : x - c ≠ 0 := sub_ne_zero.mpr hx
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - c)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_id x).sub_const c
      have hsq_comp : HasFDerivAt ((fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) ∘ fun y ↦ y - c)
          ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - c)) x := by
        simpa using (hasFDerivAt_norm_sq (x - c)).comp x hsub
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2)
          ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - c)) x := hsq_comp
      have hnorm_sqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y - c‖ ^ 2))
          ((1 / (2 * √(‖x - c‖ ^ 2))) •
            ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - c))) x :=
        (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).comp_hasFDerivAt x hsq
      have hnorm_fun : (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y - c‖ ^ 2)) =
          fun y ↦ ‖y - c‖ :=
        funext fun y ↦ Real.sqrt_sq (norm_nonneg (y - c))
      have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖)
          ((2 * ‖x - c‖)⁻¹ •
            ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - c))) x := by
        rw [hnorm_fun, Real.sqrt_sq (norm_nonneg (x - c)), one_div] at hnorm_sqrt
        exact hnorm_sqrt
      have hpow_comp :
          HasFDerivAt ((fun r : ℝ ↦ r ^ 3) ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖)
            (((3 : ℝ) * ‖x - c‖ ^ 2) •
              ((2 * ‖x - c‖)⁻¹ •
                ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - c)))) x :=
        (hasDerivAt_pow 3 ‖x - c‖).comp_hasFDerivAt x hnorm
      have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 3)
          (((3 : ℝ) * ‖x - c‖ ^ 2) •
            ((2 * ‖x - c‖)⁻¹ •
              ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - c)))) x :=
        hpow_comp
      refine hpow.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      have hnorm_ne : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, smul_eq_mul]
      field_simp [hnorm_ne]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hderiv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 3) =
      fun x ↦ (3 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (‖x - c‖ • (x - c)) :=
    funext fun x ↦ (hderiv x).fderiv
  rw [hfderiv]
  have hcomp : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - c‖ • (x - c)) :=
    contDiff_norm_smul_self.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const (c := (3 : ℝ))).smul
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).contDiff.comp hcomp)

/-! ### Concrete Intended-Domain Instantiation Witnesses -/

/-- The convex quadratic objective `f(x) = (1/2) ‖x‖₂²` on `ℝⁿ` satisfies both standing
assumptions of the paper: `IsBoundedBelowBy f 0` (Assumption A1) and `HasLipschitzGradient f 1`
(Assumption A2). -/
theorem quadratic_objective_assumptions {n : ℕ} :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    IsBoundedBelowBy f 0 ∧ HasLipschitzGradient f 1 := by
  intro f
  refine ⟨fun x ↦ by dsimp [f]; positivity, ?_⟩
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), HasGradientAt f x x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_norm_sq x).const_mul (1 / 2 : ℝ) |>.congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp
  refine ⟨fun x ↦ (hgrad x).differentiableAt, ?_⟩
  have hgrad_eq : gradient f = id := funext fun x ↦ (hgrad x).gradient
  rw [hgrad_eq]
  exact LipschitzWith.id

/-- Concrete non-degenerate witness instantiating Proposition 3.1
(`sobolev_curvature_regularization`) on a nonzero Gaussian RBF surrogate `m` interpolating
`f(x) = (1/2) ‖x‖₂²` at `z = 0` and `z + h e_0` (`h = 1`) on `ℝ¹`. -/
theorem gaussianRBF_sobolev_curvature_witness :
    ∃ θ : RBFParams 1 1, θ.weights 0 ≠ 0 ∧
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin 1) → ℝ := rbfModel gaussianRBFKernel θ
      let z : EuclideanSpace ℝ (Fin 1) := 0
      let h : ℝ := 1
      m z = f z ∧
        (∀ l : Fin 1, m (z + h • EuclideanSpace.single l 1) =
          f (z + h • EuclideanSpace.single l 1)) ∧
        ∃ ζ : Fin 1 → ℝ, (∀ l, ζ l ∈ Set.Icc (0 : ℝ) 1) ∧
          ‖fwdDiffGrad f h z - gradient m z‖ ^ 2 =
            (h ^ 2 / 4) * ∑ l : Fin 1,
              (hessianDiag m (z + (h * ζ l) • EuclideanSpace.single l 1) l) ^ 2 := by
  let α : ℝ := 1 / (2 * (Real.exp (-1) - 1))
  let θ : RBFParams 1 1 := ⟨fun _ ↦ 0, fun _ ↦ α, 0, -α⟩
  have hexp_ne : Real.exp (-1) - 1 ≠ 0 := by
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hα : α ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hexp_ne)
  refine ⟨θ, hα, ?_⟩
  intro f m z h
  have h0 : m z = f z := by
    simp [m, f, z, θ, rbfModel_def, gaussianRBFKernel_def]
  have hstep : ∀ l : Fin 1,
      m (z + h • EuclideanSpace.single l 1) = f (z + h • EuclideanSpace.single l 1) := by
    intro l
    fin_cases l
    have hnorm_sq : ‖(EuclideanSpace.single (⟨0, Nat.zero_lt_one⟩ : Fin 1) (1 : ℝ))‖ ^ 2 = 1 := by
      simp
    simp only [m, f, z, h, θ, rbfModel_def, gaussianRBFKernel_def, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, sub_zero, zero_add, one_smul,
      inner_zero_left, add_zero, hnorm_sq]
    dsimp [α]
    field_simp [hexp_ne]
    ring
  exact ⟨h0, hstep, sobolev_curvature_regularization (contDiff_gaussianRBF θ) one_ne_zero h0 hstep⟩

/-- Concrete non-degenerate `n = 2` witness instantiating `RBFParams 2 3` and Proposition 3.1
(`sobolev_curvature_regularization`) on a Gaussian RBF surrogate with nonzero weights
interpolating `f(x) = (1/2) ‖x‖₂²` at `z = 0`, `z + e₀`, and `z + e₁`. -/
theorem gaussianRBF_dim2_sobolev_curvature_witness :
    ∃ θ : RBFParams 2 3, θ.weights 1 ≠ 0 ∧ θ.weights 2 ≠ 0 ∧
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin 2) → ℝ := rbfModel gaussianRBFKernel θ
      let z : EuclideanSpace ℝ (Fin 2) := 0
      let h : ℝ := 1
      m z = f z ∧
        (∀ l : Fin 2, m (z + h • EuclideanSpace.single l 1) =
          f (z + h • EuclideanSpace.single l 1)) ∧
        ∃ ζ : Fin 2 → ℝ, (∀ l, ζ l ∈ Set.Icc (0 : ℝ) 1) ∧
          ‖fwdDiffGrad f h z - gradient m z‖ ^ 2 =
            (h ^ 2 / 4) * ∑ l : Fin 2,
              (hessianDiag m (z + (h * ζ l) • EuclideanSpace.single l 1) l) ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let centers : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, e₁]
  let c : ℝ := 1 - Real.exp (-1)
  have hc_pos : 0 < c := by
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [c]; linarith
  let b : ℝ := 1 / (2 * c ^ 2)
  have hb_ne : b ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc_pos.ne'))
  let weights : Fin 3 → ℝ := ![0, b, b]
  let θ : RBFParams 2 3 := ⟨centers, weights, 0, -2 * b * Real.exp (-1)⟩
  refine ⟨θ, hb_ne, hb_ne, ?_⟩
  intro f m z h
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have hnorm_e₁ : ‖e₁‖ ^ 2 = 1 := by simp [e₁]
  have hnorm_e₀_e₁ : ‖e₀ - e₁‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₀, e₁]
    norm_num
  have hnorm_e₁_e₀ : ‖e₁ - e₀‖ ^ 2 = 2 := by
    rw [norm_sub_rev]; exact hnorm_e₀_e₁
  have hexp2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hc0 : θ.centers 0 = 0 := rfl
  have hc1 : θ.centers 1 = e₀ := rfl
  have hc2 : θ.centers 2 = e₁ := rfl
  have hw0 : θ.weights 0 = 0 := rfl
  have hw1 : θ.weights 1 = b := rfl
  have hw2 : θ.weights 2 = b := rfl
  have hlin : θ.linear = 0 := rfl
  have hbias : θ.bias = -2 * b * Real.exp (-1) := rfl
  have h0 : m z = f z := by
    simp only [m, f, z, rbfModel_def, gaussianRBFKernel_def, Fin.sum_univ_three,
      hc0, hc1, hc2, hw0, hw1, hw2, hlin, hbias, norm_zero,
      zero_pow (by decide : 2 ≠ 0), neg_zero, Real.exp_zero, zero_sub, norm_neg,
      hnorm_e₀, hnorm_e₁, inner_zero_left]
    ring
  have hstep : ∀ l : Fin 2,
      m (z + h • EuclideanSpace.single l 1) = f (z + h • EuclideanSpace.single l 1) := by
    intro l
    fin_cases l
    · have hs0 : (EuclideanSpace.single (⟨0, Nat.zero_lt_two⟩ : Fin 2) (1 : ℝ)) = e₀ := rfl
      simp only [m, f, z, h, rbfModel_def, gaussianRBFKernel_def, Fin.sum_univ_three,
        hc0, hc1, hc2, hw0, hw1, hw2, hlin, hbias, zero_add, one_smul, hs0, sub_zero,
        sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, Real.exp_zero,
        hnorm_e₀, hnorm_e₀_e₁, inner_zero_left, hexp2]
      dsimp [b]
      field_simp [hc_pos.ne']
      dsimp [c]
      ring
    · have hs1 : (EuclideanSpace.single (⟨1, Nat.one_lt_two⟩ : Fin 2) (1 : ℝ)) = e₁ := rfl
      simp only [m, f, z, h, rbfModel_def, gaussianRBFKernel_def, Fin.sum_univ_three,
        hc0, hc1, hc2, hw0, hw1, hw2, hlin, hbias, zero_add, one_smul, hs1, sub_zero,
        sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, Real.exp_zero,
        hnorm_e₁, hnorm_e₁_e₀, inner_zero_left, hexp2]
      dsimp [b]
      field_simp [hc_pos.ne']
      dsimp [c]
      ring
  exact ⟨h0, hstep, sobolev_curvature_regularization (contDiff_gaussianRBF θ) one_ne_zero h0 hstep⟩

/-- Concrete non-degenerate `n = 2` witness instantiating `ShallowNNParams 2 2` and
Proposition 3.1 (`sobolev_curvature_regularization`) on a SoftPlus shallow neural network
surrogate with nonzero weights interpolating `f(x) = (1/2) ‖x‖₂²` at `z = 0`, `z + e₀`, and
`z + e₁`. -/
theorem softplusNN_dim2_sobolev_curvature_witness :
    ∃ θ : ShallowNNParams 2 2, θ.W₂ 0 ≠ 0 ∧ θ.W₂ 1 ≠ 0 ∧
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin 2) → ℝ := shallowNNModel Real.softplus θ
      let z : EuclideanSpace ℝ (Fin 2) := 0
      let h : ℝ := 1
      m z = f z ∧
        (∀ l : Fin 2, m (z + h • EuclideanSpace.single l 1) =
          f (z + h • EuclideanSpace.single l 1)) ∧
        ∃ ζ : Fin 2 → ℝ, (∀ l, ζ l ∈ Set.Icc (0 : ℝ) 1) ∧
          ‖fwdDiffGrad f h z - gradient m z‖ ^ 2 =
            (h ^ 2 / 4) * ∑ l : Fin 2,
              (hessianDiag m (z + (h * ζ l) • EuclideanSpace.single l 1) l) ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let dAct : ℝ := Real.softplus 1 - Real.softplus 0
  have hdAct_pos : 0 < dAct := by
    dsimp [dAct]
    rw [Real.softplus_def, Real.softplus_def]
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hlog : Real.log (1 + Real.exp 0) < Real.log (1 + Real.exp 1) :=
      Real.log_lt_log (by positivity) (by linarith [Real.exp_zero])
    linarith [hlog]
  let w : ℝ := 1 / (2 * dAct)
  have hw_ne : w ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hdAct_pos.ne')
  let θ : ShallowNNParams 2 2 := ⟨![e₀, e₁], 0, ![w, w], -2 * w * Real.softplus 0⟩
  refine ⟨θ, hw_ne, hw_ne, ?_⟩
  intro f m z h
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have hnorm_e₁ : ‖e₁‖ ^ 2 = 1 := by simp [e₁]
  have hW₁0 : θ.W₁ 0 = e₀ := rfl
  have hW₁1 : θ.W₁ 1 = e₁ := rfl
  have hW₂0 : θ.W₂ 0 = w := rfl
  have hW₂1 : θ.W₂ 1 = w := rfl
  have hb₁ : θ.b₁ = 0 := rfl
  have hb₂ : θ.b₂ = -2 * w * Real.softplus 0 := rfl
  have h0 : m z = f z := by
    simp only [m, f, z, shallowNNModel_def, Fin.sum_univ_two, hW₂0, hW₂1, hb₁, hb₂,
      Pi.zero_apply, inner_zero_right, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    ring
  have hstep : ∀ l : Fin 2,
      m (z + h • EuclideanSpace.single l 1) = f (z + h • EuclideanSpace.single l 1) := by
    intro l
    fin_cases l
    · have hs0 : (EuclideanSpace.single (⟨0, Nat.zero_lt_two⟩ : Fin 2) (1 : ℝ)) = e₀ := rfl
      simp only [m, f, z, h, shallowNNModel_def, Fin.sum_univ_two, hW₁0, hW₁1, hW₂0, hW₂1, hb₁, hb₂,
        Pi.zero_apply, zero_add, one_smul, add_zero, hs0, he₀₀, he₁₀, hnorm_e₀]
      dsimp [w]
      field_simp [hdAct_pos.ne']
      dsimp [dAct]
      ring
    · have hs1 : (EuclideanSpace.single (⟨1, Nat.one_lt_two⟩ : Fin 2) (1 : ℝ)) = e₁ := rfl
      simp only [m, f, z, h, shallowNNModel_def, Fin.sum_univ_two, hW₁0, hW₁1, hW₂0, hW₂1, hb₁, hb₂,
        Pi.zero_apply, zero_add, one_smul, add_zero, hs1, he₀₁, he₁₁, hnorm_e₁]
      dsimp [w]
      field_simp [hdAct_pos.ne']
      dsimp [dAct]
      ring
  exact ⟨h0, hstep, sobolev_curvature_regularization (contDiff_softplusNN θ) one_ne_zero h0 hstep⟩

end Papers.arxiv_2502_07435
