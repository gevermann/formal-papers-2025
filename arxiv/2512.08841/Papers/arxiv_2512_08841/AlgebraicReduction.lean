module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08841.LagrangianContinuum
public import Papers.arxiv_2512_08841.SpaceTimeBasis

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Reduction of the Space-Time Variational Formulation

This module formalizes (under standard Lean axioms) Section 5 of Mukthesh Mahadev and Marc
Gerritsma, *"Space-time discretization for barotropic flow stemming from a multisymplectic
variational formulation"*, `arXiv:2512.08841v1`: the exact algebraic reduction of the continuous
gauge-pressure weak formulation on `[-1, 1]^3` to the discrete square block-matrix system.

## Main declarations

- **Incidence and temporal trace matrices**: `spaceTimeEx`, `spaceTimeEy`, `spaceTimeEt`,
  `temporalTraceInit`, `temporalTraceFinal`, `boundaryTracePairing_eq_temporalTrace`.
- **Pressure-weighted edge matrix and discrete Piola–Kirchhoff operator**: `pressureEdgeMatrix`,
  `discretePKMatrix`, `discreteGrad2DMatrix`, `spaceTimeRefIntegral_pkStress_x`,
  `spaceTimeRefIntegral_pkStress_y`, `spaceTimeRefIntegral_pkStress_matInner`,
  `transpose_discretePKMatrix`, `dotProduct_discretePKMatrix_self`,
  `discretePKMatrix_mulVec_const`, `const_dotProduct_discretePKMatrix_mulVec`.
- **Velocity and dual momentum mass matrices and constitutive reduction**: `velocityMassMatrix`,
  `dualMomentumMassMatrix`, `posDef_velocityMassMatrix`, `isUnit_velocityMassMatrix`,
  `dualMomentumMassMatrix_eq_inv_velocityMassMatrix`,
  `weakConstitutive_iff_algebraicConstitutive`,
  `dualPsi2TauExpand_eq_rho_mul_deriv_t_of_constitutive`.
- **Initial flow-map constraint and `6 × 6` discrete space-time system**:
  `weakInitialFlowMap_iff_traceEq`, `IsDiscreteSpaceTimeSolution`,
  `discreteVariational_iff_isDiscreteSpaceTimeSolution`,
  `existsUnique_isDiscreteSpaceTimeSolution_zero_pressure`,
  `symmGLLNodes_existsUnique_isDiscreteSpaceTimeSolution_zero_pressure`.

## Source correspondence

- `main.tex`, Section 5:
  `\label{eq:weak_form_start}` (`spaceTimeRefIntegral_dualPsi2Tau_mul_deriv_t_psi0`,
  `boundaryTracePairing_eq_temporalTrace`), `\label{eq:discrete_pk}` and
  `\label{eq:final_mom_eqn}` (`pressureEdgeMatrix`, `discretePKMatrix`,
  `spaceTimeRefIntegral_pkStress_matInner`), `\label{eq:weak_form}` and
  `\label{eq:final_mom_cons_eqn}` (`velocityMassMatrix`, `dualMomentumMassMatrix`,
  `weakConstitutive_iff_algebraicConstitutive`), `\label{eq:weakFlowmapConstraint}` and
  `\label{eq:square_discrete_system}` (`weakInitialFlowMap_iff_traceEq`,
  `IsDiscreteSpaceTimeSolution`, `discreteVariational_iff_isDiscreteSpaceTimeSolution`).

## Source discrepancies

In `arXiv:2512.08841v1` Section 5 (see `Papers/arxiv_2512_08841/README.md` under
`## Formalization Notes`):
1. In `\label{eq:discrete_pk}`, and the formula for $\mathbb{D}_{PK}$
   after `\label{eq:square_discrete_system}`, the second term omits the transpose on
   $\mathbb{M}_{P_w}$, repaired in `discretePKMatrix` via `(pressureEdgeMatrix ξ η τ Pw)ᵀ`.
2. Combining `\label{eq:weak_form_start}`, and
   `\label{eq:weakFlowmapConstraint}` yields the momentum signs and initial trace blocks
   $(\mathbb{N}_\pi^0)^\top$ in `IsDiscreteSpaceTimeSolution`.
-/

namespace Papers.arxiv_2512_08841

open Matrix MeasureTheory Set
open scoped BigOperators Interval Polynomial

public section

/-! ### Internal Summation, Continuity, and Iterated-Integral Helpers -/

private lemma sum2_ite_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ : β) (g : α → β → ℝ) :
    (∑ a : α, ∑ b : β, if a = a₀ ∧ b = b₀ then g a b else 0) = g a₀ b₀ := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (fun h ↦ (h (Finset.mem_univ a₀)).elim)]
  simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum3_ite_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (a₀ : α) (b₀ : β) (c₀ : γ)
    (g : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, if a = a₀ ∧ b = b₀ ∧ c = c₀ then g a b c else 0) =
      g a₀ b₀ c₀ := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (fun h ↦ (h (Finset.mem_univ a₀)).elim)]
  simp only [true_and]; exact sum2_ite_eq b₀ c₀ (g a₀)

private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (A : Matrix α β ℝ) (v : β → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma triple_form_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Ex : Matrix α γ ℝ) (M : Matrix α β ℝ) (Ey : Matrix β γ ℝ) (u v : γ → ℝ) :
    (Ex *ᵥ u) ⬝ᵥ (M *ᵥ (Ey *ᵥ v)) = u ⬝ᵥ ((Exᵀ * M * Ey) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq u Exᵀ,
    Matrix.transpose_transpose]

private lemma eq_zero_of_forall_dotProduct_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (h : ∀ w : ι → ℝ, w ⬝ᵥ v = 0) : v = 0 := dotProduct_self_eq_zero.mp (h v)

private lemma poly_eval_continuous (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i : ι, Continuous (f i)) : Continuous fun x : α ↦ ∑ i : ι, f i x :=
  continuous_finsetSum _ fun i _ ↦ hf i

private lemma continuous_poly3 (P₁ P₂ P₃ : ℝ[X]) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ P₁.eval p.1 * P₂.eval p.2.1 * P₃.eval p.2.2 :=
  (((poly_eval_continuous P₁).comp continuous_fst).mul
    ((poly_eval_continuous P₂).comp (continuous_fst.comp continuous_snd))).mul
    ((poly_eval_continuous P₃).comp (continuous_snd.comp continuous_snd))

private lemma continuous_expand3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Φ₁ : α → ℝ[X]) (Φ₂ : β → ℝ[X]) (Φ₃ : γ → ℝ[X]) (u : α × β × γ → ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ ∑ idx : α × β × γ,
      u idx * ((Φ₁ idx.1).eval p.1 * (Φ₂ idx.2.1).eval p.2.1 * (Φ₃ idx.2.2).eval p.2.2) :=
  continuous_sum_univ fun idx ↦ continuous_const.mul
    (continuous_poly3 (Φ₁ idx.1) (Φ₂ idx.2.1) (Φ₃ idx.2.2))

private lemma continuous_spatialDualExpand {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (p : SpatialNodeIdx N → ℝ) : Continuous fun q : ℝ × ℝ ↦ spatialDualExpand ξ η p q.1 q.2 := by
  simp_rw [spatialDualExpand_apply]
  exact continuous_sum_univ fun idx ↦ continuous_const.mul
    (((poly_eval_continuous _).comp continuous_fst).mul
      ((poly_eval_continuous _).comp continuous_snd))

private lemma continuous_psi0Expand_slice {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (φ : PrimalNodeIdx N Nt → ℝ) (t₀ : ℝ) :
    Continuous fun q : ℝ × ℝ ↦ psi0Expand ξ η τ φ q.1 q.2 t₀ := by
  simp_rw [psi0Expand_apply]
  exact continuous_sum_univ fun idx ↦ continuous_const.mul
    ((((poly_eval_continuous _).comp continuous_fst).mul
      ((poly_eval_continuous _).comp continuous_snd)).mul continuous_const)

private lemma integrable_ref2 {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma integrable_ref3 {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1)))) := by
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

private lemma spatialRefIntegral_eq_prodIntegral {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) :
    spatialRefIntegral g = ∫ p, g p.1 p.2 ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
  rw [spatialRefIntegral_apply, MeasureTheory.integral_prod _ (integrable_ref2 hg)]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma spaceTimeRefIntegral_eq_prodIntegral {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :
    spaceTimeRefIntegral f = ∫ p, f p.1 p.2.1 p.2.2 ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1)))) := by
  rw [spaceTimeRefIntegral_apply, MeasureTheory.integral_prod _ (integrable_ref3 hf)]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact MeasureTheory.integral_congr_ae <| Filter.Eventually.of_forall fun x ↦
    (MeasureTheory.integral_prod (fun q : ℝ × ℝ ↦ f x q.1 q.2)
      (integrable_ref2 (hf.comp (continuous_const.prodMk continuous_id)))).symm

private lemma spatialRefIntegral_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) :
    spatialRefIntegral (fun x y ↦ f x y + g x y) =
      spatialRefIntegral f + spatialRefIntegral g := by
  rw [spatialRefIntegral_eq_prodIntegral (hf.add hg), spatialRefIntegral_eq_prodIntegral hf,
    spatialRefIntegral_eq_prodIntegral hg]
  exact MeasureTheory.integral_add (integrable_ref2 hf) (integrable_ref2 hg)

private lemma spaceTimeRefIntegral_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦ c * f x y t) = c * spaceTimeRefIntegral f := by
  simp only [spaceTimeRefIntegral_apply, intervalIntegral.integral_const_mul]

private lemma spaceTimeRefIntegral_add {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) :
    spaceTimeRefIntegral (fun x y t ↦ f x y t + g x y t) =
      spaceTimeRefIntegral f + spaceTimeRefIntegral g := by
  rw [spaceTimeRefIntegral_eq_prodIntegral (hf.add hg), spaceTimeRefIntegral_eq_prodIntegral hf,
    spaceTimeRefIntegral_eq_prodIntegral hg]
  exact MeasureTheory.integral_add (integrable_ref3 hf) (integrable_ref3 hg)

private lemma spaceTimeRefIntegral_sub {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) :
    spaceTimeRefIntegral (fun x y t ↦ f x y t - g x y t) =
      spaceTimeRefIntegral f - spaceTimeRefIntegral g := by
  rw [spaceTimeRefIntegral_eq_prodIntegral (hf.sub hg), spaceTimeRefIntegral_eq_prodIntegral hf,
    spaceTimeRefIntegral_eq_prodIntegral hg]
  exact MeasureTheory.integral_sub (integrable_ref3 hf) (integrable_ref3 hg)

private lemma spaceTimeRefIntegral_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ i : ι, Continuous fun p : ℝ × ℝ × ℝ ↦ f i p.1 p.2.1 p.2.2) :
    spaceTimeRefIntegral (fun x y t ↦ ∑ i : ι, f i x y t) =
      ∑ i : ι, spaceTimeRefIntegral (f i) := by
  rw [spaceTimeRefIntegral_eq_prodIntegral (continuous_sum_univ hf)]
  simp_rw [spaceTimeRefIntegral_eq_prodIntegral (hf _)]
  exact MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ integrable_ref3 (hf i)

private lemma dotProduct_weighted_basisMatrix_mulVec {α β : Type*} [Fintype α] [Fintype β]
    {W : ℝ → ℝ → ℝ → ℝ} (hW : Continuous fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2)
    {Φ : α → ℝ → ℝ → ℝ → ℝ} (hΦ : ∀ a, Continuous fun p : ℝ × ℝ × ℝ ↦ Φ a p.1 p.2.1 p.2.2)
    {Ψ : β → ℝ → ℝ → ℝ → ℝ} (hΨ : ∀ b, Continuous fun p : ℝ × ℝ × ℝ ↦ Ψ b p.1 p.2.1 p.2.2)
    (u : α → ℝ) (v : β → ℝ) :
    u ⬝ᵥ ((Matrix.of fun a b ↦
      spaceTimeRefIntegral (fun x y t ↦ W x y t * Φ a x y t * Ψ b x y t)) *ᵥ v) =
      spaceTimeRefIntegral
        (fun x y t ↦ W x y t * (∑ a, u a * Φ a x y t) * (∑ b, v b * Ψ b x y t)) := by
  have hrew : (fun x y t ↦ W x y t * (∑ a, u a * Φ a x y t) * (∑ b, v b * Ψ b x y t)) =
      fun x y t ↦ ∑ a : α, u a * ∑ b : β, v b * (W x y t * Φ a x y t * Ψ b x y t) := by
    ext x y t; rw [mul_assoc (W x y t), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc (W x y t), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrew, spaceTimeRefIntegral_sum fun a ↦ continuous_const.mul <|
    continuous_sum_univ fun b ↦ continuous_const.mul <| (hW.mul (hΦ a)).mul (hΨ b), dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [spaceTimeRefIntegral_const_mul, Matrix.mulVec, dotProduct,
    spaceTimeRefIntegral_sum fun b ↦ continuous_const.mul <| (hW.mul (hΦ a)).mul (hΨ b)]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [spaceTimeRefIntegral_const_mul, Matrix.of_apply, mul_comm]

private lemma mul_three_sums {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) :
    c * ((∑ i, f i) * (∑ j, g j) * (∑ k, h k)) = ∑ i, ∑ j, ∑ k, c * (f i * g j * h k) := by
  rw [mul_assoc (∑ i, f i), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc c, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma tensor3_matrix_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (c₁ c₂ : ℝ) (A₁ B₁ : Matrix α α ℝ) (A₂ B₂ : Matrix β β ℝ) (A₃ B₃ : Matrix γ γ ℝ) :
    (Matrix.of fun p q : α × β × γ ↦ c₁ * (A₁ p.1 q.1 * A₂ p.2.1 q.2.1 * A₃ p.2.2 q.2.2)) *
      (Matrix.of fun p q : α × β × γ ↦ c₂ * (B₁ p.1 q.1 * B₂ p.2.1 q.2.1 * B₃ p.2.2 q.2.2)) =
      Matrix.of fun p q : α × β × γ ↦
        (c₁ * c₂) * ((A₁ * B₁) p.1 q.1 * (A₂ * B₂) p.2.1 q.2.1 * (A₃ * B₃) p.2.2 q.2.2) := by
  ext ⟨i, j, k⟩ ⟨i'', j'', k''⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.of_apply, Matrix.mul_apply, mul_three_sums]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tensor3_one_eq_smul_one {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (c : ℝ) :
    (Matrix.of fun p q : α × β × γ ↦
      c * ((1 : Matrix α α ℝ) p.1 q.1 * (1 : Matrix β β ℝ) p.2.1 q.2.1 *
        (1 : Matrix γ γ ℝ) p.2.2 q.2.2)) = c • (1 : Matrix (α × β × γ) (α × β × γ) ℝ) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
    simp [Matrix.one_apply, Prod.ext_iff, hi, hj, hk]

/-! ## 1. Discrete Space-Time Incidence and Temporal Trace Matrices -/

/-- Discrete $\xi$-direction coboundary matrix $\mathbb{E}_x^{1,0}$. -/
def spaceTimeEx (N Nt : ℕ) : Matrix (XiEdgeIdx N Nt) (PrimalNodeIdx N Nt) ℝ :=
  Matrix.of fun a b ↦
    if b.2.1 = a.2.1 ∧ b.2.2 = a.2.2 then FiniteElement.incidence1D N a.1 b.1 else 0

/-- Unapplied definitional unfolding of `spaceTimeEx`. -/
theorem spaceTimeEx_def (N Nt : ℕ) : spaceTimeEx N Nt = Matrix.of fun a b ↦
    if b.2.1 = a.2.1 ∧ b.2.2 = a.2.2 then FiniteElement.incidence1D N a.1 b.1 else 0 := by rfl

/-- Entrywise evaluation formula for `spaceTimeEx`. -/
@[simp, grind =]
theorem spaceTimeEx_apply (N Nt : ℕ) (a : XiEdgeIdx N Nt) (b : PrimalNodeIdx N Nt) :
    spaceTimeEx N Nt a b =
      if b.2.1 = a.2.1 ∧ b.2.2 = a.2.2 then FiniteElement.incidence1D N a.1 b.1 else 0 := by rfl

/-- Discrete $\eta$-direction coboundary matrix $\mathbb{E}_y^{1,0}$. -/
def spaceTimeEy (N Nt : ℕ) : Matrix (EtaEdgeIdx N Nt) (PrimalNodeIdx N Nt) ℝ :=
  Matrix.of fun a b ↦
    if b.1 = a.1 ∧ b.2.2 = a.2.2 then FiniteElement.incidence1D N a.2.1 b.2.1 else 0

/-- Unapplied definitional unfolding of `spaceTimeEy`. -/
theorem spaceTimeEy_def (N Nt : ℕ) : spaceTimeEy N Nt = Matrix.of fun a b ↦
    if b.1 = a.1 ∧ b.2.2 = a.2.2 then FiniteElement.incidence1D N a.2.1 b.2.1 else 0 := by rfl

/-- Entrywise evaluation formula for `spaceTimeEy`. -/
@[simp, grind =]
theorem spaceTimeEy_apply (N Nt : ℕ) (a : EtaEdgeIdx N Nt) (b : PrimalNodeIdx N Nt) :
    spaceTimeEy N Nt a b =
      if b.1 = a.1 ∧ b.2.2 = a.2.2 then FiniteElement.incidence1D N a.2.1 b.2.1 else 0 := by rfl

/-- Discrete temporal coboundary matrix $\mathbb{E}_t^{1,0}$. -/
def spaceTimeEt (N Nt : ℕ) : Matrix (TauEdgeIdx N Nt) (PrimalNodeIdx N Nt) ℝ :=
  Matrix.of fun a b ↦
    if b.1 = a.1 ∧ b.2.1 = a.2.1 then FiniteElement.incidence1D Nt a.2.2 b.2.2 else 0

/-- Unapplied definitional unfolding of `spaceTimeEt`. -/
theorem spaceTimeEt_def (N Nt : ℕ) : spaceTimeEt N Nt = Matrix.of fun a b ↦
    if b.1 = a.1 ∧ b.2.1 = a.2.1 then FiniteElement.incidence1D Nt a.2.2 b.2.2 else 0 := by rfl

/-- Entrywise evaluation formula for `spaceTimeEt`. -/
@[simp, grind =]
theorem spaceTimeEt_apply (N Nt : ℕ) (a : TauEdgeIdx N Nt) (b : PrimalNodeIdx N Nt) :
    spaceTimeEt N Nt a b =
      if b.1 = a.1 ∧ b.2.1 = a.2.1 then FiniteElement.incidence1D Nt a.2.2 b.2.2 else 0 := by rfl

/-- Matrix-vector action of `spaceTimeEx` agrees with `(FiniteElement.tensorGrad φ).1`. -/
theorem spaceTimeEx_mulVec {N Nt : ℕ} (φ : PrimalNodeIdx N Nt → ℝ) :
    spaceTimeEx N Nt *ᵥ φ = (FiniteElement.tensorGrad φ).1 := by
  ext ⟨i, j, k⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, spaceTimeEx_apply, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl fun i' _ ↦ sum2_ite_eq j k
    fun j' k' ↦ FiniteElement.incidence1D N i i' * φ (i', j', k')]
  rw [FiniteElement.tensorGrad_fst_apply]; exact FiniteElement.incidence1D_mulVec N _ i

/-- Matrix-vector action of `spaceTimeEy` agrees with `(FiniteElement.tensorGrad φ).2.1`. -/
theorem spaceTimeEy_mulVec {N Nt : ℕ} (φ : PrimalNodeIdx N Nt → ℝ) :
    spaceTimeEy N Nt *ᵥ φ = (FiniteElement.tensorGrad φ).2.1 := by
  ext ⟨i, j, k⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, spaceTimeEy_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'])
    fun hi ↦ (hi (Finset.mem_univ i)).elim]
  simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    FiniteElement.tensorGrad_snd_fst_apply]
  exact FiniteElement.incidence1D_mulVec N _ j

/-- Matrix-vector action of `spaceTimeEt` agrees with `(FiniteElement.tensorGrad φ).2.2`. -/
theorem spaceTimeEt_mulVec {N Nt : ℕ} (φ : PrimalNodeIdx N Nt → ℝ) :
    spaceTimeEt N Nt *ᵥ φ = (FiniteElement.tensorGrad φ).2.2 := by
  ext ⟨i, j, k⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, spaceTimeEt_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'])
      fun hi ↦ (hi (Finset.mem_univ i)).elim,
    Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
      fun hj ↦ (hj (Finset.mem_univ j)).elim]
  simp only [true_and, ite_true, FiniteElement.tensorGrad_snd_snd_apply]
  exact FiniteElement.incidence1D_mulVec Nt _ k

/-- Constant primal nodal vectors lie in the kernel of `spaceTimeEx`. -/
@[simp] theorem spaceTimeEx_mulVec_const (N Nt : ℕ) (c : ℝ) :
    spaceTimeEx N Nt *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j, k⟩; simp [spaceTimeEx_mulVec, FiniteElement.tensorGrad_fst_apply]

/-- Constant primal nodal vectors lie in the kernel of `spaceTimeEy`. -/
@[simp] theorem spaceTimeEy_mulVec_const (N Nt : ℕ) (c : ℝ) :
    spaceTimeEy N Nt *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j, k⟩; simp [spaceTimeEy_mulVec, FiniteElement.tensorGrad_snd_fst_apply]

/-- Constant primal nodal vectors lie in the kernel of `spaceTimeEt`. -/
@[simp] theorem spaceTimeEt_mulVec_const (N Nt : ℕ) (c : ℝ) :
    spaceTimeEt N Nt *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j, k⟩; simp [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]

/-- Metric-free temporal derivative pairing expressed in matrix-vector form via `spaceTimeEt`. -/
theorem spaceTimeRefIntegral_dualPsi2Tau_mul_deriv_t_psi0 {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (π : TauEdgeIdx N Nt → ℝ) (ϕ : PrimalNodeIdx N Nt → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      dualPsi2TauExpand ξ η τ π x y t * deriv (fun s ↦ psi0Expand ξ η τ ϕ x y s) t) =
      ϕ ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ π) := by
  have hcomm : (fun x y t ↦
      dualPsi2TauExpand ξ η τ π x y t * deriv (fun s ↦ psi0Expand ξ η τ ϕ x y s) t) =
      fun x y t ↦ deriv (fun s ↦ psi0Expand ξ η τ ϕ x y s) t *
        dualPsi2TauExpand ξ η τ π x y t := by ext x y t; ring
  rw [hcomm, spaceTimeRefIntegral_deriv_t_psi0_mul_dualPsi2Tau hξ hη hτ ϕ π,
    ← spaceTimeEt_mulVec, dotProduct_comm, dotProduct_mulVec_eq, dotProduct_comm]

/-- Topological temporal trace inclusion matrix $\mathbb{N}_\pi^{0}$ at `k = 0`. -/
def temporalTraceInit (N Nt : ℕ) : Matrix (PrimalNodeIdx N Nt) (SpatialNodeIdx N) ℝ :=
  Matrix.of fun (i, j, k) (i', j') ↦ if i = i' ∧ j = j' ∧ k = 0 then 1 else 0

/-- Unapplied definitional unfolding of `temporalTraceInit`. -/
theorem temporalTraceInit_def (N Nt : ℕ) : temporalTraceInit N Nt =
    Matrix.of fun (i, j, k) (i', j') ↦ if i = i' ∧ j = j' ∧ k = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation formula for `temporalTraceInit`. -/
@[simp, grind =] theorem temporalTraceInit_apply (N Nt : ℕ)
    (a : PrimalNodeIdx N Nt) (b : SpatialNodeIdx N) :
    temporalTraceInit N Nt a b = if a.1 = b.1 ∧ a.2.1 = b.2 ∧ a.2.2 = 0 then 1 else 0 := by rfl

/-- Topological temporal trace inclusion matrix $\mathbb{N}_\pi^{T}$ at `k = Fin.last Nt`. -/
def temporalTraceFinal (N Nt : ℕ) : Matrix (PrimalNodeIdx N Nt) (SpatialNodeIdx N) ℝ :=
  Matrix.of fun (i, j, k) (i', j') ↦ if i = i' ∧ j = j' ∧ k = Fin.last Nt then 1 else 0

/-- Unapplied definitional unfolding of `temporalTraceFinal`. -/
theorem temporalTraceFinal_def (N Nt : ℕ) : temporalTraceFinal N Nt =
    Matrix.of fun (i, j, k) (i', j') ↦
      if i = i' ∧ j = j' ∧ k = Fin.last Nt then 1 else 0 := by rfl

/-- Entrywise evaluation formula for `temporalTraceFinal`. -/
@[simp, grind =] theorem temporalTraceFinal_apply (N Nt : ℕ)
    (a : PrimalNodeIdx N Nt) (b : SpatialNodeIdx N) :
    temporalTraceFinal N Nt a b =
      if a.1 = b.1 ∧ a.2.1 = b.2 ∧ a.2.2 = Fin.last Nt then 1 else 0 := by rfl

/-- Transpose of `temporalTraceInit` restricts a primal space-time nodal cochain to `k = 0`. -/
@[simp] theorem transpose_temporalTraceInit_mulVec {N Nt : ℕ} (φ : PrimalNodeIdx N Nt → ℝ) :
    (temporalTraceInit N Nt)ᵀ *ᵥ φ = fun (i, j) ↦ φ (i, j, 0) := by
  ext ⟨i', j'⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.transpose_apply, temporalTraceInit_apply, ite_mul,
    one_mul, zero_mul]
  exact sum3_ite_eq i' j' 0 fun i j k ↦ φ (i, j, k)

/-- Transpose of `temporalTraceFinal` restricts a primal nodal cochain to `k = Fin.last Nt`. -/
@[simp] theorem transpose_temporalTraceFinal_mulVec {N Nt : ℕ} (φ : PrimalNodeIdx N Nt → ℝ) :
    (temporalTraceFinal N Nt)ᵀ *ᵥ φ = fun (i, j) ↦ φ (i, j, Fin.last Nt) := by
  ext ⟨i', j'⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.transpose_apply, temporalTraceFinal_apply, ite_mul,
    one_mul, zero_mul]
  exact sum3_ite_eq i' j' (Fin.last Nt) fun i j k ↦ φ (i, j, k)

/-- Euclidean dot product against `temporalTraceInit N Nt *ᵥ p` extracts the `k = 0` pairing. -/
theorem dotProduct_temporalTraceInit_mulVec {N Nt : ℕ}
    (ϕ : PrimalNodeIdx N Nt → ℝ) (p : SpatialNodeIdx N → ℝ) :
    ϕ ⬝ᵥ (temporalTraceInit N Nt *ᵥ p) = (fun (i, j) ↦ ϕ (i, j, 0)) ⬝ᵥ p := by
  rw [dotProduct_mulVec_eq, transpose_temporalTraceInit_mulVec]

/-- Euclidean dot product against `temporalTraceFinal N Nt *ᵥ p` extracts `k = Fin.last Nt`. -/
theorem dotProduct_temporalTraceFinal_mulVec {N Nt : ℕ}
    (ϕ : PrimalNodeIdx N Nt → ℝ) (p : SpatialNodeIdx N → ℝ) :
    ϕ ⬝ᵥ (temporalTraceFinal N Nt *ᵥ p) = (fun (i, j) ↦ ϕ (i, j, Fin.last Nt)) ⬝ᵥ p := by
  rw [dotProduct_mulVec_eq, transpose_temporalTraceFinal_mulVec]

/-- Pairing a constant primal vector against `temporalTraceInit N Nt *ᵥ p` sums `p`. -/
theorem const_dotProduct_temporalTraceInit_mulVec {N Nt : ℕ} (c : ℝ) (p : SpatialNodeIdx N → ℝ) :
    (fun _ : PrimalNodeIdx N Nt ↦ c) ⬝ᵥ (temporalTraceInit N Nt *ᵥ p) =
      c * ∑ idx : SpatialNodeIdx N, p idx := by
  rw [dotProduct_temporalTraceInit_mulVec, dotProduct, Finset.mul_sum]

/-- Pairing a constant primal vector against `temporalTraceFinal N Nt *ᵥ p` sums `p`. -/
theorem const_dotProduct_temporalTraceFinal_mulVec {N Nt : ℕ} (c : ℝ) (p : SpatialNodeIdx N → ℝ) :
    (fun _ : PrimalNodeIdx N Nt ↦ c) ⬝ᵥ (temporalTraceFinal N Nt *ᵥ p) =
      c * ∑ idx : SpatialNodeIdx N, p idx := by
  rw [dotProduct_temporalTraceFinal_mulVec, dotProduct, Finset.mul_sum]

/-- Exact spatial boundary trace pairing identity at `t = 1` and `t = -1` in terms of
`temporalTraceFinal` and `temporalTraceInit`. -/
theorem boundaryTracePairing_eq_temporalTrace {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (hτ0 : τ 0 = -1) (hτ1 : τ (Fin.last Nt) = 1)
    (ϕ : PrimalNodeIdx N Nt → ℝ) (πhat0 πhat1 : SpatialNodeIdx N → ℝ) :
    spatialRefIntegral (fun x y ↦ psi0Expand ξ η τ ϕ x y 1 * spatialDualExpand ξ η πhat1 x y) -
      spatialRefIntegral
        (fun x y ↦ psi0Expand ξ η τ ϕ x y (-1) * spatialDualExpand ξ η πhat0 x y) =
      ϕ ⬝ᵥ (temporalTraceFinal N Nt *ᵥ πhat1) - ϕ ⬝ᵥ (temporalTraceInit N Nt *ᵥ πhat0) := by
  have h1 : (fun x y ↦ psi0Expand ξ η τ ϕ x y 1 * spatialDualExpand ξ η πhat1 x y) =
      fun x y ↦ spatialPrimalExpand ξ η (fun (i, j) ↦ ϕ (i, j, Fin.last Nt)) x y *
        spatialDualExpand ξ η πhat1 x y := by ext x y; rw [← hτ1, psi0Expand_at_tau hτ]
  have h0 : (fun x y ↦ psi0Expand ξ η τ ϕ x y (-1) * spatialDualExpand ξ η πhat0 x y) =
      fun x y ↦ spatialPrimalExpand ξ η (fun (i, j) ↦ ϕ (i, j, 0)) x y *
        spatialDualExpand ξ η πhat0 x y := by ext x y; rw [← hτ0, psi0Expand_at_tau hτ]
  rw [h1, h0, spatialRefIntegral_primal_mul_dual hξ hη, spatialRefIntegral_primal_mul_dual hξ hη,
    dotProduct_temporalTraceFinal_mulVec, dotProduct_temporalTraceInit_mulVec]

/-! ## 2. Pressure-Weighted Mixed Edge Matrix and Discrete Piola–Kirchhoff Operator -/

/-- Nonlinear pressure-weighted mixed spatial edge matrix $\mathbb{M}_{P_w}$. -/
noncomputable def pressureEdgeMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) : Matrix (XiEdgeIdx N Nt) (EtaEdgeIdx N Nt) ℝ :=
  Matrix.of fun a b ↦ spaceTimeRefIntegral
    (fun x y t ↦ Pw x y t * psi1XiBasis ξ η τ a x y t * psi1EtaBasis ξ η τ b x y t)

/-- Unapplied definitional unfolding of `pressureEdgeMatrix`. -/
theorem pressureEdgeMatrix_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) : pressureEdgeMatrix ξ η τ Pw =
      Matrix.of fun a b ↦ spaceTimeRefIntegral
        (fun x y t ↦ Pw x y t * psi1XiBasis ξ η τ a x y t * psi1EtaBasis ξ η τ b x y t) := by rfl

/-- Entrywise evaluation formula for `pressureEdgeMatrix`. -/
@[simp, grind =]
theorem pressureEdgeMatrix_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) (a : XiEdgeIdx N Nt) (b : EtaEdgeIdx N Nt) :
    pressureEdgeMatrix ξ η τ Pw a b = spaceTimeRefIntegral
      (fun x y t ↦ Pw x y t * psi1XiBasis ξ η τ a x y t * psi1EtaBasis ξ η τ b x y t) := by rfl

/-- Zero gauge pressure produces the zero `pressureEdgeMatrix`. -/
@[simp]
theorem pressureEdgeMatrix_zero {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) :
    pressureEdgeMatrix ξ η τ (fun _ _ _ ↦ 0) = 0 := by
  ext a b; simp [pressureEdgeMatrix_apply, spaceTimeRefIntegral_apply]

/-- Bilinear integral identity for `pressureEdgeMatrix` with continuous gauge pressure `Pw`. -/
theorem dotProduct_pressureEdgeMatrix_mulVec {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) {Pw : ℝ → ℝ → ℝ → ℝ}
    (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (u : XiEdgeIdx N Nt → ℝ) (v : EtaEdgeIdx N Nt → ℝ) :
    u ⬝ᵥ (pressureEdgeMatrix ξ η τ Pw *ᵥ v) = spaceTimeRefIntegral
      (fun x y t ↦ Pw x y t * psi1XiExpand ξ η τ u x y t * psi1EtaExpand ξ η τ v x y t) := by
  rw [pressureEdgeMatrix_def, dotProduct_weighted_basisMatrix_mulVec hPw
    (fun a ↦ by simpa only [psi1XiBasis_apply] using continuous_poly3 _ _ _)
    (fun b ↦ by simpa only [psi1EtaBasis_apply] using continuous_poly3 _ _ _) u v]
  simp_rw [psi1XiExpand_apply, psi1EtaExpand_apply, psi1XiBasis_apply, psi1EtaBasis_apply]

/-- Transpose bilinear integral identity for `(pressureEdgeMatrix ξ η τ Pw)ᵀ`. -/
theorem dotProduct_transpose_pressureEdgeMatrix_mulVec {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) {Pw : ℝ → ℝ → ℝ → ℝ}
    (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (u : XiEdgeIdx N Nt → ℝ) (v : EtaEdgeIdx N Nt → ℝ) :
    v ⬝ᵥ ((pressureEdgeMatrix ξ η τ Pw)ᵀ *ᵥ u) = spaceTimeRefIntegral
      (fun x y t ↦ Pw x y t * psi1XiExpand ξ η τ u x y t * psi1EtaExpand ξ η τ v x y t) := by
  rw [dotProduct_mulVec_eq, Matrix.transpose_transpose, dotProduct_comm,
    dotProduct_pressureEdgeMatrix_mulVec ξ η τ hPw u v]

/-- Discrete Piola–Kirchhoff stress operator
$\mathbb{D}_{PK} = (\mathbb{E}_x^{1,0})^\top \mathbb{M}_{P_w} \mathbb{E}_y^{1,0} -
(\mathbb{E}_y^{1,0})^\top \mathbb{M}_{P_w}^\top \mathbb{E}_x^{1,0}$. -/
noncomputable def discretePKMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) :
    Matrix (PrimalNodeIdx N Nt) (PrimalNodeIdx N Nt) ℝ :=
  (spaceTimeEx N Nt)ᵀ * pressureEdgeMatrix ξ η τ Pw * spaceTimeEy N Nt -
    (spaceTimeEy N Nt)ᵀ * (pressureEdgeMatrix ξ η τ Pw)ᵀ * spaceTimeEx N Nt

/-- Unapplied definitional unfolding of `discretePKMatrix`. -/
theorem discretePKMatrix_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) : discretePKMatrix ξ η τ Pw =
      (spaceTimeEx N Nt)ᵀ * pressureEdgeMatrix ξ η τ Pw * spaceTimeEy N Nt -
        (spaceTimeEy N Nt)ᵀ * (pressureEdgeMatrix ξ η τ Pw)ᵀ * spaceTimeEx N Nt := by rfl

/-- Entrywise evaluation formula for `discretePKMatrix`. -/
@[simp, grind =]
theorem discretePKMatrix_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) (a b : PrimalNodeIdx N Nt) :
    discretePKMatrix ξ η τ Pw a b =
      ((spaceTimeEx N Nt)ᵀ * pressureEdgeMatrix ξ η τ Pw * spaceTimeEy N Nt) a b -
        ((spaceTimeEy N Nt)ᵀ * (pressureEdgeMatrix ξ η τ Pw)ᵀ * spaceTimeEx N Nt) a b := by rfl

/-- Discrete `2 × 2` spatial gradient matrix of `(φx, φy)` at `(x, y, t)`. -/
noncomputable def discreteGrad2DMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ)
    (x y t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun s ↦ psi0Expand ξ η τ φx s y t) x, deriv (fun s ↦ psi0Expand ξ η τ φx x s t) y;
     deriv (fun s ↦ psi0Expand ξ η τ φy s y t) x, deriv (fun s ↦ psi0Expand ξ η τ φy x s t) y]

/-- Unapplied definitional unfolding of `discreteGrad2DMatrix`. -/
theorem discreteGrad2DMatrix_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ) :
    discreteGrad2DMatrix ξ η τ φx φy = fun x y t ↦
      !![deriv (fun s ↦ psi0Expand ξ η τ φx s y t) x,
         deriv (fun s ↦ psi0Expand ξ η τ φx x s t) y;
         deriv (fun s ↦ psi0Expand ξ η τ φy s y t) x,
         deriv (fun s ↦ psi0Expand ξ η τ φy x s t) y] := by rfl

/-- `(0, 0)`-entry of `discreteGrad2DMatrix`. -/
@[simp, grind =]
theorem discreteGrad2DMatrix_zero_zero {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    discreteGrad2DMatrix ξ η τ φx φy x y t 0 0 =
      deriv (fun s ↦ psi0Expand ξ η τ φx s y t) x := by rfl

/-- `(0, 1)`-entry of `discreteGrad2DMatrix`. -/
@[simp, grind =]
theorem discreteGrad2DMatrix_zero_one {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    discreteGrad2DMatrix ξ η τ φx φy x y t 0 1 =
      deriv (fun s ↦ psi0Expand ξ η τ φx x s t) y := by rfl

/-- `(1, 0)`-entry of `discreteGrad2DMatrix`. -/
@[simp, grind =]
theorem discreteGrad2DMatrix_one_zero {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    discreteGrad2DMatrix ξ η τ φx φy x y t 1 0 =
      deriv (fun s ↦ psi0Expand ξ η τ φy s y t) x := by rfl

/-- `(1, 1)`-entry of `discreteGrad2DMatrix`. -/
@[simp, grind =]
theorem discreteGrad2DMatrix_one_one {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    discreteGrad2DMatrix ξ η τ φx φy x y t 1 1 =
      deriv (fun s ↦ psi0Expand ξ η τ φy x s t) y := by rfl

private lemma pkStress_row_eq {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φx φy ϕx ϕy : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    (∑ j : Fin 2, (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ) 0 j *
      discreteGrad2DMatrix ξ η τ ϕx ϕy x y t 0 j) =
      (Pw x y t * psi1XiExpand ξ η τ (spaceTimeEx N Nt *ᵥ ϕx) x y t *
        psi1EtaExpand ξ η τ (spaceTimeEy N Nt *ᵥ φy) x y t) -
      (Pw x y t * psi1XiExpand ξ η τ (spaceTimeEx N Nt *ᵥ φy) x y t *
        psi1EtaExpand ξ η τ (spaceTimeEy N Nt *ᵥ ϕx) x y t) ∧
    (∑ j : Fin 2, (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ) 1 j *
      discreteGrad2DMatrix ξ η τ ϕx ϕy x y t 1 j) =
      (Pw x y t * psi1XiExpand ξ η τ (spaceTimeEx N Nt *ᵥ φx) x y t *
        psi1EtaExpand ξ η τ (spaceTimeEy N Nt *ᵥ ϕy) x y t) -
      (Pw x y t * psi1XiExpand ξ η τ (spaceTimeEx N Nt *ᵥ ϕy) x y t *
        psi1EtaExpand ξ η τ (spaceTimeEy N Nt *ᵥ φx) x y t) := by
  simp only [Fin.sum_univ_two, adjugate_transpose_fin_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    discreteGrad2DMatrix_zero_zero, discreteGrad2DMatrix_zero_one,
    discreteGrad2DMatrix_one_zero, discreteGrad2DMatrix_one_one, deriv_x_psi0Expand hξ,
    deriv_y_psi0Expand hη, spaceTimeEx_mulVec, spaceTimeEy_mulVec]
  constructor <;> ring

private lemma continuous_pkTerm {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    {Pw : ℝ → ℝ → ℝ → ℝ} (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (u : XiEdgeIdx N Nt → ℝ) (v : EtaEdgeIdx N Nt → ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2 *
      psi1XiExpand ξ η τ u p.1 p.2.1 p.2.2 * psi1EtaExpand ξ η τ v p.1 p.2.1 p.2.2 := by
  simp_rw [psi1XiExpand_apply, psi1EtaExpand_apply]
  exact (hPw.mul (continuous_expand3 _ _ _ u)).mul (continuous_expand3 _ _ _ v)

/-- Exact integral-to-matrix reduction for the `x`-row of the discrete Piola–Kirchhoff stress. -/
theorem spaceTimeRefIntegral_pkStress_x {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} {Pw : ℝ → ℝ → ℝ → ℝ} (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (φx φy ϕx ϕy : PrimalNodeIdx N Nt → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      ∑ j : Fin 2, (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ) 0 j *
        discreteGrad2DMatrix ξ η τ ϕx ϕy x y t 0 j) =
      ϕx ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ φy) := by
  simp_rw [(pkStress_row_eq hξ hη Pw φx φy ϕx ϕy _ _ _).1]
  rw [spaceTimeRefIntegral_sub (continuous_pkTerm ξ η τ hPw _ _)
    (continuous_pkTerm ξ η τ hPw _ _), ← dotProduct_pressureEdgeMatrix_mulVec ξ η τ hPw,
    ← dotProduct_transpose_pressureEdgeMatrix_mulVec ξ η τ hPw, triple_form_eq, triple_form_eq,
    discretePKMatrix_def, Matrix.sub_mulVec, dotProduct_sub]

/-- Exact integral-to-matrix reduction for the `y`-row of the discrete Piola–Kirchhoff stress. -/
theorem spaceTimeRefIntegral_pkStress_y {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} {Pw : ℝ → ℝ → ℝ → ℝ} (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (φx φy ϕx ϕy : PrimalNodeIdx N Nt → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      ∑ j : Fin 2, (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ) 1 j *
        discreteGrad2DMatrix ξ η τ ϕx ϕy x y t 1 j) =
      -(ϕy ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ φx)) := by
  simp_rw [(pkStress_row_eq hξ hη Pw φx φy ϕx ϕy _ _ _).2]
  rw [spaceTimeRefIntegral_sub (continuous_pkTerm ξ η τ hPw _ _)
    (continuous_pkTerm ξ η τ hPw _ _), ← dotProduct_transpose_pressureEdgeMatrix_mulVec ξ η τ hPw,
    ← dotProduct_pressureEdgeMatrix_mulVec ξ η τ hPw, triple_form_eq, triple_form_eq,
    discretePKMatrix_def, Matrix.sub_mulVec, dotProduct_sub, neg_sub]

/-- Exact integral-to-matrix reduction of the `2 × 2` Frobenius Piola–Kirchhoff stress pairing. -/
theorem spaceTimeRefIntegral_pkStress_matInner {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} {Pw : ℝ → ℝ → ℝ → ℝ} (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (φx φy ϕx ϕy : PrimalNodeIdx N Nt → ℝ) :
    spaceTimeRefIntegral (fun x y t ↦
      matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
        (discreteGrad2DMatrix ξ η τ ϕx ϕy x y t)) =
      ϕx ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ φy) - ϕy ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ φx) := by
  have hc0 : Continuous fun p : ℝ × ℝ × ℝ ↦ ∑ j : Fin 2,
      (Pw p.1 p.2.1 p.2.2 • (discreteGrad2DMatrix ξ η τ φx φy p.1 p.2.1 p.2.2).adjugateᵀ) 0 j *
      discreteGrad2DMatrix ξ η τ ϕx ϕy p.1 p.2.1 p.2.2 0 j := by
    simp_rw [(pkStress_row_eq hξ hη Pw φx φy ϕx ϕy _ _ _).1]
    exact (continuous_pkTerm ξ η τ hPw _ _).sub (continuous_pkTerm ξ η τ hPw _ _)
  have hc1 : Continuous fun p : ℝ × ℝ × ℝ ↦ ∑ j : Fin 2,
      (Pw p.1 p.2.1 p.2.2 • (discreteGrad2DMatrix ξ η τ φx φy p.1 p.2.1 p.2.2).adjugateᵀ) 1 j *
      discreteGrad2DMatrix ξ η τ ϕx ϕy p.1 p.2.1 p.2.2 1 j := by
    simp_rw [(pkStress_row_eq hξ hη Pw φx φy ϕx ϕy _ _ _).2]
    exact (continuous_pkTerm ξ η τ hPw _ _).sub (continuous_pkTerm ξ η τ hPw _ _)
  have hsplit : (fun x y t ↦ matInner (Pw x y t •
      (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
      (discreteGrad2DMatrix ξ η τ ϕx ϕy x y t)) = fun x y t ↦
      (∑ j : Fin 2, (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ) 0 j *
        discreteGrad2DMatrix ξ η τ ϕx ϕy x y t 0 j) +
      (∑ j : Fin 2, (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ) 1 j *
        discreteGrad2DMatrix ξ η τ ϕx ϕy x y t 1 j) := by
    ext x y t; rw [matInner_apply, Fin.sum_univ_two]
  rw [hsplit, spaceTimeRefIntegral_add hc0 hc1, spaceTimeRefIntegral_pkStress_x hξ hη hPw,
    spaceTimeRefIntegral_pkStress_y hξ hη hPw, sub_eq_add_neg]

/-- Skew-symmetry of `discretePKMatrix` for arbitrary nodes and gauge pressure `Pw`. -/
theorem transpose_discretePKMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) :
    (discretePKMatrix ξ η τ Pw)ᵀ = -discretePKMatrix ξ η τ Pw := by
  rw [discretePKMatrix_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
    neg_sub]

/-- Quadratic-form skew-cancellation `u ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ u) = 0`. -/
@[simp]
theorem dotProduct_discretePKMatrix_self {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) (u : PrimalNodeIdx N Nt → ℝ) :
    u ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ u) = 0 := by
  have h : u ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ u) = -(u ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ u)) :=
    calc u ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ u)
        = ((discretePKMatrix ξ η τ Pw)ᵀ *ᵥ u) ⬝ᵥ u := dotProduct_mulVec_eq u _ u
      _ = -(u ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ u)) := by
        rw [transpose_discretePKMatrix, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Constant primal nodal fields lie in the right kernel of `discretePKMatrix`. -/
@[simp]
theorem discretePKMatrix_mulVec_const {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) (c : ℝ) :
    discretePKMatrix ξ η τ Pw *ᵥ (fun _ ↦ c) = 0 := by
  rw [discretePKMatrix_def, Matrix.sub_mulVec]
  simp only [← Matrix.mulVec_mulVec, spaceTimeEx_mulVec_const, spaceTimeEy_mulVec_const,
    Matrix.mulVec_zero, sub_self]

/-- Constant primal nodal fields lie in the left kernel of `discretePKMatrix`. -/
@[simp]
theorem const_dotProduct_discretePKMatrix_mulVec {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (u : PrimalNodeIdx N Nt → ℝ) :
    (fun _ ↦ c) ⬝ᵥ (discretePKMatrix ξ η τ Pw *ᵥ u) = 0 := by
  rw [dotProduct_mulVec_eq, transpose_discretePKMatrix, Matrix.neg_mulVec,
    discretePKMatrix_mulVec_const, neg_zero, zero_dotProduct]

/-- Zero gauge pressure produces the zero discrete Piola–Kirchhoff operator. -/
@[simp]
theorem discretePKMatrix_zero {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) :
    discretePKMatrix ξ η τ (fun _ _ _ ↦ 0) = 0 := by
  rw [discretePKMatrix_def, pressureEdgeMatrix_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self]

/-! ## 3. Velocity Mass Matrix, Dual Momentum Mass Matrix, and Constitutive Reduction -/

/-- Reference-density-weighted primal temporal-edge velocity mass matrix $\mathbb{M}_{\rho_0}$. -/
noncomputable def velocityMassMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) : Matrix (TauEdgeIdx N Nt) (TauEdgeIdx N Nt) ℝ :=
  Matrix.of fun a b ↦ spaceTimeRefIntegral
    (fun x y t ↦ ρ₀ * psi1TauBasis ξ η τ a x y t * psi1TauBasis ξ η τ b x y t)

/-- Unapplied definitional unfolding of `velocityMassMatrix`. -/
theorem velocityMassMatrix_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) : velocityMassMatrix ξ η τ ρ₀ = Matrix.of fun a b ↦
      spaceTimeRefIntegral
        (fun x y t ↦ ρ₀ * psi1TauBasis ξ η τ a x y t * psi1TauBasis ξ η τ b x y t) := by rfl

/-- Entrywise evaluation formula for `velocityMassMatrix`. -/
@[simp, grind =]
theorem velocityMassMatrix_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (a b : TauEdgeIdx N Nt) :
    velocityMassMatrix ξ η τ ρ₀ a b = spaceTimeRefIntegral
      (fun x y t ↦ ρ₀ * psi1TauBasis ξ η τ a x y t * psi1TauBasis ξ η τ b x y t) := by rfl

/-- Inverse-density-weighted dual momentum mass matrix on $\widetilde{\Psi}_2^\tau$. -/
noncomputable def dualMomentumMassMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) : Matrix (TauEdgeIdx N Nt) (TauEdgeIdx N Nt) ℝ :=
  Matrix.of fun a b ↦ spaceTimeRefIntegral
    (fun x y t ↦ ρ₀⁻¹ * dualPsi2TauBasis ξ η τ a x y t * dualPsi2TauBasis ξ η τ b x y t)

/-- Unapplied definitional unfolding of `dualMomentumMassMatrix`. -/
theorem dualMomentumMassMatrix_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) : dualMomentumMassMatrix ξ η τ ρ₀ = Matrix.of fun a b ↦
      spaceTimeRefIntegral
        (fun x y t ↦
          ρ₀⁻¹ * dualPsi2TauBasis ξ η τ a x y t * dualPsi2TauBasis ξ η τ b x y t) := by rfl

/-- Entrywise evaluation formula for `dualMomentumMassMatrix`. -/
@[simp, grind =]
theorem dualMomentumMassMatrix_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (a b : TauEdgeIdx N Nt) :
    dualMomentumMassMatrix ξ η τ ρ₀ a b = spaceTimeRefIntegral
      (fun x y t ↦ ρ₀⁻¹ * dualPsi2TauBasis ξ η τ a x y t * dualPsi2TauBasis ξ η τ b x y t) := by
  rfl

/-- Tensor-product factorization of `velocityMassMatrix` into 1D nodal and edge mass matrices. -/
theorem velocityMassMatrix_tensor_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (i i' : Fin (N + 1)) (j j' : Fin (N + 1)) (k k' : Fin Nt) :
    velocityMassMatrix ξ η τ ρ₀ (i, j, k) (i', j', k') =
      ρ₀ * (FiniteElement.nodalMass1D ξ i i' * FiniteElement.nodalMass1D η j j' *
        FiniteElement.edgeMass1D τ k k') := by
  rw [velocityMassMatrix_apply]
  have hpt : (fun x y t ↦
      ρ₀ * psi1TauBasis ξ η τ (i, j, k) x y t * psi1TauBasis ξ η τ (i', j', k') x y t) =
      fun x y t ↦ ρ₀ * (((FiniteElement.nodalPoly ξ i).eval x *
        (FiniteElement.nodalPoly ξ i').eval x) *
        ((FiniteElement.nodalPoly η j).eval y * (FiniteElement.nodalPoly η j').eval y) *
        ((FiniteElement.edgePoly τ k).eval t * (FiniteElement.edgePoly τ k').eval t)) := by
    ext x y t; simp only [psi1TauBasis_apply]; ring
  rw [hpt, spaceTimeRefIntegral_const_mul, spaceTimeRefIntegral_mul,
    FiniteElement.nodalMass1D_apply, FiniteElement.nodalMass1D_apply,
    FiniteElement.edgeMass1D_apply]

/-- Tensor-product factorization of `dualMomentumMassMatrix` into 1D inverse mass matrices. -/
theorem dualMomentumMassMatrix_tensor_apply {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (ρ₀ : ℝ) (i i' : Fin (N + 1)) (j j' : Fin (N + 1))
    (k k' : Fin Nt) :
    dualMomentumMassMatrix ξ η τ ρ₀ (i, j, k) (i', j', k') =
      ρ₀⁻¹ * ((FiniteElement.nodalMass1D ξ)⁻¹ i i' * (FiniteElement.nodalMass1D η)⁻¹ j j' *
        (FiniteElement.edgeMass1D τ)⁻¹ k k') := by
  rw [dualMomentumMassMatrix_apply]
  have hpt : (fun x y t ↦ ρ₀⁻¹ * dualPsi2TauBasis ξ η τ (i, j, k) x y t *
      dualPsi2TauBasis ξ η τ (i', j', k') x y t) =
      fun x y t ↦ ρ₀⁻¹ * (((FiniteElement.dualEdgePoly ξ i).eval x *
        (FiniteElement.dualEdgePoly ξ i').eval x) *
        ((FiniteElement.dualEdgePoly η j).eval y * (FiniteElement.dualEdgePoly η j').eval y) *
        ((FiniteElement.dualNodalPoly τ k).eval t * (FiniteElement.dualNodalPoly τ k').eval t)) :=
    by ext x y t; simp only [dualPsi2TauBasis_apply]; ring
  rw [hpt, spaceTimeRefIntegral_const_mul, spaceTimeRefIntegral_mul,
    ← FiniteElement.polyMassMatrix_apply (-1) 1 (FiniteElement.dualEdgePoly ξ),
    ← FiniteElement.polyMassMatrix_apply (-1) 1 (FiniteElement.dualEdgePoly η),
    ← FiniteElement.polyMassMatrix_apply (-1) 1 (FiniteElement.dualNodalPoly τ),
    FiniteElement.polyMassMatrix_dualEdgePoly hξ, FiniteElement.polyMassMatrix_dualEdgePoly hη,
    FiniteElement.polyMassMatrix_dualNodalPoly hτ]

/-- Bilinear integral identity for `velocityMassMatrix`. -/
theorem dotProduct_velocityMassMatrix_mulVec {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (u v : TauEdgeIdx N Nt → ℝ) :
    u ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ v) = spaceTimeRefIntegral
      (fun x y t ↦ ρ₀ * psi1TauExpand ξ η τ u x y t * psi1TauExpand ξ η τ v x y t) := by
  rw [velocityMassMatrix_def, dotProduct_weighted_basisMatrix_mulVec continuous_const
    (fun a ↦ by simpa only [psi1TauBasis_apply] using continuous_poly3 _ _ _)
    (fun b ↦ by simpa only [psi1TauBasis_apply] using continuous_poly3 _ _ _) u v]
  simp_rw [psi1TauExpand_apply, psi1TauBasis_apply]

/-- Quadratic-form $L^2([-1, 1]^3)$ energy identity for `velocityMassMatrix`. -/
theorem dotProduct_velocityMassMatrix_mulVec_self {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (v : TauEdgeIdx N Nt → ℝ) :
    v ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ v) =
      ρ₀ * spaceTimeRefIntegral (fun x y t ↦ (psi1TauExpand ξ η τ v x y t) ^ 2) := by
  rw [dotProduct_velocityMassMatrix_mulVec, ← spaceTimeRefIntegral_const_mul]
  congr 1; ext x y t; ring

/-- Bilinear integral identity for `dualMomentumMassMatrix`. -/
theorem dotProduct_dualMomentumMassMatrix_mulVec {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (u v : TauEdgeIdx N Nt → ℝ) :
    u ⬝ᵥ (dualMomentumMassMatrix ξ η τ ρ₀ *ᵥ v) = spaceTimeRefIntegral
      (fun x y t ↦ ρ₀⁻¹ * dualPsi2TauExpand ξ η τ u x y t * dualPsi2TauExpand ξ η τ v x y t) := by
  rw [dualMomentumMassMatrix_def, dotProduct_weighted_basisMatrix_mulVec continuous_const
    (fun a ↦ by simpa only [dualPsi2TauBasis_apply] using continuous_poly3 _ _ _)
    (fun b ↦ by simpa only [dualPsi2TauBasis_apply] using continuous_poly3 _ _ _) u v]
  simp_rw [dualPsi2TauExpand_apply, dualPsi2TauBasis_apply]

/-- Symmetry of `velocityMassMatrix`. -/
theorem isSymm_velocityMassMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) : (velocityMassMatrix ξ η τ ρ₀).IsSymm :=
  Matrix.IsSymm.ext fun a b ↦ by simp only [velocityMassMatrix_apply]; congr 1; ext x y t; ring

/-- Symmetry of `(velocityMassMatrix ξ η τ ρ₀)⁻¹`. -/
theorem isSymm_inv_velocityMassMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) : (velocityMassMatrix ξ η τ ρ₀)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_velocityMassMatrix ξ η τ ρ₀).eq]

private lemma exists_mem_Ioo_psi1TauExpand_ne_zero {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) {v : TauEdgeIdx N Nt → ℝ} (hv : v ≠ 0) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, ∃ y ∈ Set.Ioo (-1 : ℝ) 1, ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
      psi1TauExpand ξ η τ v x y t ≠ 0 := by
  have hcont : Continuous fun p : ℝ × ℝ × ℝ ↦
      psi1TauExpand ξ η τ v p.1 p.2.1 p.2.2 * dualPsi2TauExpand ξ η τ v p.1 p.2.1 p.2.2 := by
    simp_rw [psi1TauExpand_apply, dualPsi2TauExpand_apply]
    exact (continuous_expand3 _ _ _ v).mul (continuous_expand3 _ _ _ v)
  by_contra! hall
  have hint0 : spaceTimeRefIntegral (fun x y t ↦
      psi1TauExpand ξ η τ v x y t * dualPsi2TauExpand ξ η τ v x y t) = 0 := by
    rw [spaceTimeRefIntegral_eq_prodIntegral hcont, MeasureTheory.integral_eq_zero_of_ae]
    have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioc (-1 : ℝ) 1), x ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact MeasureTheory.ae_restrict_mem measurableSet_Ioo
    have h2 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-1 : ℝ) 1))), q ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 :=
      (MeasureTheory.Measure.ae_prod_iff_ae_ae
        (measurableSet_Ioo.prod measurableSet_Ioo)).mpr <| h1.mono fun y hy ↦
        h1.mono fun t ht ↦ ⟨hy, ht⟩
    have hae : ∀ᵐ p : ℝ × ℝ × ℝ ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
        ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1)))),
        p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      (MeasureTheory.Measure.ae_prod_iff_ae_ae
        (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))).mpr <|
        h1.mono fun x hx ↦ h2.mono fun q hq ↦ ⟨hx, hq⟩
    filter_upwards [hae] with ⟨x, y, t⟩ ⟨hx, hy, ht⟩
    simp only [Pi.zero_apply]; rw [hall x hx y hy t ht, zero_mul]
  rw [spaceTimeRefIntegral_psi1Tau_mul_dualPsi2Tau hξ hη hτ v v] at hint0
  exact hv (dotProduct_self_eq_zero.mp hint0)

/-- Positive definiteness of `velocityMassMatrix` for `0 < ρ₀` and injective `ξ, η, τ`. -/
theorem posDef_velocityMassMatrix {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hτ : Function.Injective τ) :
    (velocityMassMatrix ξ η τ ρ₀).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_velocityMassMatrix ξ η τ ρ₀)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_velocityMassMatrix_mulVec_self]
  obtain ⟨x₀, hx₀, y₀, hy₀, t₀, ht₀, hne⟩ := exists_mem_Ioo_psi1TauExpand_ne_zero hξ hη hτ hv
  have hcont : Continuous fun p : ℝ × ℝ × ℝ ↦ (psi1TauExpand ξ η τ v p.1 p.2.1 p.2.2) ^ 2 := by
    simp_rw [psi1TauExpand_apply]; exact (continuous_expand3 _ _ _ v).pow 2
  let S : Set (ℝ × ℝ × ℝ) := Set.Ioo (-1 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)
  have hpos : 0 < spaceTimeRefIntegral (fun x y t ↦ (psi1TauExpand ξ η τ v x y t) ^ 2) := by
    rw [spaceTimeRefIntegral_eq_prodIntegral hcont]
    have hint := MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun p ↦ sq_nonneg _) (integrable_ref3 hcont)
    refine hint.mpr ?_
    have hopen : IsOpen (Function.support (fun p : ℝ × ℝ × ℝ ↦
        (psi1TauExpand ξ η τ v p.1 p.2.1 p.2.2) ^ 2) ∩ S) :=
      hcont.isOpen_support.inter (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
    have hne_pt : (x₀, y₀, t₀) ∈ Function.support (fun p : ℝ × ℝ × ℝ ↦
        (psi1TauExpand ξ η τ v p.1 p.2.1 p.2.2) ^ 2) ∩ S :=
      ⟨Function.mem_support.mpr (pow_ne_zero 2 hne), hx₀, hy₀, ht₀⟩
    have hsub : Function.support (fun p : ℝ × ℝ × ℝ ↦
        (psi1TauExpand ξ η τ v p.1 p.2.1 p.2.2) ^ 2) ∩ S ⊆
        Function.support fun p : ℝ × ℝ × ℝ ↦ (psi1TauExpand ξ η τ v p.1 p.2.1 p.2.2) ^ 2 :=
      Set.inter_subset_left
    have hvol : 0 < ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
        ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))))
        (Function.support (fun p : ℝ × ℝ × ℝ ↦
          (psi1TauExpand ξ η τ v p.1 p.2.1 p.2.2) ^ 2) ∩ S) := by
      rw [Measure.prod_restrict, Measure.prod_restrict,
        Measure.restrict_apply hopen.measurableSet, Set.inter_eq_left.mpr
          (Set.inter_subset_right.trans (Set.prod_mono Set.Ioo_subset_Ioc_self
            (Set.prod_mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self)))]
      exact hopen.measure_pos volume ⟨(x₀, y₀, t₀), hne_pt⟩
    exact hvol.trans_le (MeasureTheory.measure_mono hsub)
  exact mul_pos hρ hpos

/-- Invertibility of `velocityMassMatrix` for `0 < ρ₀` and injective `ξ, η, τ`. -/
theorem isUnit_velocityMassMatrix {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hτ : Function.Injective τ) :
    IsUnit (velocityMassMatrix ξ η τ ρ₀) :=
  (posDef_velocityMassMatrix hρ hξ hη hτ).isUnit

private lemma velocityMassMatrix_eq_of {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) :
    velocityMassMatrix ξ η τ ρ₀ = Matrix.of fun p q : TauEdgeIdx N Nt ↦
      ρ₀ * (FiniteElement.nodalMass1D ξ p.1 q.1 * FiniteElement.nodalMass1D η p.2.1 q.2.1 *
        FiniteElement.edgeMass1D τ p.2.2 q.2.2) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩; exact velocityMassMatrix_tensor_apply ξ η τ ρ₀ i i' j j' k k'

/-- Exact dual mass-matrix inversion identity `dualMomentumMassMatrix = velocityMassMatrix⁻¹`. -/
theorem dualMomentumMassMatrix_eq_inv_velocityMassMatrix {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hτ : Function.Injective τ) :
    dualMomentumMassMatrix ξ η τ ρ₀ = (velocityMassMatrix ξ η τ ρ₀)⁻¹ := by
  have hMξ := Matrix.mul_nonsing_inv _
    ((FiniteElement.nodalMass1D ξ).isUnit_iff_isUnit_det.mp (FiniteElement.isUnit_nodalMass1D hξ))
  have hMη := Matrix.mul_nonsing_inv _
    ((FiniteElement.nodalMass1D η).isUnit_iff_isUnit_det.mp (FiniteElement.isUnit_nodalMass1D hη))
  have hMτ := Matrix.mul_nonsing_inv _
    ((FiniteElement.edgeMass1D τ).isUnit_iff_isUnit_det.mp (FiniteElement.isUnit_edgeMass1D hτ))
  have hd_eq : dualMomentumMassMatrix ξ η τ ρ₀ = Matrix.of fun p q : TauEdgeIdx N Nt ↦
      ρ₀⁻¹ * ((FiniteElement.nodalMass1D ξ)⁻¹ p.1 q.1 *
        (FiniteElement.nodalMass1D η)⁻¹ p.2.1 q.2.1 *
        (FiniteElement.edgeMass1D τ)⁻¹ p.2.2 q.2.2) := by
    ext ⟨i, j, k⟩ ⟨i', j', k'⟩
    exact dualMomentumMassMatrix_tensor_apply hξ hη hτ ρ₀ i i' j j' k k'
  have hmul : velocityMassMatrix ξ η τ ρ₀ * dualMomentumMassMatrix ξ η τ ρ₀ = 1 := by
    rw [velocityMassMatrix_eq_of, hd_eq, tensor3_matrix_mul, mul_inv_cancel₀ hρ.ne',
      hMξ, hMη, hMτ, tensor3_one_eq_smul_one, one_smul]
  have hdet : IsUnit (velocityMassMatrix ξ η τ ρ₀).det :=
    (velocityMassMatrix ξ η τ ρ₀).isUnit_iff_isUnit_det.mp
      (isUnit_velocityMassMatrix hρ hξ hη hτ)
  calc dualMomentumMassMatrix ξ η τ ρ₀
      = ((velocityMassMatrix ξ η τ ρ₀)⁻¹ * velocityMassMatrix ξ η τ ρ₀) *
          dualMomentumMassMatrix ξ η τ ρ₀ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (velocityMassMatrix ξ η τ ρ₀)⁻¹ := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- Equivalence between `(velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N Nt *ᵥ φ = 0` and
`π = velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φ)`. -/
theorem algebraicConstitutive_iff_eq_mulVec {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hτ : Function.Injective τ)
    (π : TauEdgeIdx N Nt → ℝ) (φ : PrimalNodeIdx N Nt → ℝ) :
    (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N Nt *ᵥ φ = 0 ↔
      π = velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φ) := by
  have hdet : IsUnit (velocityMassMatrix ξ η τ ρ₀).det :=
    (velocityMassMatrix ξ η τ ρ₀).isUnit_iff_isUnit_det.mp
      (isUnit_velocityMassMatrix hρ hξ hη hτ)
  rw [sub_eq_zero]
  exact ⟨fun h ↦ by calc
      π = (velocityMassMatrix ξ η τ ρ₀ * (velocityMassMatrix ξ η τ ρ₀)⁻¹) *ᵥ π := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      _ = velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φ) := by
          rw [← Matrix.mulVec_mulVec, h],
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]⟩

/-- Equivalence between the discrete weak constitutive equation tested against all dual momentum
cochains `lam` and `(velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N Nt *ᵥ φ = 0`. -/
theorem weakConstitutive_iff_algebraicConstitutive {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hτ : Function.Injective τ)
    (π : TauEdgeIdx N Nt → ℝ) (φ : PrimalNodeIdx N Nt → ℝ) :
    (∀ lam : TauEdgeIdx N Nt → ℝ,
      spaceTimeRefIntegral (fun x y t ↦
        ρ₀⁻¹ * dualPsi2TauExpand ξ η τ π x y t * dualPsi2TauExpand ξ η τ lam x y t -
        deriv (fun s ↦ psi0Expand ξ η τ φ x y s) t * dualPsi2TauExpand ξ η τ lam x y t) = 0) ↔
      (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N Nt *ᵥ φ = 0 := by
  have hred : ∀ lam : TauEdgeIdx N Nt → ℝ,
      spaceTimeRefIntegral (fun x y t ↦
        ρ₀⁻¹ * dualPsi2TauExpand ξ η τ π x y t * dualPsi2TauExpand ξ η τ lam x y t -
        deriv (fun s ↦ psi0Expand ξ η τ φ x y s) t * dualPsi2TauExpand ξ η τ lam x y t) =
      lam ⬝ᵥ ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N Nt *ᵥ φ) := fun lam ↦ by
    have hc1 : Continuous fun p : ℝ × ℝ × ℝ ↦ ρ₀⁻¹ *
        dualPsi2TauExpand ξ η τ π p.1 p.2.1 p.2.2 *
        dualPsi2TauExpand ξ η τ lam p.1 p.2.1 p.2.2 := by
      simp_rw [dualPsi2TauExpand_apply]
      exact (continuous_const.mul (continuous_expand3 _ _ _ π)).mul (continuous_expand3 _ _ _ lam)
    have hc2 : Continuous fun p : ℝ × ℝ × ℝ ↦
        deriv (fun s ↦ psi0Expand ξ η τ φ p.1 p.2.1 s) p.2.2 *
        dualPsi2TauExpand ξ η τ lam p.1 p.2.1 p.2.2 := by
      simp_rw [deriv_t_psi0Expand hτ, psi1TauExpand_apply, dualPsi2TauExpand_apply]
      exact (continuous_expand3 _ _ _ _).mul (continuous_expand3 _ _ _ lam)
    have hsym : (fun x y t ↦
        ρ₀⁻¹ * dualPsi2TauExpand ξ η τ π x y t * dualPsi2TauExpand ξ η τ lam x y t) =
        fun x y t ↦ ρ₀⁻¹ * dualPsi2TauExpand ξ η τ lam x y t *
          dualPsi2TauExpand ξ η τ π x y t := by ext x y t; ring
    rw [spaceTimeRefIntegral_sub hc1 hc2, hsym, ← dotProduct_dualMomentumMassMatrix_mulVec,
      dualMomentumMassMatrix_eq_inv_velocityMassMatrix hρ hξ hη hτ,
      spaceTimeRefIntegral_deriv_t_psi0_mul_dualPsi2Tau hξ hη hτ φ lam,
      ← spaceTimeEt_mulVec, dotProduct_comm (spaceTimeEt N Nt *ᵥ φ) lam, dotProduct_sub]
  simp_rw [hred]
  exact ⟨eq_zero_of_forall_dotProduct_eq_zero, fun h lam ↦ by rw [h, dotProduct_zero]⟩

/-- Pointwise basis-duality identity: expanding `velocityMassMatrix ξ η τ ρ₀ *ᵥ V` in
`dualPsi2TauExpand` reproduces `ρ₀ * psi1TauExpand ξ η τ V`. -/
theorem dualPsi2TauExpand_velocityMassMatrix_mulVec {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (ρ₀ : ℝ) (V : TauEdgeIdx N Nt → ℝ) (x y t : ℝ) :
    dualPsi2TauExpand ξ η τ (velocityMassMatrix ξ η τ ρ₀ *ᵥ V) x y t =
      ρ₀ * psi1TauExpand ξ η τ V x y t := by
  let Minv : Matrix (TauEdgeIdx N Nt) (TauEdgeIdx N Nt) ℝ :=
    Matrix.of fun p q ↦ 1 * ((FiniteElement.nodalMass1D ξ)⁻¹ p.1 q.1 *
      (FiniteElement.nodalMass1D η)⁻¹ p.2.1 q.2.1 * (FiniteElement.edgeMass1D τ)⁻¹ p.2.2 q.2.2)
  have hbasis : ∀ b : TauEdgeIdx N Nt, dualPsi2TauBasis ξ η τ b x y t =
      ∑ a : TauEdgeIdx N Nt, Minv a b * psi1TauBasis ξ η τ a x y t := fun ⟨i', j', k'⟩ ↦ by
    rw [dualPsi2TauBasis_apply, FiniteElement.eval_dualEdgePoly, FiniteElement.eval_dualEdgePoly,
      FiniteElement.eval_dualNodalPoly, ← one_mul ((∑ j, _) * (∑ j, _) * (∑ j, _)),
      mul_three_sums, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Minv, Matrix.of_apply, psi1TauBasis_apply]; ring
  have hMξ := Matrix.nonsing_inv_mul _
    ((FiniteElement.nodalMass1D ξ).isUnit_iff_isUnit_det.mp (FiniteElement.isUnit_nodalMass1D hξ))
  have hMη := Matrix.nonsing_inv_mul _
    ((FiniteElement.nodalMass1D η).isUnit_iff_isUnit_det.mp (FiniteElement.isUnit_nodalMass1D hη))
  have hMτ := Matrix.nonsing_inv_mul _
    ((FiniteElement.edgeMass1D τ).isUnit_iff_isUnit_det.mp (FiniteElement.isUnit_edgeMass1D hτ))
  have hprod : Minv * velocityMassMatrix ξ η τ ρ₀ = ρ₀ • 1 := by
    rw [velocityMassMatrix_eq_of, tensor3_matrix_mul, one_mul, hMξ, hMη, hMτ,
      tensor3_one_eq_smul_one]
  rw [congrFun (congrFun (congrFun
      (dualPsi2TauExpand_def ξ η τ (velocityMassMatrix ξ η τ ρ₀ *ᵥ V)) x) y) t,
    congrFun (congrFun (congrFun (psi1TauExpand_def ξ η τ V) x) y) t]
  simp_rw [hbasis, Finset.mul_sum]; rw [Finset.sum_comm]
  have hrow : ∀ a : TauEdgeIdx N Nt, (∑ b : TauEdgeIdx N Nt,
      (velocityMassMatrix ξ η τ ρ₀ *ᵥ V) b * (Minv a b * psi1TauBasis ξ η τ a x y t)) =
      ((Minv * velocityMassMatrix ξ η τ ρ₀) *ᵥ V) a * psi1TauBasis ξ η τ a x y t := fun a ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hrow, hprod, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

/-- Pointwise constitutive identity: if
`(velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N Nt *ᵥ φ = 0` with `0 < ρ₀` and injective
`ξ, η, τ`, then
`dualPsi2TauExpand ξ η τ π x y t = ρ₀ * deriv (fun s ↦ psi0Expand ξ η τ φ x y s) t`
at every `(x, y, t)`. -/
theorem dualPsi2TauExpand_eq_rho_mul_deriv_t_of_constitutive {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) {π : TauEdgeIdx N Nt → ℝ} {φ : PrimalNodeIdx N Nt → ℝ}
    (hconst : (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N Nt *ᵥ φ = 0) (x y t : ℝ) :
    dualPsi2TauExpand ξ η τ π x y t = ρ₀ * deriv (fun s ↦ psi0Expand ξ η τ φ x y s) t := by
  rw [(algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ π φ).mp hconst,
    dualPsi2TauExpand_velocityMassMatrix_mulVec hξ hη hτ, spaceTimeEt_mulVec,
    deriv_t_psi0Expand hτ]

/-! ## 4. Initial Flow-Map Constraint and Full `6 × 6` Discrete Space-Time System -/

/-- Equivalence between the weak spatial Lagrange-multiplier initial flow-map constraint at
`t = -1` and `(temporalTraceInit N Nt)ᵀ *ᵥ φ = φ0`. -/
theorem weakInitialFlowMap_iff_traceEq {N Nt : ℕ} {ξ η : Fin (N + 1) → ℝ}
    {τ : Fin (Nt + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (hτ0 : τ 0 = -1)
    (φ : PrimalNodeIdx N Nt → ℝ) (φ0 : SpatialNodeIdx N → ℝ) :
    (∀ lam : SpatialNodeIdx N → ℝ, spatialRefIntegral (fun x y ↦
      spatialDualExpand ξ η lam x y *
        (psi0Expand ξ η τ φ x y (-1) - spatialPrimalExpand ξ η φ0 x y)) = 0) ↔
      (temporalTraceInit N Nt)ᵀ *ᵥ φ = φ0 := by
  have hred : ∀ lam : SpatialNodeIdx N → ℝ, spatialRefIntegral (fun x y ↦
      spatialDualExpand ξ η lam x y *
        (psi0Expand ξ η τ φ x y (-1) - spatialPrimalExpand ξ η φ0 x y)) =
      lam ⬝ᵥ ((temporalTraceInit N Nt)ᵀ *ᵥ φ - φ0) := fun lam ↦ by
    have hpt : (fun x y ↦ spatialDualExpand ξ η lam x y *
        (psi0Expand ξ η τ φ x y (-1) - spatialPrimalExpand ξ η φ0 x y)) =
        fun x y ↦ spatialPrimalExpand ξ η ((temporalTraceInit N Nt)ᵀ *ᵥ φ - φ0) x y *
          spatialDualExpand ξ η lam x y := by
      ext x y; rw [← hτ0, psi0Expand_at_tau hτ ξ η φ 0 x y, ← transpose_temporalTraceInit_mulVec]
      simp only [spatialPrimalExpand_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
    rw [hpt, spatialRefIntegral_primal_mul_dual hξ hη, dotProduct_comm]
  simp_rw [hred]; rw [← sub_eq_zero]
  exact ⟨eq_zero_of_forall_dotProduct_eq_zero, fun h lam ↦ by rw [h, dotProduct_zero]⟩

/-- Assembled `6 × 6` block-matrix discrete space-time system for
`(πx, πy, φx, φy, πhat1_x, πhat1_y)` given initial data `(φ0_x, φ0_y, πhat0_x, πhat0_y)`. -/
def IsDiscreteSpaceTimeSolution {N Nt : ℕ}
    (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ)
    (πx πy : TauEdgeIdx N Nt → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ)
    (πhat1_x πhat1_y : SpatialNodeIdx N → ℝ) : Prop :=
  (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πx - spaceTimeEt N Nt *ᵥ φx = 0 ∧
  (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πy - spaceTimeEt N Nt *ᵥ φy = 0 ∧
  (spaceTimeEt N Nt)ᵀ *ᵥ πx + discretePKMatrix ξ η τ Pw *ᵥ φy -
    temporalTraceFinal N Nt *ᵥ πhat1_x = -(temporalTraceInit N Nt *ᵥ πhat0_x) ∧
  (spaceTimeEt N Nt)ᵀ *ᵥ πy - discretePKMatrix ξ η τ Pw *ᵥ φx -
    temporalTraceFinal N Nt *ᵥ πhat1_y = -(temporalTraceInit N Nt *ᵥ πhat0_y) ∧
  (temporalTraceInit N Nt)ᵀ *ᵥ φx = φ0_x ∧
  (temporalTraceInit N Nt)ᵀ *ᵥ φy = φ0_y

/-- Unapplied definitional unfolding of `IsDiscreteSpaceTimeSolution`. -/
theorem isDiscreteSpaceTimeSolution_def {N Nt : ℕ}
    (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) :
    IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y =
      fun πx πy φx φy πhat1_x πhat1_y ↦
        (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πx - spaceTimeEt N Nt *ᵥ φx = 0 ∧
        (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πy - spaceTimeEt N Nt *ᵥ φy = 0 ∧
        (spaceTimeEt N Nt)ᵀ *ᵥ πx + discretePKMatrix ξ η τ Pw *ᵥ φy -
          temporalTraceFinal N Nt *ᵥ πhat1_x = -(temporalTraceInit N Nt *ᵥ πhat0_x) ∧
        (spaceTimeEt N Nt)ᵀ *ᵥ πy - discretePKMatrix ξ η τ Pw *ᵥ φx -
          temporalTraceFinal N Nt *ᵥ πhat1_y = -(temporalTraceInit N Nt *ᵥ πhat0_y) ∧
        (temporalTraceInit N Nt)ᵀ *ᵥ φx = φ0_x ∧
        (temporalTraceInit N Nt)ᵀ *ᵥ φy = φ0_y := by rfl

/-- Pointwise characterization of `IsDiscreteSpaceTimeSolution`. -/
@[simp, grind =]
theorem isDiscreteSpaceTimeSolution_iff {N Nt : ℕ}
    (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ)
    (πx πy : TauEdgeIdx N Nt → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ)
    (πhat1_x πhat1_y : SpatialNodeIdx N → ℝ) :
    IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y ↔
      (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πx - spaceTimeEt N Nt *ᵥ φx = 0 ∧
      (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πy - spaceTimeEt N Nt *ᵥ φy = 0 ∧
      (spaceTimeEt N Nt)ᵀ *ᵥ πx + discretePKMatrix ξ η τ Pw *ᵥ φy -
        temporalTraceFinal N Nt *ᵥ πhat1_x = -(temporalTraceInit N Nt *ᵥ πhat0_x) ∧
      (spaceTimeEt N Nt)ᵀ *ᵥ πy - discretePKMatrix ξ η τ Pw *ᵥ φx -
        temporalTraceFinal N Nt *ᵥ πhat1_y = -(temporalTraceInit N Nt *ᵥ πhat0_y) ∧
      (temporalTraceInit N Nt)ᵀ *ᵥ φx = φ0_x ∧
      (temporalTraceInit N Nt)ᵀ *ᵥ φy = φ0_y := by rfl

private lemma prop_rearr6 {P Cx Cy Mx My Ix Iy : Prop} (h : P ↔ Mx ∧ My) :
    (P ∧ Cx ∧ Cy ∧ Ix ∧ Iy) ↔ (Cx ∧ Cy ∧ Mx ∧ My ∧ Ix ∧ Iy) := by tauto

/-- Main Section 5 algebraic-reduction theorem: equivalence between the discrete weak variational
formulation (tested against all primal variations `ϕx, ϕy`, all dual momentum test cochains
`lam_x, lam_y`, and all spatial initial Lagrange multipliers `lam0_x, lam0_y`) and
`IsDiscreteSpaceTimeSolution`. -/
theorem discreteVariational_iff_isDiscreteSpaceTimeSolution {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} {Pw : ℝ → ℝ → ℝ → ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (hτ0 : τ 0 = -1) (hτ1 : τ (Fin.last Nt) = 1)
    (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ)
    (πx πy : TauEdgeIdx N Nt → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ)
    (πhat1_x πhat1_y : SpatialNodeIdx N → ℝ) :
    ((∀ ϕx ϕy : PrimalNodeIdx N Nt → ℝ,
        spaceTimeRefIntegral (fun x y t ↦
          dualPsi2TauExpand ξ η τ πx x y t * deriv (fun s ↦ psi0Expand ξ η τ ϕx x y s) t +
          dualPsi2TauExpand ξ η τ πy x y t * deriv (fun s ↦ psi0Expand ξ η τ ϕy x y s) t) -
        spatialRefIntegral (fun x y ↦
          psi0Expand ξ η τ ϕx x y 1 * spatialDualExpand ξ η πhat1_x x y +
          psi0Expand ξ η τ ϕy x y 1 * spatialDualExpand ξ η πhat1_y x y) +
        spatialRefIntegral (fun x y ↦
          psi0Expand ξ η τ ϕx x y (-1) * spatialDualExpand ξ η πhat0_x x y +
          psi0Expand ξ η τ ϕy x y (-1) * spatialDualExpand ξ η πhat0_y x y) +
        spaceTimeRefIntegral (fun x y t ↦
          matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
            (discreteGrad2DMatrix ξ η τ ϕx ϕy x y t)) = 0) ∧
      (∀ lam_x : TauEdgeIdx N Nt → ℝ, spaceTimeRefIntegral (fun x y t ↦
          ρ₀⁻¹ * dualPsi2TauExpand ξ η τ πx x y t * dualPsi2TauExpand ξ η τ lam_x x y t -
          deriv (fun s ↦ psi0Expand ξ η τ φx x y s) t *
            dualPsi2TauExpand ξ η τ lam_x x y t) = 0) ∧
      (∀ lam_y : TauEdgeIdx N Nt → ℝ, spaceTimeRefIntegral (fun x y t ↦
          ρ₀⁻¹ * dualPsi2TauExpand ξ η τ πy x y t * dualPsi2TauExpand ξ η τ lam_y x y t -
          deriv (fun s ↦ psi0Expand ξ η τ φy x y s) t *
            dualPsi2TauExpand ξ η τ lam_y x y t) = 0) ∧
      (∀ lam0_x : SpatialNodeIdx N → ℝ, spatialRefIntegral (fun x y ↦
          spatialDualExpand ξ η lam0_x x y *
            (psi0Expand ξ η τ φx x y (-1) - spatialPrimalExpand ξ η φ0_x x y)) = 0) ∧
      (∀ lam0_y : SpatialNodeIdx N → ℝ, spatialRefIntegral (fun x y ↦
          spatialDualExpand ξ η lam0_y x y *
            (psi0Expand ξ η τ φy x y (-1) - spatialPrimalExpand ξ η φ0_y x y)) = 0)) ↔
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y := by
  rw [isDiscreteSpaceTimeSolution_iff,
    weakConstitutive_iff_algebraicConstitutive hρ hξ hη hτ πx φx,
    weakConstitutive_iff_algebraicConstitutive hρ hξ hη hτ πy φy,
    weakInitialFlowMap_iff_traceEq hξ hη hτ hτ0 φx φ0_x,
    weakInitialFlowMap_iff_traceEq hξ hη hτ hτ0 φy φ0_y]
  refine prop_rearr6 ?_
  let Rx : PrimalNodeIdx N Nt → ℝ :=
    (spaceTimeEt N Nt)ᵀ *ᵥ πx + discretePKMatrix ξ η τ Pw *ᵥ φy -
      temporalTraceFinal N Nt *ᵥ πhat1_x + temporalTraceInit N Nt *ᵥ πhat0_x
  let Ry : PrimalNodeIdx N Nt → ℝ :=
    (spaceTimeEt N Nt)ᵀ *ᵥ πy - discretePKMatrix ξ η τ Pw *ᵥ φx -
      temporalTraceFinal N Nt *ᵥ πhat1_y + temporalTraceInit N Nt *ᵥ πhat0_y
  trans (∀ ϕx ϕy : PrimalNodeIdx N Nt → ℝ, ϕx ⬝ᵥ Rx + ϕy ⬝ᵥ Ry = 0)
  · refine forall₂_congr fun ϕx ϕy ↦ ?_
    have hc_kin : ∀ (π : TauEdgeIdx N Nt → ℝ) (ϕ : PrimalNodeIdx N Nt → ℝ),
        Continuous fun p : ℝ × ℝ × ℝ ↦ dualPsi2TauExpand ξ η τ π p.1 p.2.1 p.2.2 *
          deriv (fun s ↦ psi0Expand ξ η τ ϕ p.1 p.2.1 s) p.2.2 := fun π ϕ ↦ by
      simp_rw [deriv_t_psi0Expand hτ, dualPsi2TauExpand_apply, psi1TauExpand_apply]
      exact (continuous_expand3 _ _ _ π).mul (continuous_expand3 _ _ _ _)
    rw [spaceTimeRefIntegral_add (hc_kin πx ϕx) (hc_kin πy ϕy),
      spaceTimeRefIntegral_dualPsi2Tau_mul_deriv_t_psi0 hξ hη hτ πx ϕx,
      spaceTimeRefIntegral_dualPsi2Tau_mul_deriv_t_psi0 hξ hη hτ πy ϕy,
      spatialRefIntegral_add
        ((continuous_psi0Expand_slice ξ η τ ϕx 1).mul (continuous_spatialDualExpand ξ η πhat1_x))
        ((continuous_psi0Expand_slice ξ η τ ϕy 1).mul (continuous_spatialDualExpand ξ η πhat1_y)),
      spatialRefIntegral_add
        ((continuous_psi0Expand_slice ξ η τ ϕx (-1)).mul
          (continuous_spatialDualExpand ξ η πhat0_x))
        ((continuous_psi0Expand_slice ξ η τ ϕy (-1)).mul
          (continuous_spatialDualExpand ξ η πhat0_y)),
      spaceTimeRefIntegral_pkStress_matInner hξ hη hPw]
    have hbx := boundaryTracePairing_eq_temporalTrace hξ hη hτ hτ0 hτ1 ϕx πhat0_x πhat1_x
    have hby := boundaryTracePairing_eq_temporalTrace hξ hη hτ hτ0 hτ1 ϕy πhat0_y πhat1_y
    simp only [Rx, Ry, dotProduct_add, dotProduct_sub]
    constructor <;> intro h <;> linarith
  · rw [← add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg]
    change (∀ ϕx ϕy, ϕx ⬝ᵥ Rx + ϕy ⬝ᵥ Ry = 0) ↔ Rx = 0 ∧ Ry = 0
    exact ⟨fun h ↦ ⟨eq_zero_of_forall_dotProduct_eq_zero fun ϕx ↦ by simpa using h ϕx 0,
      eq_zero_of_forall_dotProduct_eq_zero fun ϕy ↦ by simpa using h 0 ϕy⟩,
      fun ⟨hx, hy⟩ ϕx ϕy ↦ by rw [hx, hy, dotProduct_zero, dotProduct_zero, add_zero]⟩

private lemma sum_fin_succ_sub_castSucc : ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
    (∑ k : Fin n, (f k.succ - f k.castSucc)) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun k : Fin (n + 1) ↦ f k.castSucc)
    have hstep : (∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hstep, ih]; simp only [Fin.castSucc_zero, Fin.succ_last]; ring

private lemma spaceTimeEt_mulVec_spatial {N Nt : ℕ} (p : SpatialNodeIdx N → ℝ) :
    spaceTimeEt N Nt *ᵥ (fun (i, j, _) ↦ p (i, j)) = 0 := by
  ext ⟨i, j, k⟩; simp [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]

private lemma transpose_spaceTimeEt_mulVec_const_time {N Nt : ℕ} (p : SpatialNodeIdx N → ℝ) :
    (spaceTimeEt N Nt)ᵀ *ᵥ (fun (i, j, _) ↦ p (i, j)) =
      temporalTraceFinal N Nt *ᵥ p - temporalTraceInit N Nt *ᵥ p := by
  suffices h : ∀ ψ : PrimalNodeIdx N Nt → ℝ,
      ψ ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ (fun (i, j, _) ↦ p (i, j)) -
        (temporalTraceFinal N Nt *ᵥ p - temporalTraceInit N Nt *ᵥ p)) = 0 from
    sub_eq_zero.mp (eq_zero_of_forall_dotProduct_eq_zero h)
  intro ψ
  rw [dotProduct_sub, dotProduct_sub, dotProduct_mulVec_eq ψ (spaceTimeEt N Nt)ᵀ,
    Matrix.transpose_transpose, spaceTimeEt_mulVec, dotProduct_temporalTraceFinal_mulVec,
    dotProduct_temporalTraceInit_mulVec]
  have hlhs : (FiniteElement.tensorGrad ψ).2.2 ⬝ᵥ (fun (i, j, _) ↦ p (i, j)) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (ψ (i, j, Fin.last Nt) - ψ (i, j, 0)) * p (i, j) := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sum_fin_succ_sub_castSucc (fun k ↦ ψ (i, j, k)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [FiniteElement.tensorGrad_snd_snd_apply]
  rw [hlhs, sub_eq_zero, dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private def temporalAntideriv {N Nt : ℕ} (W : TauEdgeIdx N Nt → ℝ) : PrimalNodeIdx N Nt → ℝ :=
  fun (i, j, k) ↦ ∑ m : Fin Nt, if m.val < k.val then W (i, j, m) else 0

private lemma spaceTimeEt_mulVec_temporalAntideriv {N Nt : ℕ} (W : TauEdgeIdx N Nt → ℝ) :
    spaceTimeEt N Nt *ᵥ temporalAntideriv W = W := by
  ext ⟨i, j, k₀⟩
  rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
  dsimp only [temporalAntideriv]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k₀]
  · simp [Fin.val_succ, Fin.val_castSucc]
  · intro m _ hm
    have hne : m.val ≠ k₀.val := fun hval ↦ hm (Fin.ext hval)
    have hiff : m.val < k₀.val + 1 ↔ m.val < k₀.val := by omega
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hlt : m.val < k₀.val
    · simp [hlt, hiff.mpr hlt]
    · simp [hlt, mt hiff.mp hlt]
  · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim

private lemma zero_pressure_single_component_existsUnique {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀) (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hτ : Function.Injective τ)
    (φ0 πhat0 : SpatialNodeIdx N → ℝ) :
    ∃! s : (TauEdgeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) × (SpatialNodeIdx N → ℝ),
      (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ s.1 - spaceTimeEt N Nt *ᵥ s.2.1 = 0 ∧
      (spaceTimeEt N Nt)ᵀ *ᵥ s.1 - temporalTraceFinal N Nt *ᵥ s.2.2 =
        -(temporalTraceInit N Nt *ᵥ πhat0) ∧
      (temporalTraceInit N Nt)ᵀ *ᵥ s.2.1 = φ0 := by
  let π_sol : TauEdgeIdx N Nt → ℝ := fun (i, j, _) ↦ πhat0 (i, j)
  let V_sol : TauEdgeIdx N Nt → ℝ := (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π_sol
  let φ_sol : PrimalNodeIdx N Nt → ℝ :=
    (fun (i, j, _) ↦ φ0 (i, j)) + temporalAntideriv V_sol
  have hexist :
      (velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π_sol - spaceTimeEt N Nt *ᵥ φ_sol = 0 ∧
      (spaceTimeEt N Nt)ᵀ *ᵥ π_sol - temporalTraceFinal N Nt *ᵥ πhat0 =
        -(temporalTraceInit N Nt *ᵥ πhat0) ∧
      (temporalTraceInit N Nt)ᵀ *ᵥ φ_sol = φ0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mulVec_add, spaceTimeEt_mulVec_spatial, zero_add,
        spaceTimeEt_mulVec_temporalAntideriv, sub_self]
    · rw [transpose_spaceTimeEt_mulVec_const_time πhat0]; ext a; simp [Pi.sub_apply]
    · ext ⟨i, j⟩; rw [transpose_temporalTraceInit_mulVec]; simp [φ_sol, temporalAntideriv]
  refine ⟨(π_sol, φ_sol, πhat0), hexist, ?_⟩
  rintro ⟨π, φ, πhat1⟩ ⟨h1, h2, h3⟩; dsimp only at h1 h2 h3
  have h1_mul := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ π φ).mp h1
  have h1_sol_mul := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ π_sol φ_sol).mp hexist.1
  have h2_diff : (spaceTimeEt N Nt)ᵀ *ᵥ (π - π_sol) =
      temporalTraceFinal N Nt *ᵥ (πhat1 - πhat0) := by
    have heq := h2.trans hexist.2.1.symm; rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    ext a; have ha := congrFun heq a; simp only [Pi.sub_apply] at ha ⊢; linarith
  let A : PrimalNodeIdx N Nt → ℝ := temporalAntideriv (π - π_sol)
  let ψ : PrimalNodeIdx N Nt → ℝ := A - fun (i, j, _) ↦ A (i, j, Fin.last Nt)
  have hEt_ψ : spaceTimeEt N Nt *ᵥ ψ = π - π_sol := by
    rw [Matrix.mulVec_sub, spaceTimeEt_mulVec_spatial fun (i, j) ↦ A (i, j, Fin.last Nt),
      sub_zero, spaceTimeEt_mulVec_temporalAntideriv]
  have hψ_last : (temporalTraceFinal N Nt)ᵀ *ᵥ ψ = 0 := by
    ext ⟨i, j⟩; rw [transpose_temporalTraceFinal_mulVec]; exact sub_self _
  have hπ_eq : π = π_sol := by
    refine sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_)
    calc (π - π_sol) ⬝ᵥ (π - π_sol) = (spaceTimeEt N Nt *ᵥ ψ) ⬝ᵥ (π - π_sol) := by rw [hEt_ψ]
      _ = ψ ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ (π - π_sol)) := by
        rw [dotProduct_comm, dotProduct_mulVec_eq, dotProduct_comm]
      _ = ((temporalTraceFinal N Nt)ᵀ *ᵥ ψ) ⬝ᵥ (πhat1 - πhat0) := by
        rw [h2_diff, dotProduct_mulVec_eq]
      _ = 0 := by rw [hψ_last, zero_dotProduct]
  have hlast_ne_zero : (Fin.last Nt : Fin (Nt + 1)) ≠ 0 := fun h0 ↦ by
    have hval := congrArg Fin.val h0; simp only [Fin.val_last, Fin.val_zero] at hval; omega
  have hπhat1_eq : πhat1 = πhat0 := by
    ext ⟨i, j⟩
    have hrow := congrFun h2 (i, j, Fin.last Nt)
    rw [hπ_eq, transpose_spaceTimeEt_mulVec_const_time πhat0] at hrow
    have hfinal : ∀ p : SpatialNodeIdx N → ℝ,
        (temporalTraceFinal N Nt *ᵥ p) (i, j, Fin.last Nt) = p (i, j) := fun p ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [temporalTraceFinal_apply, ite_mul, one_mul, zero_mul, and_true]
      simpa [eq_comm] using sum2_ite_eq i j fun i' j' ↦ p (i', j')
    have hinit : (temporalTraceInit N Nt *ᵥ πhat0) (i, j, Fin.last Nt) = 0 := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp [temporalTraceInit_apply, hlast_ne_zero]
    simp only [Pi.sub_apply, Pi.neg_apply, hfinal, hinit] at hrow; linarith
  have hEt_diff : spaceTimeEt N Nt *ᵥ (φ - φ_sol) = 0 := by
    have hdet := (velocityMassMatrix ξ η τ ρ₀).isUnit_iff_isUnit_det.mp
      (isUnit_velocityMassMatrix hρ hξ hη hτ)
    have hmul_eq : velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ (φ - φ_sol)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← h1_mul, ← h1_sol_mul, hπ_eq, sub_self]
    calc spaceTimeEt N Nt *ᵥ (φ - φ_sol)
        = ((velocityMassMatrix ξ η τ ρ₀)⁻¹ * velocityMassMatrix ξ η τ ρ₀) *ᵥ
            (spaceTimeEt N Nt *ᵥ (φ - φ_sol)) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hmul_eq, Matrix.mulVec_zero]
  have hφ_eq : φ = φ_sol := by
    ext ⟨i, j, k⟩
    exact Fin.induction
      (by simpa [transpose_temporalTraceInit_mulVec] using
        congrFun (h3.trans hexist.2.2.symm) (i, j))
      (fun m ih ↦ by
        have hstep := congrFun hEt_diff (i, j, m)
        rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply] at hstep
        simp only [Pi.sub_apply, Pi.zero_apply] at hstep; linarith) k
  exact Prod.ext hπ_eq (Prod.ext hφ_eq hπhat1_eq)

/-- Unique solvability of the `6 × 6` discrete space-time algebraic system when `Pw = 0` for
`1 ≤ Nt`, `0 < ρ₀`, injective `ξ, η, τ`, and arbitrary initial flow-map and momentum data. -/
theorem existsUnique_isDiscreteSpaceTimeSolution_zero_pressure {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀) (hξ : Function.Injective ξ)
    (hη : Function.Injective η) (hτ : Function.Injective τ)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) :
    ∃! sol : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
        (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
        (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ),
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (fun _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1 sol.2.2.2.2.1 sol.2.2.2.2.2 := by
  obtain ⟨⟨πx₀, φx₀, πhat1_x₀⟩, hx_spec, hx_uniq⟩ :=
    zero_pressure_single_component_existsUnique hNt hρ hξ hη hτ φ0_x πhat0_x
  obtain ⟨⟨πy₀, φy₀, πhat1_y₀⟩, hy_spec, hy_uniq⟩ :=
    zero_pressure_single_component_existsUnique hNt hρ hξ hη hτ φ0_y πhat0_y
  dsimp only at hx_spec hy_spec
  refine ⟨(πx₀, πy₀, φx₀, φy₀, πhat1_x₀, πhat1_y₀), ?_, ?_⟩
  · dsimp only
    rw [isDiscreteSpaceTimeSolution_iff, discretePKMatrix_zero, Matrix.zero_mulVec,
      Matrix.zero_mulVec, add_zero, sub_zero]
    exact ⟨hx_spec.1, hy_spec.1, hx_spec.2.1, hy_spec.2.1, hx_spec.2.2, hy_spec.2.2⟩
  · rintro ⟨πx, πy, φx, φy, πhat1_x, πhat1_y⟩ hsol
    dsimp only at hsol
    rw [isDiscreteSpaceTimeSolution_iff, discretePKMatrix_zero, Matrix.zero_mulVec,
      Matrix.zero_mulVec, add_zero, sub_zero] at hsol
    have hx_eq := hx_uniq (πx, φx, πhat1_x) ⟨hsol.1, hsol.2.2.1, hsol.2.2.2.2.1⟩
    have hy_eq := hy_uniq (πy, φy, πhat1_y) ⟨hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2.2⟩
    rcases Prod.mk.inj hx_eq with ⟨rfl, hx_rest⟩; rcases Prod.mk.inj hx_rest with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hy_eq with ⟨rfl, hy_rest⟩; rcases Prod.mk.inj hy_rest with ⟨rfl, rfl⟩
    rfl

/-- Concrete Gauss–Lobatto–Legendre specialization confirming joint satisfiability of all
standing hypotheses (including endpoint pinning at `-1` and `1`) and unique zero-pressure
solvability on `FiniteElement.symmGLLNodes N` and `FiniteElement.symmGLLNodes Nt` for `1 ≤ Nt`. -/
theorem symmGLLNodes_existsUnique_isDiscreteSpaceTimeSolution_zero_pressure (N : ℕ) {Nt : ℕ}
    (hNt : 1 ≤ Nt) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    τ 0 = -1 ∧ τ (Fin.last Nt) = 1 ∧
    ∃! sol : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
        (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
        (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ),
      IsDiscreteSpaceTimeSolution ξ ξ τ ρ₀ (fun _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1 sol.2.2.2.2.1 sol.2.2.2.2.2 :=
  ⟨FiniteElement.symmGLLNodes_zero Nt, FiniteElement.symmGLLNodes_last hNt,
    existsUnique_isDiscreteSpaceTimeSolution_zero_pressure hNt hρ
      (FiniteElement.injective_symmGLLNodes N) (FiniteElement.injective_symmGLLNodes N)
      (FiniteElement.injective_symmGLLNodes Nt) φ0_x φ0_y πhat0_x πhat0_y⟩

end

end Papers.arxiv_2512_08841
