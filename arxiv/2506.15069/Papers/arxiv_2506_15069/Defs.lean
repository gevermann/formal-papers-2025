module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "On the solvability of
   some systems of quadratic integral equations in dimensions two and three", arXiv:2506.15069
   (v1), https://arxiv.org/abs/2506.15069v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2506_15069/README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.LaplacianGraph
public import PaperLib.Analysis.FractionalSobolev.SupercriticalAlgebra

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quadratic Integral Systems in Dimensions Two and Three: Carriers, Kernels, and Sobolev Algebra

Formalizes the scalar and vector order-two Sobolev spaces, exact weak-Laplacian graph norms,
integrable-Laplacian kernel-operator quantity `Q` and admissibility predicate (Assumption 1.1),
unit shifted Laplacian resolvent `(-Δ + 1)⁻¹`, supercritical `C₀` and `L^∞` Sobolev embeddings,
Banach algebra multiplication, and `L¹ * L² → H²` kernel-convolution bounds for Vitali Vougalter,
*On the solvability of some systems of quadratic integral equations in dimensions two and three*
(`arXiv:2506.15069v1`, `int23sf.tex`).

## Main declarations

* Scalar and vector order-two Sobolev spaces and graph norms:
  `SobolevH2`, `SobolevH2Vec`, `norm_sobolevH2_sq`, `norm_toLp_le_sobolevH2`,
  `norm_laplacianCLM_le_sobolevH2`, `mem_realSobolevSubmodule_sobolevH2_iff`, `sobolevVecL2Norm`,
  `sobolevVecL2Norm_sq`, `sobolevVecL2Norm_le_norm`, `norm_sobolevH2Vec_sq_eq_sum`,
  `norm_apply_le_sobolevH2Vec`, `norm_sobolevH2Vec_sq`.
* Kernel-operator constant, admissibility, and unit shifted Laplacian resolvent:
  `kernelOperatorConstQ`, `kernelOperatorConstQ_sq`,
  `norm_sobolevH2Vec_le_mul_kernelOperatorConstQ`, `IsAdmissibleKernelOperator`,
  `IsAdmissibleKernelOperator.u0_ne_zero`,
  `IsAdmissibleKernelOperator.norm_u0_pos`, `IsAdmissibleKernelOperator.one_lt_norm_u0_add_one`,
  `IsAdmissibleKernelOperator.kernelOperatorConstQ_pos`, `unitLaplacianResolvent`,
  `norm_unitLaplacianResolvent_pos`, `norm_unitLaplacianResolvent_le_one`,
  `unitLaplacianResolvent_injective`, `neg_laplacianCLM_unitLaplacianResolvent_add`,
  `isAdmissibleKernelOperator_unitLaplacianResolvent`.
* Supercritical `H²(ℝᵈ)` (`d = 2, 3`) evaluation, algebra multiplication, and convolution bounds:
  `sobolevH2Eval`, `sobolevH2ToLpTop`, `sobolevVecEval`, `continuous_sobolevVecEval`,
  `tendsto_sobolevVecEval_cocompact`, `sobolevH2Eval_injective`, `sobolevVecEval_injective`,
  `sobolevH2_ne_zero_iff_exists_sobolevH2Eval_ne_zero`,
  `sobolevVec_ne_zero_iff_exists_sobolevVecEval_ne_zero`, `sobolevConstCe`, `sobolevConstCe_pos`,
  `norm_toLpTopCLM_le_sobolevConstCe`, `abs_sobolevH2Eval_le`, `norm_sobolevVecEval_le`,
  `integrable_norm_sobolevVecEval_sq`, `sobolevVecL2Norm_sq_eq_integral_norm_sq`,
  `sobolevVecL2Norm_eq_sqrt_integral_norm_sq`, `sobolevH2Mul`, `sobolevConstCa`,
  `sobolevConstCa_pos`, `norm_sobolevH2Mul_le`, `sobolevH2Eval_sobolevH2Mul`,
  `toLp_sobolevH2Mul_ae`, `sobolevH2Eval_kernelConvCLM_apply`, `norm_convolutionLp_two_le`,
  `norm_laplacianCLM_kernelConvH2_le`, `norm_kernelConvH2_le`.

## Source correspondence

* `int23sf.tex` (Section 1, Section 2):
  * `\label{vf}`, `\label{up}` (Eqs. 1.2, 1.3, 1.16): `SobolevH2Vec`,
    `sobolevVecEval`.
  * Assumption 1.1: `IsAdmissibleKernelOperator`.
  * `\label{H1}`, `\label{n}` (Eqs. 1.4, 1.5): `SobolevH2`,
    `mem_realSobolevSubmodule_sobolevH2_iff`, `norm_sobolevH2_sq`.
  * `\label{nvf}`, `\label{nvf2}` (Eqs. 1.6, 1.7): `sobolevVecL2Norm`, `sobolevVecL2Norm_sq`,
    `norm_sobolevH2Vec_sq`.
  * `\label{11}`, `\label{Q}` (Eqs. 1.8, 1.9): `TauCeti.laplacianL1Norm`, `kernelOperatorConstQ`,
    `IsAdmissibleKernelOperator.kernelOperatorConstQ_pos`.
  * `\label{T}` (Eq. 1.10): `unitLaplacianResolvent`,
    `isAdmissibleKernelOperator_unitLaplacianResolvent`.
  * `\label{e}` (Eq. 1.11): `sobolevConstCe`, `sobolevConstCe_pos`,
    `norm_toLpTopCLM_le_sobolevConstCe`, `abs_sobolevH2Eval_le`, `norm_sobolevVecEval_le`.
  * `\label{alg}` (Eq. 1.12): `sobolevH2Mul`, `sobolevConstCa`, `sobolevConstCa_pos`,
    `norm_sobolevH2Mul_le`.
  * `\label{y}`, `\label{kgvl2ubc}` (Eqs. 1.13, 1.14, 2.5):
    `norm_convolutionLp_two_le`, `norm_laplacianCLM_kernelConvH2_le`, `norm_kernelConvH2_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_15069

open Filter MeasureTheory Metric Set TauCeti
open PaperLib (RealFracSobolev)
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology ZeroAtInfty

/-! ### 1. Scalar and Vector `H²(ℝᵈ)` Carriers and Exact Graph Norms -/

section SobolevCarriers

/-- Scalar inhomogeneous order-two real Sobolev space `H²(ℝᵈ)` equipped with the exact Laplacian
graph norm `‖ϕ‖² = ‖ϕ‖_{L²(ℝᵈ)}² + ‖Δ ϕ‖_{L²(ℝᵈ)}²`. -/
abbrev SobolevH2 (d : ℕ) : Type := RealFracSobolev (EuclideanSpace ℝ (Fin d)) 2

/-- Vector-valued order-two real Sobolev space `H²(ℝᵈ, ℝᴺ)` realized as the `ℓ²` Hilbert direct sum
of `N` scalar `SobolevH2 d` components. -/
abbrev SobolevH2Vec (d N : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ SobolevH2 d)

private lemma finrank_div_two_lt_two {d : ℕ} (hd : d = 2 ∨ d = 3) :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * 2 := by
  rcases hd with rfl | rfl <;> simp only [finrank_euclideanSpace, Fintype.card_fin] <;> norm_num

variable {d N : ℕ}

/-- Exact scalar `H²(ℝᵈ)` norm identity `‖ϕ‖² = ‖ϕ.toLp‖_{L²}² + ‖Δ ϕ‖_{L²}²`. -/
theorem norm_sobolevH2_sq (ϕ : SobolevH2 d) :
    ‖ϕ‖ ^ 2 = ‖ϕ.toLp‖ ^ 2 + ‖RealFracSobolev.laplacianCLM ϕ‖ ^ 2 :=
  RealFracSobolev.norm_two_sq_eq_toLp_sq_add_laplacianCLM_sq ϕ

/-- The `L²(ℝᵈ)` norm of `ϕ : SobolevH2 d` is bounded by its `H²(ℝᵈ)` norm. -/
theorem norm_toLp_le_sobolevH2 (ϕ : SobolevH2 d) : ‖ϕ.toLp‖ ≤ ‖ϕ‖ :=
  RealFracSobolev.norm_toLp_le ϕ

/-- The `L²(ℝᵈ)` norm of the weak Laplacian `Δ ϕ` is bounded by `‖ϕ‖_{H²(ℝᵈ)}`. -/
theorem norm_laplacianCLM_le_sobolevH2 (ϕ : SobolevH2 d) :
    ‖RealFracSobolev.laplacianCLM ϕ‖ ≤ ‖ϕ‖ := by
  have hsq : ‖RealFracSobolev.laplacianCLM ϕ‖ ^ 2 ≤ ‖ϕ‖ ^ 2 := by
    rw [norm_sobolevH2_sq ϕ]; linarith [sq_nonneg ‖ϕ.toLp‖]
  exact le_of_sq_le_sq hsq (norm_nonneg ϕ)

/-- Exact weak-Laplacian characterization of `H²(ℝᵈ)` inside `L²(ℝᵈ)`: an `L²(ℝᵈ)` function belongs
to `realSobolevSubmodule (ℝᵈ) 2 2` if and only if its distributional Laplacian on `ℝᵈ` belongs to
`L²(ℝᵈ)`. -/
theorem mem_realSobolevSubmodule_sobolevH2_iff
    (ϕ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ϕ ∈ TemperedDistribution.realSobolevSubmodule (EuclideanSpace ℝ (Fin d)) 2 2 ↔
      ∃ ψ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasWeakLaplacianWhole ϕ ψ :=
  RealFracSobolev.mem_realSobolevSubmodule_two_iff_exists_hasWeakLaplacianWhole ϕ

/-- Vector `L²(ℝᵈ, ℝᴺ)` norm `√(∑ m, ‖u_m‖_{L²(ℝᵈ)}²)` of `u : SobolevH2Vec d N`. -/
def sobolevVecL2Norm (u : SobolevH2Vec d N) : ℝ := Real.sqrt (∑ m : Fin N, ‖(u m).toLp‖ ^ 2)

/-- Definitional formula for `sobolevVecL2Norm`. -/
theorem sobolevVecL2Norm_def (u : SobolevH2Vec d N) :
    sobolevVecL2Norm u = Real.sqrt (∑ m : Fin N, ‖(u m).toLp‖ ^ 2) := by rfl

/-- Nonnegativity `0 ≤ sobolevVecL2Norm u` of the vector `L²(ℝᵈ, ℝᴺ)` norm. -/
theorem sobolevVecL2Norm_nonneg (u : SobolevH2Vec d N) : 0 ≤ sobolevVecL2Norm u :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem sobolevVecL2Norm_zero (d N : ℕ) :
    sobolevVecL2Norm (0 : SobolevH2Vec d N) = 0 := by simp [sobolevVecL2Norm_def]

/-- Exact squared vector `L²(ℝᵈ, ℝᴺ)` norm identity
`sobolevVecL2Norm u ^ 2 = ∑ m, ‖(u m).toLp‖²`. -/
theorem sobolevVecL2Norm_sq (u : SobolevH2Vec d N) :
    sobolevVecL2Norm u ^ 2 = ∑ m : Fin N, ‖(u m).toLp‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun m _ ↦ sq_nonneg ‖(u m).toLp‖)

/-- Squared `H²(ℝᵈ, ℝᴺ)` norm as the sum of squared scalar component `H²(ℝᵈ)` norms. -/
theorem norm_sobolevH2Vec_sq_eq_sum (u : SobolevH2Vec d N) : ‖u‖ ^ 2 = ∑ m : Fin N, ‖u m‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ SobolevH2 d) u

/-- Each component `u m` of `u : SobolevH2Vec d N` has `H²(ℝᵈ)` norm at most `‖u‖`. -/
theorem norm_apply_le_sobolevH2Vec (u : SobolevH2Vec d N) (m : Fin N) : ‖u m‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u m

/-- Exact vector `H²(ℝᵈ, ℝᴺ)` norm identity splitting into the vector `L²(ℝᵈ, ℝᴺ)` norm squared
plus the sum of squared `L²(ℝᵈ)` weak-Laplacian norms. -/
theorem norm_sobolevH2Vec_sq (u : SobolevH2Vec d N) :
    ‖u‖ ^ 2 = sobolevVecL2Norm u ^ 2 +
      ∑ m : Fin N, ‖RealFracSobolev.laplacianCLM (u m)‖ ^ 2 := by
  rw [norm_sobolevH2Vec_sq_eq_sum, sobolevVecL2Norm_sq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ norm_sobolevH2_sq (u m)

/-- The vector `L²(ℝᵈ, ℝᴺ)` norm `sobolevVecL2Norm u` is bounded above by `‖u‖_{H²(ℝᵈ, ℝᴺ)}`. -/
theorem sobolevVecL2Norm_le_norm (u : SobolevH2Vec d N) : sobolevVecL2Norm u ≤ ‖u‖ := by
  have hsq : sobolevVecL2Norm u ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sobolevH2Vec_sq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg u)

end SobolevCarriers

/-! ### 2. Kernel-Operator Constant `Q`, Admissibility, and Unit Shifted Resolvent -/

section KernelOperatorData

variable {d N : ℕ}

/-- Combined kernel-operator quantity `Q = √(∑ m, ‖T_m‖² ‖K_m‖_{W̃^{2,1}(ℝᵈ)}²)`. -/
def kernelOperatorConstQ (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∑ m : Fin N, ‖T m‖ ^ 2 * laplacianL1Norm (K m) ^ 2)

/-- Definitional formula for `kernelOperatorConstQ`. -/
theorem kernelOperatorConstQ_def (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelOperatorConstQ T K =
      Real.sqrt (∑ m : Fin N, ‖T m‖ ^ 2 * laplacianL1Norm (K m) ^ 2) := by rfl

/-- Nonnegativity `0 ≤ kernelOperatorConstQ T K`. -/
theorem kernelOperatorConstQ_nonneg (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ kernelOperatorConstQ T K :=
  Real.sqrt_nonneg _

/-- Exact squared identity for `kernelOperatorConstQ T K`. -/
theorem kernelOperatorConstQ_sq (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelOperatorConstQ T K ^ 2 = ∑ m : Fin N, ‖T m‖ ^ 2 * laplacianL1Norm (K m) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Componentwise-to-vector `H²(ℝᵈ, ℝᴺ)` bound in terms of `kernelOperatorConstQ T K`. -/
theorem norm_sobolevH2Vec_le_mul_kernelOperatorConstQ
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {w : SobolevH2Vec d N} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ m : Fin N, ‖w m‖ ≤ C * ‖T m‖ * laplacianL1Norm (K m)) :
    ‖w‖ ≤ C * kernelOperatorConstQ T K := by
  have hsq : ‖w‖ ^ 2 ≤ (C * kernelOperatorConstQ T K) ^ 2 := by
    rw [norm_sobolevH2Vec_sq_eq_sum, mul_pow, kernelOperatorConstQ_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hnn : 0 ≤ C * ‖T m‖ * laplacianL1Norm (K m) :=
      mul_nonneg (mul_nonneg hC (norm_nonneg (T m))) (laplacianL1Norm_nonneg (K m))
    calc ‖w m‖ ^ 2 ≤ (C * ‖T m‖ * laplacianL1Norm (K m)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (w m), hnn]) (hw m)
      _ = C ^ 2 * (‖T m‖ ^ 2 * laplacianL1Norm (K m) ^ 2) := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hC (kernelOperatorConstQ_nonneg T K))

/-- Admissibility condition on the convolution kernels `K_m`, base vector function `u₀`, and
bounded linear operators `T_m : H²(ℝᵈ) →L[ℝ] H²(ℝᵈ)`: each `K_m` lies in `W̃^{2,1}(ℝᵈ)` and is not
almost-everywhere zero, `u₀` has at least one nonzero component in `H²(ℝᵈ)`, and each `T_m` has
strictly positive operator norm. -/
def IsAdmissibleKernelOperator (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : SobolevH2Vec d N) (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)) : Prop :=
  (∀ m : Fin N, MemLaplacianL1 (K m) ∧ ¬ (K m =ᵐ[volume] 0)) ∧
    (∃ m : Fin N, u₀ m ≠ 0) ∧ (∀ m : Fin N, 0 < ‖T m‖)

/-- Definitional formula for `IsAdmissibleKernelOperator`. -/
theorem isAdmissibleKernelOperator_def (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : SobolevH2Vec d N) (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)) :
    IsAdmissibleKernelOperator K u₀ T =
      ((∀ m : Fin N, MemLaplacianL1 (K m) ∧ ¬ (K m =ᵐ[volume] 0)) ∧
        (∃ m : Fin N, u₀ m ≠ 0) ∧ (∀ m : Fin N, 0 < ‖T m‖)) := by rfl

@[simp, grind =] theorem isAdmissibleKernelOperator_iff
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : SobolevH2Vec d N}
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)} :
    IsAdmissibleKernelOperator K u₀ T ↔
      (∀ m : Fin N, MemLaplacianL1 (K m) ∧ ¬ (K m =ᵐ[volume] 0)) ∧
        (∃ m : Fin N, u₀ m ≠ 0) ∧ (∀ m : Fin N, 0 < ‖T m‖) := by rfl

section AdmissibleProjections

variable {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : SobolevH2Vec d N}
  {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}

/-- Under `IsAdmissibleKernelOperator`, every kernel `K m` belongs to `W̃^{2,1}(ℝᵈ)`. -/
theorem IsAdmissibleKernelOperator.memLaplacianL1
    (h : IsAdmissibleKernelOperator K u₀ T) (m : Fin N) : MemLaplacianL1 (K m) := (h.1 m).1

/-- Under `IsAdmissibleKernelOperator`, no kernel `K m` vanishes Lebesgue-almost everywhere. -/
theorem IsAdmissibleKernelOperator.not_ae_eq_zero
    (h : IsAdmissibleKernelOperator K u₀ T) (m : Fin N) : ¬ (K m =ᵐ[volume] 0) := (h.1 m).2

/-- Under `IsAdmissibleKernelOperator`, some component `u₀ m` is nonzero in `SobolevH2 d`. -/
theorem IsAdmissibleKernelOperator.exists_u0_ne_zero
    (h : IsAdmissibleKernelOperator K u₀ T) : ∃ m : Fin N, u₀ m ≠ 0 := h.2.1

/-- Under `IsAdmissibleKernelOperator`, every operator `T m` has strictly positive operator norm. -/
theorem IsAdmissibleKernelOperator.norm_op_pos
    (h : IsAdmissibleKernelOperator K u₀ T) (m : Fin N) : 0 < ‖T m‖ := h.2.2 m

/-- Under `IsAdmissibleKernelOperator`, every kernel `K m` has strictly positive `W̃^{2,1}(ℝᵈ)`
norm `0 < laplacianL1Norm (K m)`. -/
theorem IsAdmissibleKernelOperator.laplacianL1Norm_pos
    (h : IsAdmissibleKernelOperator K u₀ T) (m : Fin N) : 0 < laplacianL1Norm (K m) :=
  laplacianL1Norm_pos_of_not_ae_eq_zero (h.memLaplacianL1 m).integrable (h.not_ae_eq_zero m)

/-- The base vector function `u₀` is nonzero in `SobolevH2Vec d N` under
`IsAdmissibleKernelOperator`. -/
theorem IsAdmissibleKernelOperator.u0_ne_zero (h : IsAdmissibleKernelOperator K u₀ T) :
    u₀ ≠ 0 := by
  obtain ⟨m, hm⟩ := h.exists_u0_ne_zero; exact fun hu0 ↦ hm (by simp [hu0])

/-- Strict positivity `0 < ‖u₀‖` under `IsAdmissibleKernelOperator`. -/
theorem IsAdmissibleKernelOperator.norm_u0_pos (h : IsAdmissibleKernelOperator K u₀ T) :
    0 < ‖u₀‖ := norm_pos_iff.mpr h.u0_ne_zero

/-- Strict lower bound `1 < ‖u₀‖ + 1` under `IsAdmissibleKernelOperator`. -/
theorem IsAdmissibleKernelOperator.one_lt_norm_u0_add_one
    (h : IsAdmissibleKernelOperator K u₀ T) : 1 < ‖u₀‖ + 1 := by linarith [h.norm_u0_pos]

/-- Strict positivity `0 < kernelOperatorConstQ T K` under `IsAdmissibleKernelOperator`. -/
theorem IsAdmissibleKernelOperator.kernelOperatorConstQ_pos
    (h : IsAdmissibleKernelOperator K u₀ T) : 0 < kernelOperatorConstQ T K := by
  obtain ⟨m₀, _⟩ := h.exists_u0_ne_zero
  rw [kernelOperatorConstQ_def]
  refine Real.sqrt_pos.mpr (lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_univ m₀)))
  exact mul_pos (sq_pos_of_pos (h.norm_op_pos m₀)) (sq_pos_of_pos (h.laplacianL1Norm_pos m₀))

end AdmissibleProjections

/-- Concrete model operator `(-Δ + 1)⁻¹ : SobolevH2 d →L[ℝ] SobolevH2 d`. -/
def unitLaplacianResolvent (d : ℕ) : SobolevH2 d →L[ℝ] SobolevH2 d :=
  RealFracSobolev.shiftedLaplacianResolventCLM zero_lt_one

/-- Definitional formula for `unitLaplacianResolvent`. -/
theorem unitLaplacianResolvent_def (d : ℕ) :
    unitLaplacianResolvent d = RealFracSobolev.shiftedLaplacianResolventCLM zero_lt_one := by rfl

/-- Strict positivity `0 < ‖unitLaplacianResolvent d‖` of the operator norm of `(-Δ + 1)⁻¹`. -/
theorem norm_unitLaplacianResolvent_pos (d : ℕ) : 0 < ‖unitLaplacianResolvent d‖ :=
  RealFracSobolev.norm_shiftedLaplacianResolventCLM_pos zero_lt_one

/-- Operator norm bound `‖unitLaplacianResolvent d‖ ≤ 1` for `(-Δ + 1)⁻¹` on `SobolevH2 d`. -/
theorem norm_unitLaplacianResolvent_le_one (d : ℕ) : ‖unitLaplacianResolvent d‖ ≤ 1 := by
  simpa only [unitLaplacianResolvent_def, inv_one] using
    RealFracSobolev.norm_shiftedLaplacianResolventCLM_le
      (E := EuclideanSpace ℝ (Fin d)) zero_lt_one

/-- Injectivity of `unitLaplacianResolvent d` on `SobolevH2 d`. -/
theorem unitLaplacianResolvent_injective (d : ℕ) :
    Function.Injective (unitLaplacianResolvent d) :=
  RealFracSobolev.shiftedLaplacianResolventCLM_injective zero_lt_one

/-- Right-inverse Helmholtz identity
`-Δ ((unitLaplacianResolvent d) ϕ) + (unitLaplacianResolvent d) ϕ = ϕ` in `L²(ℝᵈ)`. -/
@[simp, grind =] theorem neg_laplacianCLM_unitLaplacianResolvent_add (ϕ : SobolevH2 d) :
    -RealFracSobolev.laplacianCLM (unitLaplacianResolvent d ϕ) +
      (unitLaplacianResolvent d ϕ).toLp = ϕ.toLp := by
  simpa only [unitLaplacianResolvent_def, one_smul] using
    RealFracSobolev.neg_laplacianCLM_shiftedLaplacianResolventCLM_add_smul zero_lt_one ϕ

/-- The constant operator family `m ↦ (-Δ + 1)⁻¹` satisfies `IsAdmissibleKernelOperator` whenever
the kernels `K_m` lie in `W̃^{2,1}(ℝᵈ)` without vanishing almost everywhere and `u₀` has a nonzero
component. -/
theorem isAdmissibleKernelOperator_unitLaplacianResolvent
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : SobolevH2Vec d N}
    (hK : ∀ m : Fin N, MemLaplacianL1 (K m) ∧ ¬ (K m =ᵐ[volume] 0))
    (hu₀ : ∃ m : Fin N, u₀ m ≠ 0) :
    IsAdmissibleKernelOperator K u₀ (fun _ ↦ unitLaplacianResolvent d) :=
  ⟨hK, hu₀, fun _ ↦ norm_unitLaplacianResolvent_pos d⟩

end KernelOperatorData

/-! ### 3. Supercritical Sobolev Embedding, Banach Algebra Product, and Convolution Bounds -/

section EmbeddingAlgebraConvolution

variable {d N : ℕ}

private lemma finrank_div_two_lt_two' (hd : d = 2 ∨ d = 3) :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * 2 := finrank_div_two_lt_two hd

/-- Continuous representative `ϕ ↦ sobolevH2Eval hd ϕ ∈ C₀(ℝᵈ, ℝ)` for `ϕ : SobolevH2 d` in
dimensions `d = 2` and `d = 3`. -/
def sobolevH2Eval (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  RealFracSobolev.toZeroAtInftyCLM (finrank_div_two_lt_two' hd) ϕ

@[simp, grind =] theorem sobolevH2Eval_zero (hd : d = 2 ∨ d = 3) :
    sobolevH2Eval hd (0 : SobolevH2 d) = 0 := map_zero _

@[simp, grind =] theorem sobolevH2Eval_add (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ : SobolevH2 d) :
    sobolevH2Eval hd (ϕ₁ + ϕ₂) = sobolevH2Eval hd ϕ₁ + sobolevH2Eval hd ϕ₂ := map_add _ ϕ₁ ϕ₂

@[simp, grind =] theorem sobolevH2Eval_sub (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ : SobolevH2 d) :
    sobolevH2Eval hd (ϕ₁ - ϕ₂) = sobolevH2Eval hd ϕ₁ - sobolevH2Eval hd ϕ₂ := map_sub _ ϕ₁ ϕ₂

@[simp, grind =] theorem sobolevH2Eval_neg (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    sobolevH2Eval hd (-ϕ) = -sobolevH2Eval hd ϕ := map_neg _ ϕ

@[simp, grind =] theorem sobolevH2Eval_smul (hd : d = 2 ∨ d = 3) (c : ℝ) (ϕ : SobolevH2 d) :
    sobolevH2Eval hd (c • ϕ) = c • sobolevH2Eval hd ϕ := map_smul _ c ϕ

/-- Almost-everywhere agreement of `ϕ.toLp` with its continuous representative
`sobolevH2Eval hd ϕ` (`d = 2, 3`). -/
theorem toLp_ae_eq_sobolevH2Eval (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    ϕ.toLp =ᵐ[volume] sobolevH2Eval hd ϕ :=
  (RealFracSobolev.toZeroAtInftyCLM_ae_eq (finrank_div_two_lt_two' hd) ϕ).symm

/-- Injectivity of `sobolevH2Eval hd` on `SobolevH2 d`. -/
theorem sobolevH2Eval_injective (hd : d = 2 ∨ d = 3) : Function.Injective (sobolevH2Eval hd) :=
  RealFracSobolev.toZeroAtInftyCLM_injective (finrank_div_two_lt_two' hd)

/-- In dimensions `d = 2, 3`, `ϕ : SobolevH2 d` is nonzero if and only if its continuous
representative `sobolevH2Eval hd ϕ` is nonzero at some point `x ∈ ℝᵈ`. -/
theorem sobolevH2_ne_zero_iff_exists_sobolevH2Eval_ne_zero (hd : d = 2 ∨ d = 3)
    (ϕ : SobolevH2 d) :
    ϕ ≠ 0 ↔ ∃ x : EuclideanSpace ℝ (Fin d), sobolevH2Eval hd ϕ x ≠ 0 := by
  constructor
  · intro hne; by_contra! hall
    exact hne (sobolevH2Eval_injective hd (by ext x; simpa using hall x))
  · rintro ⟨x, hx⟩ rfl; simp at hx

/-- Continuous linear `L^∞(ℝᵈ)` Sobolev embedding `SobolevH2 d →L[ℝ] Lp ℝ ∞ volume` for
`d = 2, 3`. -/
def sobolevH2ToLpTop (hd : d = 2 ∨ d = 3) :
    SobolevH2 d →L[ℝ] Lp ℝ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  RealFracSobolev.toLpTopCLM (finrank_div_two_lt_two' hd)

/-- Almost-everywhere agreement of `ϕ.toLp` with `sobolevH2ToLpTop hd ϕ` (`d = 2, 3`). -/
theorem toLp_ae_eq_sobolevH2ToLpTop (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    ϕ.toLp =ᵐ[volume] sobolevH2ToLpTop hd ϕ :=
  RealFracSobolev.toLp_ae_eq_toLpTopCLM (finrank_div_two_lt_two' hd) ϕ

@[simp, grind =] theorem norm_sobolevH2ToLpTop_eq (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    ‖sobolevH2ToLpTop hd ϕ‖ = ‖sobolevH2Eval hd ϕ‖ :=
  RealFracSobolev.norm_toLpTopCLM_apply_eq (finrank_div_two_lt_two' hd) ϕ

/-- Pointwise continuous evaluation `x ↦ u(x) ∈ ℝᴺ` of a vector Sobolev function
`u : SobolevH2Vec d N` in dimensions `d = 2, 3`. -/
def sobolevVecEval (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun m ↦ sobolevH2Eval hd (u m) x)

/-- Definitional formula for `sobolevVecEval`. -/
theorem sobolevVecEval_def (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd u x = WithLp.toLp 2 (fun m ↦ sobolevH2Eval hd (u m) x) := by rfl

@[simp, grind =] theorem sobolevVecEval_apply (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N)
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin N) :
    sobolevVecEval hd u x m = sobolevH2Eval hd (u m) x := by rfl

@[simp, grind =] theorem sobolevVecEval_zero (hd : d = 2 ∨ d = 3)
    (x : EuclideanSpace ℝ (Fin d)) : sobolevVecEval hd (0 : SobolevH2Vec d N) x = 0 := by
  ext m; simp

@[simp, grind =] theorem sobolevVecEval_add (hd : d = 2 ∨ d = 3) (u v : SobolevH2Vec d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd (u + v) x = sobolevVecEval hd u x + sobolevVecEval hd v x := by ext m; simp

@[simp, grind =] theorem sobolevVecEval_sub (hd : d = 2 ∨ d = 3) (u v : SobolevH2Vec d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd (u - v) x = sobolevVecEval hd u x - sobolevVecEval hd v x := by ext m; simp

@[simp, grind =] theorem sobolevVecEval_neg (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd (-u) x = -sobolevVecEval hd u x := by ext m; simp

@[simp, grind =] theorem sobolevVecEval_smul (hd : d = 2 ∨ d = 3) (c : ℝ)
    (u : SobolevH2Vec d N) (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd (c • u) x = c • sobolevVecEval hd u x := by ext m; simp

/-- Continuity of the vector representative `sobolevVecEval hd u : ℝᵈ → ℝᴺ`. -/
theorem continuous_sobolevVecEval (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N) :
    Continuous (sobolevVecEval hd u) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp
    (continuous_pi fun m ↦ (sobolevH2Eval hd (u m)).continuous)

/-- Each vector Sobolev representative `sobolevVecEval hd u` vanishes at infinity on `ℝᵈ`. -/
theorem tendsto_sobolevVecEval_cocompact (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N) :
    Tendsto (sobolevVecEval hd u) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hpi : Tendsto (fun x (m : Fin N) ↦ sobolevH2Eval hd (u m) x)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun m ↦ zero_at_infty (sobolevH2Eval hd (u m))
  have hcomp :=
    ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.tendsto (0 : Fin N → ℝ)).comp hpi
  rwa [map_zero] at hcomp

/-- Injectivity of `sobolevVecEval hd` on `SobolevH2Vec d N`. -/
theorem sobolevVecEval_injective (hd : d = 2 ∨ d = 3) :
    Function.Injective (sobolevVecEval hd (N := N)) := by
  intro u v huv
  refine PiLp.ext fun m ↦ sobolevH2Eval_injective hd ?_
  ext x; exact congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z m) (congrFun huv x)

/-- Pointwise non-vanishing characterization of `u ≠ 0` in `SobolevH2Vec d N` (`d = 2, 3`). -/
theorem sobolevVec_ne_zero_iff_exists_sobolevVecEval_ne_zero (hd : d = 2 ∨ d = 3)
    (u : SobolevH2Vec d N) :
    u ≠ 0 ↔ ∃ x : EuclideanSpace ℝ (Fin d), sobolevVecEval hd u x ≠ 0 := by
  constructor
  · intro hu; by_contra! hall
    exact hu (sobolevVecEval_injective hd (by
      ext x m; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z m) (hall x)))
  · rintro ⟨x, hx⟩ rfl; simp at hx

/-- Canonical `H²(ℝᵈ) ↪ L^∞(ℝᵈ)` Sobolev embedding constant `c_e > 0` for `d = 2, 3`. -/
def sobolevConstCe (hd : d = 2 ∨ d = 3) : ℝ :=
  ‖RealFracSobolev.toZeroAtInftyCLM
    (E := EuclideanSpace ℝ (Fin d)) (finrank_div_two_lt_two' hd)‖

/-- Strict positivity `0 < sobolevConstCe hd` of the Sobolev embedding constant `c_e`. -/
theorem sobolevConstCe_pos (hd : d = 2 ∨ d = 3) : 0 < sobolevConstCe hd :=
  RealFracSobolev.norm_toZeroAtInftyCLM_pos (finrank_div_two_lt_two' hd)

/-- Nonnegativity `0 ≤ sobolevConstCe hd` of the Sobolev embedding constant `c_e`. -/
theorem sobolevConstCe_nonneg (hd : d = 2 ∨ d = 3) : 0 ≤ sobolevConstCe hd :=
  (sobolevConstCe_pos hd).le

/-- Scalar `L^∞(ℝᵈ)` Sobolev embedding bound
`‖sobolevH2ToLpTop hd ϕ‖ ≤ sobolevConstCe hd * ‖ϕ‖`. -/
theorem norm_toLpTopCLM_le_sobolevConstCe (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    ‖sobolevH2ToLpTop hd ϕ‖ ≤ sobolevConstCe hd * ‖ϕ‖ :=
  RealFracSobolev.norm_toLpTopCLM_apply_le (finrank_div_two_lt_two' hd) ϕ

/-- Pointwise scalar Sobolev bound `|sobolevH2Eval hd ϕ x| ≤ sobolevConstCe hd * ‖ϕ‖` on `ℝᵈ`. -/
theorem abs_sobolevH2Eval_le (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d)
    (x : EuclideanSpace ℝ (Fin d)) : |sobolevH2Eval hd ϕ x| ≤ sobolevConstCe hd * ‖ϕ‖ :=
  RealFracSobolev.abs_toZeroAtInftyCLM_le_opNorm_mul (finrank_div_two_lt_two' hd) ϕ x

/-- Pointwise Euclidean norm bound `‖sobolevVecEval hd u x‖ ≤ sobolevConstCe hd * ‖u‖` for vector
Sobolev functions `u : SobolevH2Vec d N` (`d = 2, 3`). -/
theorem norm_sobolevVecEval_le (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N)
    (x : EuclideanSpace ℝ (Fin d)) : ‖sobolevVecEval hd u x‖ ≤ sobolevConstCe hd * ‖u‖ := by
  have hsq : ‖sobolevVecEval hd u x‖ ^ 2 ≤ (sobolevConstCe hd * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, norm_sobolevH2Vec_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm := abs_sobolevH2Eval_le hd (u m) x
    calc ‖sobolevVecEval hd u x m‖ ^ 2
        = |sobolevH2Eval hd (u m) x| ^ 2 := by rw [sobolevVecEval_apply, Real.norm_eq_abs]
      _ ≤ (sobolevConstCe hd * ‖u m‖) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (sobolevH2Eval hd (u m) x)]) hm
      _ = sobolevConstCe hd ^ 2 * ‖u m‖ ^ 2 := mul_pow _ _ 2
  exact le_of_sq_le_sq hsq (mul_nonneg (sobolevConstCe_nonneg hd) (norm_nonneg u))

private lemma integrable_sobolevH2Eval_sq (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (sobolevH2Eval hd ϕ x) ^ 2) volume := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ϕ.toLp x‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp ϕ.toLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine hint.congr ?_
  filter_upwards [toLp_ae_eq_sobolevH2Eval hd ϕ] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_sq_eq_integral_sobolevH2Eval_sq (hd : d = 2 ∨ d = 3)
    (ϕ : SobolevH2 d) :
    ‖ϕ.toLp‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), (sobolevH2Eval hd ϕ x) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [toLp_ae_eq_sobolevH2Eval hd ϕ] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]

/-- Integrability of `x ↦ ‖sobolevVecEval hd u x‖²` on `ℝᵈ` (`d = 2, 3`). -/
theorem integrable_norm_sobolevVecEval_sq (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖sobolevVecEval hd u x‖ ^ 2) volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖sobolevVecEval hd u x‖ ^ 2) =
      fun x ↦ ∑ m : Fin N, (sobolevH2Eval hd (u m) x) ^ 2 := by
    ext x; simp [EuclideanSpace.real_norm_sq_eq]
  rw [heq]; exact integrable_finsetSum Finset.univ fun m _ ↦ integrable_sobolevH2Eval_sq hd (u m)

/-- Squared vector `L²(ℝᵈ, ℝᴺ)` norm as the Lebesgue integral of `‖sobolevVecEval hd u x‖²`. -/
theorem sobolevVecL2Norm_sq_eq_integral_norm_sq (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N) :
    sobolevVecL2Norm u ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), ‖sobolevVecEval hd u x‖ ^ 2 := by
  rw [sobolevVecL2Norm_sq]
  simp_rw [norm_toLp_sq_eq_integral_sobolevH2Eval_sq hd]
  rw [← integral_finsetSum Finset.univ fun m _ ↦ integrable_sobolevH2Eval_sq hd (u m)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); simp [EuclideanSpace.real_norm_sq_eq]

/-- Integral expression `sobolevVecL2Norm u = √(∫ x, ‖sobolevVecEval hd u x‖²)` for the vector
`L²(ℝᵈ, ℝᴺ)` norm (`d = 2, 3`). -/
theorem sobolevVecL2Norm_eq_sqrt_integral_norm_sq (hd : d = 2 ∨ d = 3) (u : SobolevH2Vec d N) :
    sobolevVecL2Norm u =
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin d), ‖sobolevVecEval hd u x‖ ^ 2) := by
  rw [← sobolevVecL2Norm_sq_eq_integral_norm_sq hd u, Real.sqrt_sq (sobolevVecL2Norm_nonneg u)]

/-- Pointwise multiplication on `SobolevH2 d` (`d = 2, 3`). -/
def sobolevH2Mul (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ : SobolevH2 d) : SobolevH2 d :=
  RealFracSobolev.mulCLM (finrank_div_two_lt_two' hd) ϕ₁ ϕ₂

private lemma sobolevH2Mul_eq (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ : SobolevH2 d) :
    sobolevH2Mul hd ϕ₁ ϕ₂ = RealFracSobolev.mulCLM (finrank_div_two_lt_two' hd) ϕ₁ ϕ₂ := by rfl

/-- Canonical Sobolev Banach-algebra constant `c_a > 0` on `SobolevH2 d` (`d = 2, 3`). -/
def sobolevConstCa (hd : d = 2 ∨ d = 3) : ℝ :=
  ‖RealFracSobolev.mulCLM (E := EuclideanSpace ℝ (Fin d)) (finrank_div_two_lt_two' hd)‖

/-- Strict positivity `0 < sobolevConstCa hd` of the Sobolev algebra constant `c_a`. -/
theorem sobolevConstCa_pos (hd : d = 2 ∨ d = 3) : 0 < sobolevConstCa hd :=
  RealFracSobolev.norm_mulCLM_pos (finrank_div_two_lt_two' hd)

/-- Nonnegativity `0 ≤ sobolevConstCa hd` of the Sobolev algebra constant `c_a`. -/
theorem sobolevConstCa_nonneg (hd : d = 2 ∨ d = 3) : 0 ≤ sobolevConstCa hd :=
  (sobolevConstCa_pos hd).le

/-- Submultiplicative `H²(ℝᵈ)` algebra norm bound
`‖sobolevH2Mul hd ϕ₁ ϕ₂‖ ≤ sobolevConstCa hd * ‖ϕ₁‖ * ‖ϕ₂‖`. -/
theorem norm_sobolevH2Mul_le (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ : SobolevH2 d) :
    ‖sobolevH2Mul hd ϕ₁ ϕ₂‖ ≤ sobolevConstCa hd * ‖ϕ₁‖ * ‖ϕ₂‖ :=
  RealFracSobolev.norm_mulCLM_apply_le (finrank_div_two_lt_two' hd) ϕ₁ ϕ₂

/-- Pointwise evaluation of `sobolevH2Mul hd ϕ₁ ϕ₂` at `x ∈ ℝᵈ` (`d = 2, 3`). -/
@[simp, grind =] theorem sobolevH2Eval_sobolevH2Mul (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ : SobolevH2 d)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevH2Eval hd (sobolevH2Mul hd ϕ₁ ϕ₂) x =
      sobolevH2Eval hd ϕ₁ x * sobolevH2Eval hd ϕ₂ x :=
  RealFracSobolev.toZeroAtInftyCLM_mulCLM (finrank_div_two_lt_two' hd) ϕ₁ ϕ₂ x

/-- Almost-everywhere pointwise product formula for `(sobolevH2Mul hd ϕ₁ ϕ₂).toLp`. -/
theorem toLp_sobolevH2Mul_ae (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ : SobolevH2 d) :
    (sobolevH2Mul hd ϕ₁ ϕ₂).toLp =ᵐ[volume] fun x ↦ ϕ₁.toLp x * ϕ₂.toLp x :=
  RealFracSobolev.toLp_mulCLM_ae (finrank_div_two_lt_two' hd) ϕ₁ ϕ₂

/-- Commutativity of pointwise multiplication `sobolevH2Mul hd` on `SobolevH2 d`. -/
theorem sobolevH2Mul_comm (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ : SobolevH2 d) :
    sobolevH2Mul hd ϕ₁ ϕ₂ = sobolevH2Mul hd ϕ₂ ϕ₁ :=
  RealFracSobolev.mulCLM_comm (finrank_div_two_lt_two' hd) ϕ₁ ϕ₂

@[simp, grind =] theorem sobolevH2Mul_zero_left (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    sobolevH2Mul hd 0 ϕ = 0 := by simp [sobolevH2Mul_eq]

@[simp, grind =] theorem sobolevH2Mul_zero_right (hd : d = 2 ∨ d = 3) (ϕ : SobolevH2 d) :
    sobolevH2Mul hd ϕ 0 = 0 := by simp [sobolevH2Mul_eq]

@[simp, grind =] theorem sobolevH2Mul_add_left (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ ψ : SobolevH2 d) :
    sobolevH2Mul hd (ϕ₁ + ϕ₂) ψ = sobolevH2Mul hd ϕ₁ ψ + sobolevH2Mul hd ϕ₂ ψ := by
  simp [sobolevH2Mul_eq]

@[simp, grind =] theorem sobolevH2Mul_add_right (hd : d = 2 ∨ d = 3) (ϕ ψ₁ ψ₂ : SobolevH2 d) :
    sobolevH2Mul hd ϕ (ψ₁ + ψ₂) = sobolevH2Mul hd ϕ ψ₁ + sobolevH2Mul hd ϕ ψ₂ := by
  simp [sobolevH2Mul_eq]

@[simp, grind =] theorem sobolevH2Mul_sub_left (hd : d = 2 ∨ d = 3) (ϕ₁ ϕ₂ ψ : SobolevH2 d) :
    sobolevH2Mul hd (ϕ₁ - ϕ₂) ψ = sobolevH2Mul hd ϕ₁ ψ - sobolevH2Mul hd ϕ₂ ψ := by
  simp [sobolevH2Mul_eq]

@[simp, grind =] theorem sobolevH2Mul_sub_right (hd : d = 2 ∨ d = 3) (ϕ ψ₁ ψ₂ : SobolevH2 d) :
    sobolevH2Mul hd ϕ (ψ₁ - ψ₂) = sobolevH2Mul hd ϕ ψ₁ - sobolevH2Mul hd ϕ ψ₂ := by
  simp [sobolevH2Mul_eq]

@[simp, grind =] theorem sobolevH2Mul_smul_left (hd : d = 2 ∨ d = 3) (c : ℝ)
    (ϕ ψ : SobolevH2 d) : sobolevH2Mul hd (c • ϕ) ψ = c • sobolevH2Mul hd ϕ ψ := by
  simp [sobolevH2Mul_eq]

@[simp, grind =] theorem sobolevH2Mul_smul_right (hd : d = 2 ∨ d = 3) (c : ℝ)
    (ϕ ψ : SobolevH2 d) : sobolevH2Mul hd ϕ (c • ψ) = c • sobolevH2Mul hd ϕ ψ := by
  simp [sobolevH2Mul_eq]

/-- Pointwise `C₀(ℝᵈ, ℝ)` evaluation of `kernelConvCLM hK f` for `d = 2, 3` when `f =ᵐ ψ` for a
continuous representative `ψ ∈ C₀(ℝᵈ, ℝ)`. -/
theorem sobolevH2Eval_kernelConvCLM_apply (hd : d = 2 ∨ d = 3)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : MemLaplacianL1 K)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ψ : C₀(EuclideanSpace ℝ (Fin d), ℝ)} (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevH2Eval hd (RealFracSobolev.kernelConvCLM hK f) x =
      ∫ y : EuclideanSpace ℝ (Fin d), K (x - y) * ψ y :=
  RealFracSobolev.toZeroAtInftyCLM_kernelConvCLM_apply hK (finrank_div_two_lt_two' hd) hf x

/-- Young's `L¹ * L² → L²` convolution inequality on `ℝᵈ`:
`‖ϕ₁ ⋆ ϕ₂‖_{L²(ℝᵈ)} ≤ (∫ |ϕ₁|) * ‖ϕ₂‖_{L²(ℝᵈ)}`. -/
theorem norm_convolutionLp_two_le (ϕ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕ₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖convolutionLp ENNReal.ofNat_ne_top ϕ₁ volume ϕ₂‖ ≤ (∫ x, |ϕ₁ x|) * ‖ϕ₂‖ := by
  calc ‖convolutionLp ENNReal.ofNat_ne_top ϕ₁ volume ϕ₂‖
      ≤ ‖convolutionLp (F := ℝ) (p := 2) ENNReal.ofNat_ne_top ϕ₁ volume‖ * ‖ϕ₂‖ :=
        ContinuousLinearMap.le_opNorm _ ϕ₂
    _ ≤ (∫ x, ‖ϕ₁ x‖) * ‖ϕ₂‖ :=
        mul_le_mul_of_nonneg_right (norm_convolutionLp_le ENNReal.ofNat_ne_top ϕ₁) (norm_nonneg ϕ₂)
    _ = (∫ x, |ϕ₁ x|) * ‖ϕ₂‖ := by simp_rw [Real.norm_eq_abs]

/-- Weak-Laplacian `L²(ℝᵈ)` convolution bound
`‖Δ (ϕ₁ ⋆ ϕ₂)‖_{L²(ℝᵈ)} ≤ ‖weakLaplacianL1 ϕ₁‖_{L¹(ℝᵈ)} * ‖ϕ₂‖_{L²(ℝᵈ)}`. -/
theorem norm_laplacianCLM_kernelConvH2_le {ϕ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ₁ : MemLaplacianL1 ϕ₁) (ϕ₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖RealFracSobolev.laplacianCLM (RealFracSobolev.kernelConvCLM hϕ₁ ϕ₂)‖ ≤
      ‖weakLaplacianL1 ϕ₁‖ * ‖ϕ₂‖ :=
  RealFracSobolev.norm_laplacianCLM_kernelConvCLM_le hϕ₁ ϕ₂

/-- Combined `H²(ℝᵈ)` kernel-convolution bound
`‖ϕ₁ ⋆ ϕ₂‖_{H²(ℝᵈ)} ≤ laplacianL1Norm ϕ₁ * ‖ϕ₂‖_{L²(ℝᵈ)}`. -/
theorem norm_kernelConvH2_le {ϕ₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ₁ : MemLaplacianL1 ϕ₁)
    (ϕ₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖RealFracSobolev.kernelConvCLM hϕ₁ ϕ₂‖ ≤ laplacianL1Norm ϕ₁ * ‖ϕ₂‖ :=
  RealFracSobolev.norm_kernelConvCLM_apply_le hϕ₁ ϕ₂

end EmbeddingAlgebraConvolution

end Papers.arxiv_2506_15069
