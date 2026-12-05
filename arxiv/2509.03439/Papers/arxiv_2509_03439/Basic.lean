module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.Quadratic.HansonWrightBound
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Probabilistic Setting, Simple Random Tensors, and Euclidean Functions

This module formalizes Section 2 (`def:2.1`--`def:2.4`), the good event of Proposition 4.2
(`prop:4.2`), and the tensor filtration of Section 5 (`def:5.1`) of
*Concentration Inequalities for Sub-Weibull Random Tensors* (`arXiv:2509.03439v2`).

## Main declarations

* `subWeibullNorm`, `IsClassSAlpha`, `IsSubWeibull`, `eOrliczPsiNorm_le_iff_integral_exp_le_two`:
  Definition 2.1 (`\label{def:2.1}`), bridging `ProbabilityTheory.psiOrliczNorm` and
  `ProbabilityTheory.MemOrliczPsi` to the classical integral condition
  `∫ ω, Real.exp ((|X ω| / c) ^ α) ∂μ ≤ 2`.
* `simpleTensorVec`, `simpleRandomTensor`, `IsSimpleRandomTensor`:
  Definition 2.2 (`\label{def:2.2}`), simple random tensors $X = x_1 \otimes \cdots \otimes x_d$
  via canonical `Matrix.outerProd` and `Matrix.tensorEuclideanEquiv`.
* `IsEuclideanFunction`, `IsEuclideanFunctionOf`:
  Definition 2.3 (`\label{def:2.3}`), Euclidean functions $f(z) = \|Az\|_{\mathcal{H}}$ and
  Lipschitz/operator-norm compatibility.
* `varianceProxy`, `operatorScale`:
  Definition 2.4 (`\label{def:2.4}`), variance proxy $\|A\|_{HS}^2$ and operator scale
  $\|A\|_{op}$.
* `goodEvent`:
  the partial-product event $\mathcal{E}$ from Proposition 4.2 (`\label{prop:4.2}`).
* `tensorSigma`, `tensorFiltration`, `tensorMartingaleDiff`:
  Definition 5.1 (`\label{def:5.1}`), the natural tensor filtration and Doob increments.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_03439

/-! ### Definition 2.1: Sub-Weibull Orlicz Norm and Class $\mathcal{S}_\alpha$ -/

/-- The Orlicz $\psi_\alpha$-norm $\|X\|_{\psi_\alpha}$ (`def:2.1`, `main.tex:124-132`), backed
by canonical `ProbabilityTheory.psiOrliczNorm`. -/
noncomputable abbrev subWeibullNorm {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  ProbabilityTheory.psiOrliczNorm α X μ

/-- Membership in the sub-Weibull class $\mathcal{S}_\alpha$ for $\alpha \ge 1$ (`def:2.1`,
`main.tex:124-132`). -/
public abbrev IsClassSAlpha {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  1 ≤ α ∧ ProbabilityTheory.MemOrliczPsi α X μ

/-- Bundled $\psi_\alpha$-Orlicz bound `‖X‖_{ψ_α} ≤ K` for measurable `X`
(`def:2.1` / `thm:3.1`). -/
@[ext]
structure IsSubWeibull {Ω : Type*} [MeasurableSpace Ω] (α K : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable X μ
  memOrliczPsi : MemOrliczPsi α X μ
  norm_le : psiOrliczNorm α X μ ≤ K

/-- Bridge between `eOrliczPsiNorm α X μ ≤ c` and the defining integral condition
`∫ ω, Real.exp ((|X ω| / c) ^ α) ∂μ ≤ 2` (`def:2.1`, `main.tex:128`). -/
theorem eOrliczPsiNorm_le_iff_integral_exp_le_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {c : ℝ≥0} (hc : 0 < c) :
    eOrliczPsiNorm α X μ ≤ (c : ℝ≥0∞) ↔
      Integrable (fun ω ↦ Real.exp ((|X ω| / c) ^ α)) μ ∧
        ∫ ω, Real.exp ((|X ω| / c) ^ α) ∂μ ≤ 2 := by
  rw [eOrliczPsiNorm_le_coe_iff hα hX hc]
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp ((|X ω| / c) ^ α)) μ :=
    (show Continuous fun t : ℝ ↦ Real.exp ((|t| / (c : ℝ)) ^ α) from by
      fun_prop).comp_aestronglyMeasurable hX
  have hnonneg : ∀ ω, 0 ≤ Real.exp ((|X ω| / c) ^ α) - 1 := fun ω ↦ by
    rw [← psiOrlicz_def]; exact psiOrlicz_nonneg α (div_nonneg (abs_nonneg _) c.2)
  have hpsi_eq : (fun ω ↦ ENNReal.ofReal (psiOrlicz α (|X ω| / c))) =
      fun ω ↦ ENNReal.ofReal (Real.exp ((|X ω| / c) ^ α) - 1) := by
    ext ω; rw [psiOrlicz_def]
  constructor
  · intro hlint
    have hint_sub : Integrable (fun ω ↦ Real.exp ((|X ω| / c) ^ α) - 1) μ := by
      refine ⟨hmeas.sub aestronglyMeasurable_const, ?_⟩
      rw [HasFiniteIntegral, show (fun ω ↦ ‖Real.exp ((|X ω| / c) ^ α) - 1‖ₑ) =
          fun ω ↦ ENNReal.ofReal (psiOrlicz α (|X ω| / c)) from by
        ext ω; rw [Real.eNorm_eq_ofReal_abs, psiOrlicz_def, abs_of_nonneg (hnonneg ω)]]
      exact hlint.trans_lt ENNReal.one_lt_top
    have hint : Integrable (fun ω ↦ Real.exp ((|X ω| / c) ^ α)) μ :=
      (hint_sub.add (integrable_const (1 : ℝ))).congr (ae_of_all _ fun ω ↦ by simp)
    refine ⟨hint, ?_⟩
    have hle1 : ∫ ω, (Real.exp ((|X ω| / c) ^ α) - 1) ∂μ ≤ 1 := by
      have hof : ENNReal.ofReal (∫ ω, (Real.exp ((|X ω| / c) ^ α) - 1) ∂μ) =
          ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / c)) ∂μ := by
        rw [hpsi_eq, ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ hnonneg)]
      exact ENNReal.ofReal_le_one.mp (hof ▸ hlint)
    rw [integral_sub hint (integrable_const (1 : ℝ)), integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hle1
    linarith
  · rintro ⟨hint, hle2⟩
    have hint_sub : Integrable (fun ω ↦ Real.exp ((|X ω| / c) ^ α) - 1) μ :=
      hint.sub (integrable_const (1 : ℝ))
    have hle1 : ∫ ω, (Real.exp ((|X ω| / c) ^ α) - 1) ∂μ ≤ 1 := by
      rw [integral_sub hint (integrable_const (1 : ℝ)), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      linarith
    rw [hpsi_eq, ← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ hnonneg)]
    exact ENNReal.ofReal_le_one.mpr hle1

/-! ### Definition 2.2: Simple Random Tensor Space -/

/-- Simple tensor $x_1 \otimes \cdots \otimes x_d$ in `EuclideanSpace ℝ (Fin d → Fin n)`,
constructed via `Matrix.outerProd` and `Matrix.tensorEuclideanEquiv`. -/
noncomputable def simpleTensorVec {n d : ℕ} (x : Fin d → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin d → Fin n) :=
  Matrix.tensorEuclideanEquiv (Matrix.outerProd x)

@[simp]
theorem simpleTensorVec_apply {n d : ℕ} (x : Fin d → Fin n → ℝ) (i : Fin d → Fin n) :
    simpleTensorVec x i = ∏ k : Fin d, x k (i k) := by
  change (Matrix.tensorEuclideanEquiv (Matrix.outerProd x)).ofLp i = _
  rw [Matrix.ofLp_tensorEuclideanEquiv, Matrix.outerProd_apply]

theorem norm_simpleTensorVec {n d : ℕ} (x : Fin d → Fin n → ℝ) :
    ‖simpleTensorVec x‖ = ∏ k : Fin d, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (x k)‖ := by
  have hsq : ‖simpleTensorVec x‖ ^ 2 =
      ∏ k : Fin d, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (x k)‖ ^ 2 := by
    rw [simpleTensorVec, Matrix.norm_tensorEuclideanEquiv, Matrix.frobeniusNorm_def,
      Real.sq_sqrt (Matrix.frobeniusInner_self_nonneg _), Matrix.frobeniusInner_outerProd]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_prod _ fun k _ ↦ sq_nonneg _]
  refine Finset.prod_congr rfl fun k _ ↦ Real.sqrt_sq (norm_nonneg _)

theorem inner_simpleTensorVec {n d : ℕ} (x y : Fin d → Fin n → ℝ) :
    inner ℝ (simpleTensorVec x) (simpleTensorVec y) =
      ∏ k : Fin d, inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm (x k))
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (y k)) := by
  rw [simpleTensorVec, simpleTensorVec, Matrix.inner_tensorEuclideanEquiv,
    Matrix.frobeniusInner_outerProd]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Random simple tensor $X(\omega) = x_1(\omega) \otimes \cdots \otimes x_d(\omega)$. -/
noncomputable def simpleRandomTensor {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d → Fin n) :=
  simpleTensorVec (fun k i ↦ x k ω i)

@[simp]
theorem simpleRandomTensor_apply {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) (i : Fin d → Fin n) :
    simpleRandomTensor x ω i = ∏ k : Fin d, x k ω (i k) :=
  simpleTensorVec_apply (fun k i ↦ x k ω i) i

theorem norm_simpleRandomTensor {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    ‖simpleRandomTensor x ω‖ = ∏ k : Fin d, ‖x k ω‖ := by
  simpa [simpleRandomTensor] using norm_simpleTensorVec (fun k i ↦ x k ω i)

/-- Simple random tensor of class $\mathcal{S}_\alpha$ (`def:2.2`, `main.tex:138-145`):
independent vectors $x_1, \dots, x_d$ in $\mathbb{R}^n$, each with independent, centered,
unit-variance coordinates satisfying $\|x_{k,j}\|_{\psi_\alpha} \le K$. -/
@[ext]
structure IsSimpleRandomTensor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n d : ℕ) (α K : ℝ) (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) : Prop where
  indep_vec : iIndepFun x μ
  indep_coord : ∀ k : Fin d, iIndepFun (fun i ω ↦ x k ω i) μ
  measurable_vec : ∀ k : Fin d, Measurable (x k)
  integral_eq_zero : ∀ (k : Fin d) (i : Fin n), ∫ ω, x k ω i ∂μ = 0
  integral_sq_eq_one : ∀ (k : Fin d) (i : Fin n), ∫ ω, (x k ω i) ^ 2 ∂μ = 1
  memOrliczPsi : ∀ (k : Fin d) (i : Fin n), MemOrliczPsi α (fun ω ↦ x k ω i) μ
  psiOrliczNorm_le : ∀ (k : Fin d) (i : Fin n), psiOrliczNorm α (fun ω ↦ x k ω i) μ ≤ K

theorem IsSimpleRandomTensor.measurable_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {α K : ℝ} {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSimpleRandomTensor μ n d α K x) (k : Fin d) (i : Fin n) :
    Measurable (fun ω ↦ x k ω i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hx.measurable_vec k)

/-! ### Definition 2.3: Euclidean Functions -/

/-- A function $f : \mathbb{R}^{n^d} \to \mathbb{R}$ represented by a continuous linear map $A$ into
a Hilbert space $\mathcal{H}$ via $f(z) = \|Az\|_{\mathcal{H}}$ (`def:2.3`). -/
def IsEuclideanFunctionOf {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H)
    (f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ) : Prop :=
  ∀ z, f z = ‖A z‖

/-- Existential Euclidean function predicate $f(z) = \|Az\|_{\mathcal{H}}$ (`def:2.3`,
`main.tex:151-153`). -/
def IsEuclideanFunction {n d : ℕ} (f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H), IsEuclideanFunctionOf A f

theorem IsEuclideanFunctionOf.apply {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f)
    (z : EuclideanSpace ℝ (Fin d → Fin n)) : f z = ‖A z‖ :=
  hf z

theorem IsEuclideanFunctionOf.isEuclideanFunction {n d : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f) :
    IsEuclideanFunction f :=
  ⟨H, inferInstance, inferInstance, inferInstance, A, hf⟩

theorem IsEuclideanFunctionOf.nonneg {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f)
    (z : EuclideanSpace ℝ (Fin d → Fin n)) : 0 ≤ f z := by
  rw [hf z]; exact norm_nonneg _

theorem IsEuclideanFunctionOf.lipschitz {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f)
    (z w : EuclideanSpace ℝ (Fin d → Fin n)) : |f z - f w| ≤ ‖A‖ * ‖z - w‖ := by
  rw [hf z, hf w]
  calc |‖A z‖ - ‖A w‖| ≤ ‖A z - A w‖ := abs_norm_sub_norm_le (A z) (A w)
    _ = ‖A (z - w)‖ := by rw [map_sub]
    _ ≤ ‖A‖ * ‖z - w‖ := A.le_opNorm (z - w)

theorem IsEuclideanFunctionOf.opNorm_le_of_lipschitz {n d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] H}
    {f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ} (hf : IsEuclideanFunctionOf A f) {L : ℝ}
    (hL0 : 0 ≤ L) (hLip : ∀ z w, |f z - f w| ≤ L * ‖z - w‖) : ‖A‖ ≤ L := by
  refine A.opNorm_le_bound hL0 fun z ↦ ?_
  have hz := hLip z 0
  simpa [hf z, hf 0] using hz

/-! ### Definition 2.4: Diagonal and Off-Diagonal Parameters -/

/-- Variance proxy $V_A = \|A\|_{HS}^2$ (`def:2.4`, `main.tex:162`). -/
@[expose] noncomputable def varianceProxy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ProbabilityTheory.QuadraticConc.frobeniusNormSq A

theorem varianceProxy_eq_frobeniusNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    varianceProxy A = ProbabilityTheory.QuadraticConc.frobeniusNormSq A := rfl

theorem varianceProxy_eq_frobeniusNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    varianceProxy A = ProbabilityTheory.QuadraticConc.frobeniusNorm A ^ 2 :=
  (ProbabilityTheory.QuadraticConc.frobeniusNorm_sq A).symm

@[simp]
theorem varianceProxy_zero {n : ℕ} :
    varianceProxy (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [varianceProxy_eq_frobeniusNormSq, ProbabilityTheory.QuadraticConc.frobeniusNormSq_zero]

theorem varianceProxy_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ varianceProxy A :=
  ProbabilityTheory.QuadraticConc.frobeniusNormSq_nonneg A

/-- Operator scale $K_A = \|A\|_{op}$ (`def:2.4`, `main.tex:163`). -/
@[expose] noncomputable def operatorScale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ‖A‖

theorem operatorScale_eq_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    operatorScale A = ‖A‖ := rfl

theorem operatorScale_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ operatorScale A :=
  norm_nonneg A

theorem abs_diag_le_operatorScale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    |A i i| ≤ operatorScale A :=
  Matrix.abs_diag_le_l2_opNorm A i

theorem operatorScale_sq_le_varianceProxy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    operatorScale A ^ 2 ≤ varianceProxy A := by
  rw [operatorScale_eq_norm, varianceProxy_eq_frobeniusNormSq]
  rw [← QuadraticConc.frobeniusNorm_sq A]
  exact pow_le_pow_left₀ (norm_nonneg A) (QuadraticConc.opNorm_le_frobeniusNorm A) 2

/-! ### Proposition 4.2 & Definition 5.1: Good Event and Tensor Filtration -/

/-- The good event $\mathcal{E}$ from Proposition 4.2 (`prop:4.2`, `main.tex:249`): all $(d-1)$-fold
partial products of factor norms are bounded by $C_0 n^{(d-1)/2}$. -/
@[expose] def goodEvent {Ω : Type*} {n d : ℕ} (C₀ : ℝ)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) : Set Ω :=
  ⋂ k : Fin d, { ω | ∏ j ∈ Finset.univ.erase k, ‖x j ω‖ ≤ C₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) }

theorem mem_goodEvent_iff {Ω : Type*} {n d : ℕ} (C₀ : ℝ)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    ω ∈ goodEvent C₀ x ↔
      ∀ k : Fin d, ∏ j ∈ Finset.univ.erase k, ‖x j ω‖ ≤ C₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) :=
  Set.mem_iInter

/-- The sub-$\sigma$-algebra $\mathcal{F}_k = \sigma(x_1, \dots, x_k)$ (`def:5.1`,
`main.tex:336-339`, 0-indexed so `k = 0` is `⊥`). -/
@[expose, instance_reducible]
def tensorSigma {Ω : Type*} {n d : ℕ} (x : Fin d → Ω → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : MeasurableSpace Ω :=
  ⨆ (j : Fin d) (_ : (j : ℕ) < k), MeasurableSpace.comap (x j) inferInstance

@[simp]
theorem tensorSigma_zero {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) : tensorSigma x 0 = ⊥ := by
  simp [tensorSigma]

theorem le_tensorSigma {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) {k : ℕ} {j : Fin d} (hjk : (j : ℕ) < k) :
    MeasurableSpace.comap (x j) inferInstance ≤ tensorSigma x k :=
  le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap (x j) inferInstance) j hjk

theorem tensorSigma_mono {Ω : Type*} {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) {k l : ℕ} (hkl : k ≤ l) :
    tensorSigma x k ≤ tensorSigma x l :=
  iSup_mono fun _ ↦ iSup_le fun hjk ↦ le_iSup_of_le (lt_of_lt_of_le hjk hkl) le_rfl

/-- The natural tensor filtration $\mathfrak{F} = (\mathcal{F}_k)_{k \in \mathbb{N}}$
(`def:5.1`). -/
@[expose] def tensorFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (hx : ∀ j, Measurable (x j)) :
    Filtration ℕ mΩ where
  seq := tensorSigma x
  mono' _ _ hkl := tensorSigma_mono x hkl
  le' _ := iSup₂_le fun j _ ↦ (hx j).comap_le

theorem tensorFiltration_apply {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (hx : ∀ j, Measurable (x j)) (k : ℕ) :
    tensorFiltration x hx k = tensorSigma x k := rfl

/-- The martingale difference sequence $\Delta_k = \mathbb{E}[Z \mid \mathcal{F}_{k+1}] -
\mathbb{E}[Z \mid \mathcal{F}_k]$ (`lem:5.2`, `main.tex:347`). -/
@[expose] noncomputable def tensorMartingaleDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n d : ℕ} (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (hx : ∀ j, Measurable (x j))
    (Z : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  μ[Z | tensorFiltration x hx (k + 1)] ω - μ[Z | tensorFiltration x hx k] ω

theorem tensorMartingaleDiff_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n d : ℕ} (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (hx : ∀ j, Measurable (x j))
    (Z : Ω → ℝ) (k : ℕ) (ω : Ω) :
    tensorMartingaleDiff μ x hx Z k ω =
      μ[Z | tensorFiltration x hx (k + 1)] ω - μ[Z | tensorFiltration x hx k] ω := rfl

end Papers.arxiv_2509_03439
