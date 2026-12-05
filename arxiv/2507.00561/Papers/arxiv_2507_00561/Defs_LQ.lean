module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.Prelims
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Shared Linear-Quadratic Spectral Definitions and Witnesses

This module provides the spectral projection definitions, simple intervention predicates, similarity
ratios, and concrete carrier witnesses needed across Section 4 (`sec:LQ`) and Section 7
(`sec:LQ-proofs`) of Neuman and Tuschmann, *Stochastic Graphon Games with Interventions*
(`arXiv:2507.00561`), using standard Lean axioms:

1. **Finite-network spectral decomposition (`thm:LQ`)**: descending eigenvalues `networkEigenvalue`,
   orthonormal eigenvectors `networkEigenvector`, principal-component projections `networkPCProj`,
   pointwise Euclidean profile evaluation `evalNetworkAction`, and the non-vanishing principal
   component projection condition `AssumptionNetworkNonzeroProj`.
2. **Continuum graphon spectral decomposition (`thm:LQ-graphon`, `cor:similarity-ratio-graphon`,
   `prop:convergence-graphon`, `prop:convergence-rate-graphon`)**: eigenspaces `graphonEigenspace`,
   multiplicity `graphonMultiplicity`, orthogonal eigenspace projector `graphonEigenspaceProj`,
   eigenbasis `graphonEigenBasis`, basis-free eigenspace projection `graphonEigenspaceComponent`
   and energy `graphonEigenspaceEnergy`, principal-component mode coefficients `graphonModeCoeff`
   (as stochastic processes in $\mathcal{A}$ when $\theta \in L^2([0, 1]; \mathcal{A})$), cosine
   similarity ratio `similarityRatio`, and `IsSimpleGraphonIntervention`.
3. **Concrete spectral witnesses**: positive witnesses verifying nontriviality of
   `graphonEigenspace` for `Graphon.const volume 1` at eigenvalue `1` (`graphonMultiplicity = 1`),
   `IsSimpleGraphonIntervention`, and joint satisfaction of `AssumptionNetworkNonzeroProj` on
   `!![0, 1; 1, 0]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace unitInterval

/-! ### 1. Finite-network LQ spectral projections (`thm:LQ`) -/

/-- The `k`-th largest eigenvalue $\lambda_k^N(G)$ of a symmetric $N \times N$ matrix `G`,
indexed by `k : Fin N` in nonincreasing order (`\lambda_1^N \ge \dots \ge \lambda_N^N`). -/
def networkEigenvalue {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (k : Fin N) : ℝ :=
  (isHermitian_of_isSymm hG).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm k)

/-- Definitional formula for `networkEigenvalue`. -/
theorem networkEigenvalue_def {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (k : Fin N) :
    networkEigenvalue hG k =
      (isHermitian_of_isSymm hG).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm k) := by
  rfl

/-- `networkEigenvalue hG` is antitone (nonincreasing) in `k : Fin N`. -/
theorem antitone_networkEigenvalue {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) :
    Antitone (networkEigenvalue hG) := by
  intro a b hab
  exact (isHermitian_of_isSymm hG).eigenvalues₀_antitone hab

/-- Normalized real eigenvector $U^N_{\bullet k} \in \mathbb{R}^N$ corresponding to
`networkEigenvalue hG k`. -/
def networkEigenvector {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (k : Fin N) :
    EuclideanSpace ℝ (Fin N) :=
  (isHermitian_of_isSymm hG).eigenvectorBasis
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
      (Fin.cast (Fintype.card_fin N).symm k))

/-- Definitional formula for `networkEigenvector`. -/
theorem networkEigenvector_def {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (k : Fin N) :
    networkEigenvector hG k =
      (isHermitian_of_isSymm hG).eigenvectorBasis
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
          (Fin.cast (Fintype.card_fin N).symm k)) := by
  rfl

/-- The eigenvectors `networkEigenvector hG` form an orthonormal family in
`EuclideanSpace ℝ (Fin N)`. -/
theorem orthonormal_networkEigenvector {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) :
    Orthonormal ℝ (networkEigenvector hG) := by
  let e : Fin N ≃ Fin N := (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
  exact (isHermitian_of_isSymm hG).eigenvectorBasis.orthonormal.comp e e.injective

/-- Each `networkEigenvector hG k` is a unit vector in `EuclideanSpace ℝ (Fin N)`. -/
@[simp]
theorem norm_networkEigenvector {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (k : Fin N) :
    ‖networkEigenvector hG k‖ = 1 :=
  (orthonormal_networkEigenvector hG).norm_eq_one k

/-- Eigenvector equation `G.mulVec (networkEigenvector hG k).ofLp = ...`. -/
theorem mulVec_networkEigenvector {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (k : Fin N) :
    G.mulVec (networkEigenvector hG k).ofLp =
      networkEigenvalue hG k • (networkEigenvector hG k).ofLp := by
  let e1 : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let idx : Fin N := e1 (Fin.cast (Fintype.card_fin N).symm k)
  have hmul := (isHermitian_of_isSymm hG).mulVec_eigenvectorBasis idx
  have heig : (isHermitian_of_isSymm hG).eigenvalues idx = networkEigenvalue hG k := by
    rw [Matrix.IsHermitian.eigenvalues, show idx = e1 (Fin.cast (Fintype.card_fin N).symm k)
      from rfl, e1.symm_apply_apply]
    rfl
  simpa only [networkEigenvector_def, idx, e1, heig] using hmul

/-- Projection $\underline{d}_k = \sum_{i=1}^N U^N_{ik} d_i$ of a vector `d : Fin N → H` onto
the `k`-th principal component of `G`. -/
def networkPCProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (d : Fin N → H) (k : Fin N) : H :=
  ∑ i : Fin N, networkEigenvector hG k i • d i

/-- Definitional formula for `networkPCProj`. -/
theorem networkPCProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (d : Fin N → H) (k : Fin N) :
    networkPCProj hG d k = ∑ i : Fin N, networkEigenvector hG k i • d i := by
  rfl

/-- Linearity of `networkPCProj` in addition. -/
theorem networkPCProj_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (d₁ d₂ : Fin N → H) (k : Fin N) :
    networkPCProj hG (d₁ + d₂) k = networkPCProj hG d₁ k + networkPCProj hG d₂ k := by
  simp only [networkPCProj_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Linearity of `networkPCProj` in scalar multiplication. -/
theorem networkPCProj_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (c : ℝ) (d : Fin N → H) (k : Fin N) :
    networkPCProj hG (c • d) k = c • networkPCProj hG d k := by
  simp only [networkPCProj_def, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

/-- When `H = ℝ`, `networkPCProj hG d k` equals the Euclidean inner product with
`networkEigenvector hG k`. -/
theorem networkPCProj_real_eq_inner {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (d : Fin N → ℝ) (k : Fin N) :
    networkPCProj hG d k = ⟪networkEigenvector hG k, WithLp.toLp 2 d⟫_ℝ := by
  rw [networkPCProj_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]
  rfl

/-- Parseval identity for `networkPCProj`: $\sum_k \|\underline{d}_k\|^2 = \sum_i \|d_i\|^2$. -/
theorem sum_norm_sq_networkPCProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (d : Fin N → H) :
    ∑ k : Fin N, ‖networkPCProj hG d k‖ ^ 2 = networkNormSq d := by
  have hdual : ∀ i j : Fin N,
      ∑ k : Fin N, networkEigenvector hG k i * networkEigenvector hG k j =
        if i = j then 1 else 0 := by
    intro i j
    let hH := isHermitian_of_isSymm hG
    let U := hH.eigenvectorUnitary
    let e : Fin N ≃ Fin N := (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
    have hU : (U : Matrix (Fin N) (Fin N) ℝ) * (star U : Matrix (Fin N) (Fin N) ℝ) = 1 :=
      Unitary.coe_mul_star_self U
    have hstar : (star U : Matrix (Fin N) (Fin N) ℝ) =
        (U : Matrix (Fin N) (Fin N) ℝ).transpose := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hentry := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) hU
    rw [hstar, Matrix.mul_apply, Matrix.one_apply] at hentry
    have hreidx : ∑ k : Fin N, networkEigenvector hG k i * networkEigenvector hG k j =
        ∑ m : Fin N, (hH.eigenvectorBasis m) i * (hH.eigenvectorBasis m) j := by
      simpa only [networkEigenvector_def, e, Equiv.trans_apply,
        RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply] using
        Equiv.sum_comp e (fun m : Fin N ↦ (hH.eigenvectorBasis m) i * (hH.eigenvectorBasis m) j)
    rw [hreidx]
    simpa only [U, Matrix.transpose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] using hentry
  calc
    ∑ k : Fin N, ‖networkPCProj hG d k‖ ^ 2
      = ∑ k : Fin N,
          ⟪∑ i, networkEigenvector hG k i • d i, ∑ j, networkEigenvector hG k j • d j⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_self_eq_norm_sq, networkPCProj_def]
    _ = ∑ k : Fin N, ∑ i : Fin N, ∑ j : Fin N,
          (networkEigenvector hG k i * networkEigenvector hG k j) * ⟪d i, d j⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
            star_trivial, mul_assoc]
    _ = ∑ i : Fin N, ∑ j : Fin N,
          (∑ k : Fin N, networkEigenvector hG k i * networkEigenvector hG k j) * ⟪d i, d j⟫_ℝ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ i : Fin N, ∑ j : Fin N, (if i = j then (1 : ℝ) else 0) * ⟪d i, d j⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hdual i j]
    _ = ∑ i : Fin N, ‖d i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
    _ = networkNormSq d := (networkNormSq_def d).symm

/-- Parseval inner-product identity for `networkPCProj`. -/
theorem sum_inner_networkPCProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (c d : Fin N → H) :
    ∑ k : Fin N, ⟪networkPCProj hG c k, networkPCProj hG d k⟫_ℝ = networkInner c d := by
  have hpol := sum_norm_sq_networkPCProj hG (c + d)
  have hpolc := sum_norm_sq_networkPCProj hG c
  have hpold := sum_norm_sq_networkPCProj hG d
  have hlin : ∀ k, networkPCProj hG (c + d) k = networkPCProj hG c k + networkPCProj hG d k :=
    networkPCProj_add hG c d
  have h1 : ∑ k : Fin N, ‖networkPCProj hG c k + networkPCProj hG d k‖ ^ 2 =
      ∑ k : Fin N, (‖networkPCProj hG c k‖ ^ 2 +
        2 * ⟪networkPCProj hG c k, networkPCProj hG d k⟫_ℝ +
        ‖networkPCProj hG d k‖ ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ norm_add_sq_real _ _
  have h2 : networkNormSq (c + d) =
      networkNormSq c + 2 * networkInner c d + networkNormSq d := by
    simp only [networkNormSq_def, networkInner_def, Pi.add_apply, norm_add_sq_real,
      Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [hlin] at hpol
  rw [h1, h2] at hpol
  simp only [Finset.sum_add_distrib] at hpol
  rw [hpolc, hpold, ← Finset.mul_sum] at hpol
  linarith

/-- Pointwise evaluation map $p \mapsto (a^1_p, \dots, a^N_p) \in \mathbb{R}^N$ on a representative
of a finite-network progressive action vector `a : NetworkActionSpace ℱ P T N`. -/
def evalNetworkAction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {N : ℕ}
    (a : NetworkActionSpace ℱ P T N) (p : ProgDomain Ω ℱ T) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ a i p

/-- Coordinate evaluation formula for `evalNetworkAction`. -/
@[simp]
theorem evalNetworkAction_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {N : ℕ}
    (a : NetworkActionSpace ℱ P T N) (p : ProgDomain Ω ℱ T) (i : Fin N) :
    evalNetworkAction a p i = a i p := by
  rfl

/-- Almost everywhere on `ProgDomain Ω ℱ T`, the principal-component projection
`(networkPCProj hG a k : ActionSpace ℱ P T) p` equals the pointwise Euclidean inner product
`⟪evalNetworkAction a p, networkEigenvector hG k⟫_ℝ`. -/
theorem ae_eval_networkPCProj_eq_inner {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (a : NetworkActionSpace ℱ P T N) (k : Fin N) :
    ∀ᵐ p ∂progDomainMeasure ℱ P T,
      (networkPCProj hG a k : ActionSpace ℱ P T) p =
        ⟪evalNetworkAction a p, networkEigenvector hG k⟫_ℝ := by
  rw [networkPCProj_def]
  have hsum : (⇑(∑ i : Fin N, networkEigenvector hG k i • a i) : ProgDomain Ω ℱ T → ℝ) =ᵐ[
      progDomainMeasure ℱ P T]
      fun p ↦ ∑ i : Fin N, (networkEigenvector hG k i • a i : ActionSpace ℱ P T) p :=
    Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ networkEigenvector hG k i • a i)
  have hterm : ∀ i : Fin N,
      (⇑(networkEigenvector hG k i • a i) : ProgDomain Ω ℱ T → ℝ) =ᵐ[progDomainMeasure ℱ P T]
        fun p ↦ networkEigenvector hG k i * a i p := by
    intro i
    filter_upwards [Lp.coeFn_smul (networkEigenvector hG k i) (a i)] with p hp
    simpa [smul_eq_mul] using hp
  have hall : ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ i : Fin N,
      (⇑(networkEigenvector hG k i • a i) : ProgDomain Ω ℱ T → ℝ) p =
        networkEigenvector hG k i * a i p :=
    ae_all_iff.mpr hterm
  filter_upwards [hsum, hall] with p hp hpi
  rw [hp, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpi i, evalNetworkAction_apply, RCLike.inner_apply, conj_trivial]

/-- Non-vanishing principal-component projection hypothesis in `assum:property`: for every
eigenmode `k : Fin N`, the projected status-quo return $\underline{\theta}^N_k$ is nonzero
$\mathbb{P} \otimes dt$-a.e. -/
def AssumptionNetworkNonzeroProj {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : NetworkActionSpace ℱ P T N) : Prop :=
  ∀ k : Fin N, ∀ᵐ p ∂progDomainMeasure ℱ P T,
    (networkPCProj hG θ k : ActionSpace ℱ P T) p ≠ 0

/-- Definitional formula for `AssumptionNetworkNonzeroProj`. -/
theorem assumptionNetworkNonzeroProj_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : NetworkActionSpace ℱ P T N) :
    AssumptionNetworkNonzeroProj ℱ P T hG θ =
      (∀ k : Fin N, ∀ᵐ p ∂progDomainMeasure ℱ P T,
        (networkPCProj hG θ k : ActionSpace ℱ P T) p ≠ 0) := by
  rfl

/-- Characterization of `AssumptionNetworkNonzeroProj`. -/
@[simp]
theorem assumptionNetworkNonzeroProj_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (θ : NetworkActionSpace ℱ P T N) :
    AssumptionNetworkNonzeroProj ℱ P T hG θ ↔
      ∀ k : Fin N, ∀ᵐ p ∂progDomainMeasure ℱ P T,
        (networkPCProj hG θ k : ActionSpace ℱ P T) p ≠ 0 := by
  rfl

/-! ### 2. Graphon spectral decomposition and LQ intervention definitions (`sec:LQ`) -/

/-- Eigenspace $\ker(\boldsymbol{W} - \lambda \boldsymbol{I})$ of the self-adjoint compact
graphon integral operator $\boldsymbol{W}$ on $L^2([0, 1], \mathbb{R})$ at eigenvalue `lam`. -/
def graphonEigenspace (W : GraphonSpace) (lam : ℝ) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure unitInterval)) :=
  Module.End.eigenspace (graphonOp W.toSymmKernel :
    Module.End ℝ (Lp ℝ 2 (volume : Measure unitInterval))) lam

/-- Definitional formula for `graphonEigenspace`. -/
theorem graphonEigenspace_def (W : GraphonSpace) (lam : ℝ) :
    graphonEigenspace W lam =
      Module.End.eigenspace (graphonOp W.toSymmKernel :
        Module.End ℝ (Lp ℝ 2 (volume : Measure unitInterval))) lam := by
  rfl

/-- Membership characterization for `graphonEigenspace`. -/
@[simp]
theorem mem_graphonEigenspace_iff (W : GraphonSpace) (lam : ℝ)
    (f : Lp ℝ 2 (volume : Measure unitInterval)) :
    f ∈ graphonEigenspace W lam ↔ graphonOp W.toSymmKernel f = lam • f := by
  rw [graphonEigenspace_def, Module.End.mem_eigenspace_iff]
  rfl

/-- Every eigenspace `graphonEigenspace W lam` is topologically closed in
$L^2([0, 1], \mathbb{R})$. -/
theorem isClosed_graphonEigenspace (W : GraphonSpace) (lam : ℝ) :
    IsClosed (graphonEigenspace W lam : Set (Lp ℝ 2 (volume : Measure unitInterval))) :=
  ContinuousLinearMap.isClosed_eigenspace (graphonOp W.toSymmKernel) lam

/-- Every eigenspace `graphonEigenspace W lam` is a complete Hilbert subspace. -/
instance instCompleteSpaceGraphonEigenspace (W : GraphonSpace) (lam : ℝ) :
    CompleteSpace (graphonEigenspace W lam) :=
  (isClosed_graphonEigenspace W lam).completeSpace_coe

/-- Every eigenspace `graphonEigenspace W lam` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionGraphonEigenspace (W : GraphonSpace) (lam : ℝ) :
    (graphonEigenspace W lam).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (graphonEigenspace W lam)

/-- For any nonzero eigenvalue `lam ≠ 0`, `graphonEigenspace W lam` is finite-dimensional. -/
theorem finiteDimensional_graphonEigenspace (W : GraphonSpace) {lam : ℝ} (hlam : lam ≠ 0) :
    FiniteDimensional ℝ (graphonEigenspace W lam) :=
  ContinuousLinearMap.finite_dimensional_eigenspace
    (isCompactOperator_kernelIntegralCLM W.toSymmKernel) lam hlam

/-- Geometric multiplicity $m(\lambda) = \dim_{\mathbb{R}} \ker(\boldsymbol{W} - \lambda
\boldsymbol{I})$ of eigenvalue `lam`. -/
def graphonMultiplicity (W : GraphonSpace) (lam : ℝ) : ℕ :=
  Module.finrank ℝ (graphonEigenspace W lam)

/-- Definitional formula for `graphonMultiplicity`. -/
theorem graphonMultiplicity_def (W : GraphonSpace) (lam : ℝ) :
    graphonMultiplicity W lam = Module.finrank ℝ (graphonEigenspace W lam) := by
  rfl

/-- Orthogonal projector onto `graphonEigenspace W lam` in $L^2([0, 1], \mathbb{R})$. -/
def graphonEigenspaceProj (W : GraphonSpace) (lam : ℝ) :
    Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ]
      Lp ℝ 2 (volume : Measure unitInterval) :=
  (graphonEigenspace W lam).starProjection

/-- Definitional formula for `graphonEigenspaceProj`. -/
theorem graphonEigenspaceProj_def (W : GraphonSpace) (lam : ℝ) :
    graphonEigenspaceProj W lam = (graphonEigenspace W lam).starProjection := by
  rfl

/-- Orthogonal family property of distinct graphon eigenspaces. -/
theorem orthogonal_graphonEigenspace {W : GraphonSpace} {lam mu : ℝ} (hne : lam ≠ mu) :
    graphonEigenspace W lam ⟂ graphonEigenspace W mu := by
  have hsymm : (graphonOp W.toSymmKernel :
      Module.End ℝ (Lp ℝ 2 (volume : Measure unitInterval))).IsSymmetric :=
    (isSelfAdjoint_kernelIntegralCLM W.toSymmKernel).isSymmetric
  exact (hsymm.orthogonalFamily_eigenspaces).isOrtho hne

/-- Scalar projection / mode coefficient $\int_0^1 e(x) \, \theta(x) \, dx \in H$ of a continuum
profile $\theta \in L^2([0, 1]; H)$ along a scalar mode $e \in L^2([0, 1], \mathbb{R})$. When
$H = \mathbb{R}$, this equals $\langle e, \theta \rangle_{L^2}$; when $H = \mathcal{A}$, this
gives the progressive mode process $\underline{\theta}(\lambda)_j \in \mathcal{A}$. -/
def graphonModeCoeff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : Lp H 2 (volume : Measure unitInterval))
    (e : Lp ℝ 2 (volume : Measure unitInterval)) : H :=
  ∫ x : unitInterval, e x • θ x ∂(volume : Measure unitInterval)

/-- Definitional formula for `graphonModeCoeff`. -/
theorem graphonModeCoeff_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : Lp H 2 (volume : Measure unitInterval))
    (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    graphonModeCoeff θ e = ∫ x : unitInterval, e x • θ x ∂(volume : Measure unitInterval) := by
  rfl

/-- Integrability of `fun x ↦ e x • θ x` for `e : Lp ℝ 2 volume` and `θ : Lp H 2 volume`. -/
theorem integrable_smul_lp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : Lp H 2 (volume : Measure unitInterval))
    (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    Integrable (fun x : unitInterval ↦ e x • θ x) (volume : Measure unitInterval) := by
  have hmem : MemLp (fun x : unitInterval ↦ e x • θ x) (1 : ℝ≥0∞)
      (volume : Measure unitInterval) :=
    (Lp.memLp e).smul (Lp.memLp θ)
  exact (memLp_one_iff_integrable).mp hmem

/-- Additivity of `graphonModeCoeff` in the profile argument. -/
theorem graphonModeCoeff_add_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ₁ θ₂ : Lp H 2 (volume : Measure unitInterval))
    (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    graphonModeCoeff (θ₁ + θ₂) e = graphonModeCoeff θ₁ e + graphonModeCoeff θ₂ e := by
  simp only [graphonModeCoeff_def]
  have hae : (fun x : unitInterval ↦ e x • (θ₁ + θ₂) x) =ᵐ[volume]
      fun x : unitInterval ↦ e x • θ₁ x + e x • θ₂ x := by
    filter_upwards [Lp.coeFn_add θ₁ θ₂] with x hx
    rw [hx, Pi.add_apply, smul_add]
  rw [integral_congr_ae hae, integral_add (integrable_smul_lp θ₁ e) (integrable_smul_lp θ₂ e)]

/-- Homogeneity of `graphonModeCoeff` under real scalar multiplication on the left. -/
theorem graphonModeCoeff_smul_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) (θ : Lp H 2 (volume : Measure unitInterval))
    (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    graphonModeCoeff (c • θ) e = c • graphonModeCoeff θ e := by
  simp only [graphonModeCoeff_def]
  have hae : (fun x : unitInterval ↦ e x • (c • θ) x) =ᵐ[volume]
      fun x : unitInterval ↦ c • (e x • θ x) := by
    filter_upwards [Lp.coeFn_smul c θ] with x hx
    rw [hx, Pi.smul_apply, smul_comm]
  rw [integral_congr_ae hae, integral_smul]

/-- Homogeneity of `graphonModeCoeff` under real scalar multiplication on the right. -/
theorem graphonModeCoeff_smul_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : Lp H 2 (volume : Measure unitInterval)) (c : ℝ)
    (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    graphonModeCoeff θ (c • e) = c • graphonModeCoeff θ e := by
  simp only [graphonModeCoeff_def]
  have hae : (fun x : unitInterval ↦ (c • e) x • θ x) =ᵐ[volume]
      fun x : unitInterval ↦ c • (e x • θ x) := by
    filter_upwards [Lp.coeFn_smul c e] with x hx
    rw [hx, Pi.smul_apply, smul_assoc]
  rw [integral_congr_ae hae, integral_smul]

/-- Continuous linear map packaging of `graphonModeCoeff` in the `θ : Lp H 2 volume` argument. -/
def graphonModeCoeffCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    Lp H 2 (volume : Measure unitInterval) →L[ℝ] H :=
  ContinuousLinearMap.lpPairing (volume : Measure unitInterval) 2 2
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H) e

/-- Evaluation formula for `graphonModeCoeffCLM`. -/
@[simp]
theorem graphonModeCoeffCLM_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : Lp ℝ 2 (volume : Measure unitInterval))
    (θ : Lp H 2 (volume : Measure unitInterval)) :
    graphonModeCoeffCLM H e θ = graphonModeCoeff θ e := by
  rw [graphonModeCoeffCLM, ContinuousLinearMap.lpPairing_eq_integral, graphonModeCoeff_def]
  simp only [ContinuousLinearMap.lsmul_apply]

/-- When `H = ℝ`, `graphonModeCoeff θ e` equals the $L^2([0, 1], \mathbb{R})$ inner product
`⟪e, θ⟫_ℝ`. -/
theorem graphonModeCoeff_real_eq_inner
    (θ e : Lp ℝ 2 (volume : Measure unitInterval)) :
    graphonModeCoeff θ e = ⟪e, θ⟫_ℝ := by
  rw [graphonModeCoeff_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, real_inner_comm]
  rfl

/-- Canonical chosen Hilbert basis index type of `graphonEigenspace W lam`. -/
abbrev GraphonEigenIndex (W : GraphonSpace) (lam : ℝ) : Type :=
  (exists_hilbertBasis ℝ (graphonEigenspace W lam)).choose

/-- Orthonormal Hilbert basis of `graphonEigenspace W lam`. -/
def graphonEigenBasis (W : GraphonSpace) (lam : ℝ) :
    HilbertBasis (GraphonEigenIndex W lam) ℝ (graphonEigenspace W lam) :=
  (exists_hilbertBasis ℝ (graphonEigenspace W lam)).choose_spec.choose

/-- Definitional formula for `graphonEigenBasis`. -/
theorem graphonEigenBasis_def (W : GraphonSpace) (lam : ℝ) :
    graphonEigenBasis W lam =
      (exists_hilbertBasis ℝ (graphonEigenspace W lam)).choose_spec.choose := by
  rfl

/-- Every element of `graphonEigenBasis W lam` is an eigenfunction of `graphonOp W.toSymmKernel`
with eigenvalue `lam`. -/
theorem graphonOp_graphonEigenBasis (W : GraphonSpace) (lam : ℝ) (j : GraphonEigenIndex W lam) :
    graphonOp W.toSymmKernel (graphonEigenBasis W lam j :
      Lp ℝ 2 (volume : Measure unitInterval)) =
      lam • (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) :=
  (mem_graphonEigenspace_iff W lam _).mp (graphonEigenBasis W lam j).2

/-- Orthonormality of `graphonEigenBasis W lam` in $L^2([0, 1], \mathbb{R})$. -/
theorem orthonormal_graphonEigenBasis (W : GraphonSpace) (lam : ℝ) :
    Orthonormal ℝ (fun j : GraphonEigenIndex W lam ↦
      (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval))) :=
  (graphonEigenspace W lam).subtypeₗᵢ.orthonormal_comp_iff.mpr
    (graphonEigenBasis W lam).orthonormal

/-- Orthonormality across distinct eigenvalues `lam ≠ mu` of `graphonEigenBasis`. -/
theorem inner_graphonEigenBasis_eq_zero_of_ne {W : GraphonSpace} {lam mu : ℝ} (hne : lam ≠ mu)
    (j : GraphonEigenIndex W lam) (k : GraphonEigenIndex W mu) :
    ⟪(graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)),
      (graphonEigenBasis W mu k : Lp ℝ 2 (volume : Measure unitInterval))⟫_ℝ = 0 :=
  (orthogonal_graphonEigenspace hne).inner_eq
    (graphonEigenBasis W lam j).2 (graphonEigenBasis W mu k).2

/-- Squared norm $\sum_{j=1}^{m(\lambda)} \|\underline{\theta}(\lambda)_j\|_{\mathcal{A}}^2$
of the projection of $\theta \in L^2([0, 1]; H)$ onto the $\lambda$-eigenspace of `W`
(matching `‖‖\underline{θ}(λ)‖_{ℝ^{m(λ)}}‖_{𝒜}^2` by Tonelli/Fubini). -/
def graphonEigenspaceEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : GraphonSpace) (θ : Lp H 2 (volume : Measure unitInterval)) (lam : ℝ) : ℝ :=
  ∑' j : GraphonEigenIndex W lam,
    ‖graphonModeCoeff θ (graphonEigenBasis W lam j :
      Lp ℝ 2 (volume : Measure unitInterval))‖ ^ 2

/-- Definitional formula for `graphonEigenspaceEnergy`. -/
theorem graphonEigenspaceEnergy_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : GraphonSpace) (θ : Lp H 2 (volume : Measure unitInterval)) (lam : ℝ) :
    graphonEigenspaceEnergy W θ lam =
      ∑' j : GraphonEigenIndex W lam,
        ‖graphonModeCoeff θ (graphonEigenBasis W lam j :
          Lp ℝ 2 (volume : Measure unitInterval))‖ ^ 2 := by
  rfl

/-- `graphonEigenspaceEnergy W θ lam` is always nonnegative. -/
theorem graphonEigenspaceEnergy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : GraphonSpace) (θ : Lp H 2 (volume : Measure unitInterval)) (lam : ℝ) :
    0 ≤ graphonEigenspaceEnergy W θ lam :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- For scalar profiles `f : Lp ℝ 2 volume`, `graphonEigenspaceEnergy W f lam` equals
`‖graphonEigenspaceProj W lam f‖ ^ 2`. -/
theorem graphonEigenspaceEnergy_real_eq_norm_sq_proj
    (W : GraphonSpace) (f : Lp ℝ 2 (volume : Measure unitInterval)) (lam : ℝ) :
    graphonEigenspaceEnergy W f lam = ‖graphonEigenspaceProj W lam f‖ ^ 2 := by
  let U := graphonEigenspace W lam
  let b := graphonEigenBasis W lam
  have hinner : ∀ j : GraphonEigenIndex W lam,
      graphonModeCoeff f (b j : Lp ℝ 2 (volume : Measure unitInterval)) =
        ⟪(b j : Lp ℝ 2 (volume : Measure unitInterval)), f⟫_ℝ :=
    fun j ↦ graphonModeCoeff_real_eq_inner f (b j)
  have hrepr : ∀ j : GraphonEigenIndex W lam,
      b.repr (U.orthogonalProjectionOnto f) j =
        ⟪(b j : Lp ℝ 2 (volume : Measure unitInterval)), f⟫_ℝ := by
    intro j
    rw [HilbertBasis.repr_apply_apply]
    have hcoe : ⟪b j, U.orthogonalProjectionOnto f⟫_ℝ =
        ⟪(b j : Lp ℝ 2 (volume : Measure unitInterval)),
          (U.orthogonalProjectionOnto f : Lp ℝ 2 (volume : Measure unitInterval))⟫_ℝ := rfl
    rw [hcoe, Submodule.coe_orthogonalProjectionOnto_apply]
    have horth := Submodule.starProjection_inner_eq_zero f
      (b j : Lp ℝ 2 (volume : Measure unitInterval)) (b j).2
    rw [real_inner_comm, inner_sub_right] at horth
    linarith
  have hnorm : ‖U.orthogonalProjectionOnto f‖ ^ 2 =
      ∑' j, ‖⟪(b j : Lp ℝ 2 (volume : Measure unitInterval)), f⟫_ℝ‖ ^ 2 := by
    have h1 : ‖U.orthogonalProjectionOnto f‖ ^ 2 = ‖b.repr (U.orthogonalProjectionOnto f)‖ ^ 2 :=
      congrArg (· ^ 2) (b.repr.norm_map (U.orthogonalProjectionOnto f)).symm
    have hlp : ‖b.repr (U.orthogonalProjectionOnto f)‖ ^ (2 : ℝ) =
        ∑' j, ‖b.repr (U.orthogonalProjectionOnto f) j‖ ^ (2 : ℝ) := by
      simpa [ENNReal.toReal_ofNat] using
        lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          (b.repr (U.orthogonalProjectionOnto f))
    rw [Real.rpow_two] at hlp
    refine h1.trans (hlp.trans (tsum_congr fun j ↦ ?_))
    rw [Real.rpow_two, hrepr j]
  rw [graphonEigenspaceEnergy_def, graphonEigenspaceProj_def,
    ← Submodule.coe_orthogonalProjectionOnto_apply]
  change ∑' j, ‖graphonModeCoeff f (b j : Lp ℝ 2 (volume : Measure unitInterval))‖ ^ 2 =
    ‖(U.orthogonalProjectionOnto f : Lp ℝ 2 (volume : Measure unitInterval))‖ ^ 2
  rw [Submodule.norm_coe, hnorm]
  refine tsum_congr fun j ↦ ?_
  rw [hinner j]

/-- Basis-free Parseval identity for `graphonEigenspaceEnergy` on scalar `L^2([0, 1], ℝ)`. -/
theorem tsum_graphonEigenspaceEnergy_real_eq_norm_sq
    (W : GraphonSpace) (f : Lp ℝ 2 (volume : Measure unitInterval)) :
    ∑' lam : ℝ, graphonEigenspaceEnergy W f lam = ‖f‖ ^ 2 := by
  let T := graphonOp W.toSymmKernel
  have hTc : IsCompactOperator T :=
    isCompactOperator_kernelIntegralCLM W.toSymmKernel
  have hTS : (T : Module.End ℝ (Lp ℝ 2 (volume : Measure unitInterval))).IsSymmetric :=
    (isSelfAdjoint_kernelIntegralCLM W.toSymmKernel).isSymmetric
  have hortho : OrthogonalFamily ℝ (fun lam : ℝ ↦ graphonEigenspace W lam)
      fun lam ↦ (graphonEigenspace W lam).subtypeₗᵢ :=
    hTS.orthogonalFamily_eigenspaces
  have hbot : (⨆ lam : ℝ, graphonEigenspace W lam)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTS
  have htop : ⊤ ≤ (⨆ lam : ℝ, graphonEigenspace W lam).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]
  have hsum : IsHilbertSum ℝ (fun lam : ℝ ↦ graphonEigenspace W lam)
      fun lam ↦ (graphonEigenspace W lam).subtypeₗᵢ :=
    IsHilbertSum.mkInternal (fun lam : ℝ ↦ graphonEigenspace W lam) hortho htop
  let E_isom := hsum.linearIsometryEquiv
  have hnorm : ‖f‖ ^ 2 = ∑' lam : ℝ, ‖E_isom f lam‖ ^ 2 := by
    have h1 : ‖f‖ ^ 2 = ‖E_isom f‖ ^ 2 := congrArg (· ^ 2) (E_isom.norm_map f).symm
    have hlp : ‖E_isom f‖ ^ (2 : ℝ) = ∑' lam : ℝ, ‖E_isom f lam‖ ^ (2 : ℝ) := by
      simpa [ENNReal.toReal_ofNat] using
        lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (E_isom f)
    rw [Real.rpow_two] at hlp
    refine h1.trans (hlp.trans (tsum_congr fun lam ↦ ?_))
    rw [Real.rpow_two]
  have hcomp : ∀ lam : ℝ, (E_isom f lam : Lp ℝ 2 (volume : Measure unitInterval)) =
      graphonEigenspaceProj W lam f := by
    intro lam
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (E_isom f lam).2 ?_).symm
    intro w hw
    have hf_hasSum : HasSum (fun mu : ℝ ↦ (E_isom f mu : Lp ℝ 2 (volume : Measure unitInterval)))
        f := by
      have hs := hsum.hasSum_linearIsometryEquiv_symm (E_isom f)
      simpa [E_isom] using hs
    have hinner_sum : HasSum (fun mu : ℝ ↦
        ⟪w, (E_isom f mu : Lp ℝ 2 (volume : Measure unitInterval))⟫_ℝ) ⟪w, f⟫_ℝ :=
      hf_hasSum.map (innerSL ℝ w) (innerSL ℝ w).continuous
    have hsingle : ⟪w, f⟫_ℝ = ⟪w, (E_isom f lam : Lp ℝ 2 (volume : Measure unitInterval))⟫_ℝ := by
      refine hinner_sum.unique (hasSum_single lam fun mu hne ↦ ?_)
      rw [real_inner_comm]
      exact (orthogonal_graphonEigenspace hne).inner_eq (E_isom f mu).2 hw
    rw [real_inner_comm, inner_sub_right, hsingle, sub_self]
  rw [hnorm]
  refine tsum_congr fun lam ↦ ?_
  rw [graphonEigenspaceEnergy_real_eq_norm_sq_proj, ← hcomp lam, Submodule.norm_coe]

/-- Non-vanishing principal-component projection hypothesis in `assum:property-graphon`: for
every eigenvalue `lam ∈ spectrum ℝ (graphonOp W.toSymmKernel)` and every eigenbasis mode `j`,
`graphonModeCoeff θ (graphonEigenBasis W lam j)` is nonzero $\mathbb{P} \otimes dt$-a.e. -/
def AssumptionGraphonNonzeroProj {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : GraphonSpace) (θ : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval)) : Prop :=
  ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
    ∀ j : GraphonEigenIndex W lam,
      ∀ᵐ p ∂progDomainMeasure ℱ P T,
        (graphonModeCoeff θ (graphonEigenBasis W lam j :
          Lp ℝ 2 (volume : Measure unitInterval)) : ActionSpace ℱ P T) p ≠ 0

/-- Definitional formula for `AssumptionGraphonNonzeroProj`. -/
theorem assumptionGraphonNonzeroProj_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : GraphonSpace) (θ : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval)) :
    AssumptionGraphonNonzeroProj ℱ P T W θ =
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        ∀ j : GraphonEigenIndex W lam,
          ∀ᵐ p ∂progDomainMeasure ℱ P T,
            (graphonModeCoeff θ (graphonEigenBasis W lam j :
              Lp ℝ 2 (volume : Measure unitInterval)) : ActionSpace ℱ P T) p ≠ 0) := by
  rfl

/-- Product continuum action profile $x \mapsto e(x) \cdot c \in L^2([0, 1]; \mathcal{A})$ built
from a single progressive action process `c : ActionSpace ℱ P T` and a scalar spatial mode
`e : Lp ℝ 2 (volume : Measure unitInterval)`. -/
def scalarProfileFromProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (c : ActionSpace ℱ P T) (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight c).compLp e

/-- Definitional formula for `scalarProfileFromProcess`. -/
theorem scalarProfileFromProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (c : ActionSpace ℱ P T) (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    scalarProfileFromProcess c e = ((ContinuousLinearMap.id ℝ ℝ).smulRight c).compLp e := by
  rfl

/-- Almost-everywhere evaluation formula for `scalarProfileFromProcess`. -/
theorem coeFn_scalarProfileFromProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (c : ActionSpace ℱ P T) (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    ⇑(scalarProfileFromProcess c e) =ᵐ[volume] fun x : unitInterval ↦ e x • c := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp'
    ((ContinuousLinearMap.id ℝ ℝ).smulRight c) e] with x hx
  exact hx

/-- Squared norm of `scalarProfileFromProcess c e` equals `‖c‖ ^ 2 * ‖e‖ ^ 2`. -/
theorem norm_sq_scalarProfileFromProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (c : ActionSpace ℱ P T) (e : Lp ℝ 2 (volume : Measure unitInterval)) :
    ‖scalarProfileFromProcess c e‖ ^ 2 = ‖c‖ ^ 2 * ‖e‖ ^ 2 := by
  have h1 : ‖scalarProfileFromProcess c e‖ ^ 2 =
      ∫ x : unitInterval, ‖(scalarProfileFromProcess c e) x‖ ^ 2
        ∂(volume : Measure unitInterval) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact real_inner_self_eq_norm_sq _
  have h2 : ‖e‖ ^ 2 =
      ∫ x : unitInterval, e x * e x ∂(volume : Measure unitInterval) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
  have hae : (fun x : unitInterval ↦ ‖(scalarProfileFromProcess c e) x‖ ^ 2) =ᵐ[volume]
      fun x : unitInterval ↦ ‖c‖ ^ 2 * (e x * e x) := by
    filter_upwards [coeFn_scalarProfileFromProcess c e] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [h1, integral_congr_ae hae, integral_const_mul, ← h2]

/-- Mode coefficient of `scalarProfileFromProcess c e` along `e` when `‖e‖ = 1` equals `c`. -/
theorem graphonModeCoeff_scalarProfileFromProcess_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (c : ActionSpace ℱ P T) {e : Lp ℝ 2 (volume : Measure unitInterval)} (he : ‖e‖ = 1) :
    graphonModeCoeff (scalarProfileFromProcess c e) e = c := by
  rw [graphonModeCoeff_def]
  have hae : (fun x : unitInterval ↦ e x • (scalarProfileFromProcess c e) x) =ᵐ[volume]
      fun x : unitInterval ↦ (e x * e x) • c := by
    filter_upwards [coeFn_scalarProfileFromProcess c e] with x hx
    rw [hx, smul_smul]
  have hint_scal : ∫ x : unitInterval, e x * e x ∂(volume : Measure unitInterval) = 1 := by
    have h1 : ⟪e, e⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he, one_pow]
    rw [MeasureTheory.L2.inner_def] at h1
    simpa [real_inner_self_eq_norm_sq, sq] using h1
  rw [integral_congr_ae hae, integral_smul_const, hint_scal, one_smul]

/-- Scaling process $c^+_t = \sqrt{C_B} \frac{\underline{\theta}_t(\lambda_1)_1}
{\|\underline{\theta}(\lambda_1)_1\|_{\mathcal{A}}}$ in the definition of simple graphon
interventions (`L839`). -/
def simpleInterventionScaleProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (C_B : ℝ) (W : GraphonSpace)
    (θ : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval))
    (lam : ℝ) (j : GraphonEigenIndex W lam) : ActionSpace ℱ P T :=
  let mode := graphonModeCoeff θ (graphonEigenBasis W lam j :
    Lp ℝ 2 (volume : Measure unitInterval))
  (Real.sqrt C_B / ‖mode‖) • mode

/-- Definitional formula for `simpleInterventionScaleProcess`. -/
theorem simpleInterventionScaleProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (C_B : ℝ) (W : GraphonSpace)
    (θ : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval))
    (lam : ℝ) (j : GraphonEigenIndex W lam) :
    simpleInterventionScaleProcess C_B W θ lam j =
      (Real.sqrt C_B / ‖graphonModeCoeff θ (graphonEigenBasis W lam j :
        Lp ℝ 2 (volume : Measure unitInterval))‖) •
        graphonModeCoeff θ (graphonEigenBasis W lam j :
          Lp ℝ 2 (volume : Measure unitInterval)) := by
  rfl

/-- When the mode coefficient `graphonModeCoeff θ (graphonEigenBasis W lam j)` is nonzero,
the norm of `simpleInterventionScaleProcess C_B W θ lam j` equals `Real.sqrt C_B`. -/
theorem norm_simpleInterventionScaleProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (C_B : ℝ) (W : GraphonSpace)
    (θ : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval))
    (lam : ℝ) (j : GraphonEigenIndex W lam)
    (hne : graphonModeCoeff θ (graphonEigenBasis W lam j :
      Lp ℝ 2 (volume : Measure unitInterval)) ≠ 0) :
    ‖simpleInterventionScaleProcess C_B W θ lam j‖ = Real.sqrt C_B := by
  rw [simpleInterventionScaleProcess_def, norm_smul, Real.norm_of_nonneg
    (div_nonneg (Real.sqrt_nonneg C_B) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]

/-- Simple continuum intervention predicate (`L836–848` and `prop:convergence-rate-graphon`):
when $\beta > 0$ ($\beta < 0$), $\hat\theta \in \mathcal{A}^\infty$ is simple with respect to a
simple top (bottom) eigenvalue `lam` of `W` if `m(lam) = 1` and
$\hat\theta^x = c^\pm e_{\lambda, 1}(x)$ where $e_{\lambda, 1}$ is a unit eigenfunction in
`graphonEigenspace W lam` and
$c^\pm = \sqrt{C_B} \frac{\underline{\theta}(\lambda)_1}{\|\underline{\theta}(\lambda)_1\|}$
(note that replacing $e_{\lambda, 1}$ by $-e_{\lambda, 1}$ simultaneously flips both
$\underline{\theta}(\lambda)_1$ and $e_{\lambda, 1}$, leaving $c^\pm e_{\lambda, 1}$ strictly
invariant). -/
def IsSimpleGraphonIntervention {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (β C_B : ℝ) (W : GraphonSpace)
    (θ θHat : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval)) : Prop :=
  ∃ (lam : ℝ) (j : GraphonEigenIndex W lam),
    graphonMultiplicity W lam = 1 ∧
    ((0 < β ∧ ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≤ lam) ∨
     (β < 0 ∧ ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam ≤ mu)) ∧
    θHat = scalarProfileFromProcess
      (simpleInterventionScaleProcess C_B W θ lam j)
      (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval))

/-- Definitional formula for `IsSimpleGraphonIntervention`. -/
theorem isSimpleGraphonIntervention_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (β C_B : ℝ) (W : GraphonSpace)
    (θ θHat : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval)) :
    IsSimpleGraphonIntervention β C_B W θ θHat =
      (∃ (lam : ℝ) (j : GraphonEigenIndex W lam),
        graphonMultiplicity W lam = 1 ∧
        ((0 < β ∧ ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≤ lam) ∨
         (β < 0 ∧ ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam ≤ mu)) ∧
        θHat = scalarProfileFromProcess
          (simpleInterventionScaleProcess C_B W θ lam j)
          (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval))) := by
  rfl

/-- A simple graphon intervention has `‖θHat‖ ^ 2 = C_B` whenever `0 ≤ C_B` and the corresponding
status-quo mode coefficient is nonzero. -/
theorem norm_sq_of_isSimpleGraphonIntervention {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {β C_B : ℝ} (hCB : 0 ≤ C_B) {W : GraphonSpace}
    {θ θHat : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval)}
    (hsim : IsSimpleGraphonIntervention β C_B W θ θHat)
    (hne : ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      graphonModeCoeff θ (graphonEigenBasis W lam j :
        Lp ℝ 2 (volume : Measure unitInterval)) ≠ 0) :
    ‖θHat‖ ^ 2 = C_B := by
  rcases hsim with ⟨lam, j, _, _, rfl⟩
  rw [norm_sq_scalarProfileFromProcess, norm_simpleInterventionScaleProcess C_B W θ lam j
    (hne lam j), Real.sq_sqrt hCB,
    (orthonormal_graphonEigenBasis W lam).norm_eq_one j]
  norm_num

/-- Cosine similarity ratio
$\bar r_\lambda = \frac{\rho(\bar\theta, e_{\lambda, j})}{\rho(\theta, e_{\lambda, j})}$
(`L815`). -/
def similarityRatio (fBar f e : Lp ℝ 2 (volume : Measure unitInterval)) : ℝ :=
  cosineSimilarity fBar e / cosineSimilarity f e

/-- Definitional formula for `similarityRatio`. -/
theorem similarityRatio_def (fBar f e : Lp ℝ 2 (volume : Measure unitInterval)) :
    similarityRatio fBar f e = cosineSimilarity fBar e / cosineSimilarity f e := by
  rfl

/-! ### 3. Concrete spectral witnesses (`Graphon.const volume 1` and `!![0, 1; 1, 0]`) -/

/-- For the constant-$1$ graphon `W = Graphon.const volume 1`, `graphonOp W.toSymmKernel` is the
orthogonal projector onto constant functions:
`graphonOp W.toSymmKernel f = Lp.const 2 volume (∫ y, f y)`. -/
theorem graphonOp_const_one_apply (f : Lp ℝ 2 (volume : Measure unitInterval)) :
    graphonOp (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel f =
      Lp.const 2 (volume : Measure unitInterval)
        (∫ y : unitInterval, f y ∂(volume : Measure unitInterval)) := by
  set W := Graphon.const (volume : Measure unitInterval) 1
  refine Lp.ext ?_
  filter_upwards [coeFn_kernelIntegralCLM W.toSymmKernel f,
    Lp.coeFn_const 2 (volume : Measure unitInterval)
      (∫ y : unitInterval, f y ∂(volume : Measure unitInterval))] with x hfx hconst
  rw [hfx, hconst, Function.const_apply]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [W]
  rw [TauCeti.DenseGraphLimits.Graphon.coe_toSymmKernel,
    TauCeti.DenseGraphLimits.Graphon.const_apply]
  simp

/-- For the constant-$1$ graphon `W = Graphon.const volume 1`, `graphonEigenspace W 1` equals the
1-dimensional span of `Lp.const 2 volume 1`, so `graphonMultiplicity W 1 = 1` and
`graphonMultiplicity W 2 = 0`. -/
theorem witness_graphonEigenspace_const_one :
    let W := Graphon.const (volume : Measure unitInterval) 1
    graphonEigenspace W 1 =
      Submodule.span ℝ {Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)} ∧
    graphonMultiplicity W 1 = 1 ∧
    graphonMultiplicity W 2 = 0 := by
  intro W
  set u : Lp ℝ 2 (volume : Measure unitInterval) :=
    Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ = 1 := by
      rw [Lp.norm_const' 2 (volume : Measure unitInterval) (1 : ℝ)
        two_ne_zero ENNReal.ofNat_ne_top]
      simp [Measure.real]
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hu_eq : graphonOp W.toSymmKernel u = u := by
    rw [graphonOp_const_one_apply]
    have hint : ∫ y : unitInterval, u y ∂(volume : Measure unitInterval) = 1 := by
      have hae : (fun y : unitInterval ↦ u y) =ᵐ[volume] fun _ : unitInterval ↦ (1 : ℝ) :=
        Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ)
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    rw [hint]
  have heq : graphonEigenspace W 1 = Submodule.span ℝ {u} := by
    ext f
    rw [mem_graphonEigenspace_iff, one_smul, Submodule.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨∫ y : unitInterval, f y ∂(volume : Measure unitInterval), ?_⟩
      have h1 := graphonOp_const_one_apply f
      rw [hf] at h1
      have hconst_smul : (∫ y : unitInterval, f y ∂(volume : Measure unitInterval)) • u =
          Lp.const 2 (volume : Measure unitInterval)
            (∫ y : unitInterval, f y ∂(volume : Measure unitInterval)) := by
        refine Lp.ext ?_
        filter_upwards [
          Lp.coeFn_smul (∫ y : unitInterval, f y ∂(volume : Measure unitInterval)) u,
          Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ),
          Lp.coeFn_const 2 (volume : Measure unitInterval)
            (∫ y : unitInterval, f y ∂(volume : Measure unitInterval))] with x hx1 hx2 hx3
        rw [hx1, Pi.smul_apply, hx2, hx3, Function.const_apply, Function.const_apply, smul_eq_mul,
          mul_one]
      exact hconst_smul.trans h1.symm
    · rintro ⟨c, rfl⟩
      rw [map_smul, hu_eq]
  refine ⟨heq, ?_, ?_⟩
  · rw [graphonMultiplicity_def, heq, finrank_span_singleton hu_ne]
  · have h2 : graphonEigenspace W 2 = ⊥ := by
      ext f
      rw [mem_graphonEigenspace_iff, Submodule.mem_bot]
      constructor
      · intro hf
        have hspec : (2 : ℝ) ∉ spectrum ℝ (graphonOp W.toSymmKernel) := by
          intro hmem
          have : Nontrivial (Lp ℝ 2 (volume : Measure unitInterval)) := by
            refine ⟨⟨0, u, hu_ne.symm⟩⟩
          have : NormOneClass (Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ]
              Lp ℝ 2 (volume : Measure unitInterval)) := ⟨ContinuousLinearMap.norm_id⟩
          have hle := (spectrum.norm_le_norm_of_mem hmem).trans
            (norm_kernelIntegralCLM_graphon_le_one W)
          norm_num at hle
        by_contra hfne
        have heig : Module.End.HasEigenvalue (graphonOp W.toSymmKernel :
            Module.End ℝ (Lp ℝ 2 (volume : Measure unitInterval))) 2 :=
          Module.End.hasEigenvalue_of_hasEigenvector
            (Module.End.hasEigenvector_iff.mpr ⟨(mem_graphonEigenspace_iff W 2 f).mpr hf, hfne⟩)
        exact hspec (by
          simpa only [graphonOp_def] using
            ((isCompactOperator_kernelIntegralCLM
              W.toSymmKernel).hasEigenvalue_iff_mem_spectrum (μ := 2) (by norm_num)).mp heig)
      · rintro rfl
        simp
    rw [graphonMultiplicity_def, h2, finrank_bot]

/-- Joint witness for `IsSimpleGraphonIntervention`, `AssumptionGraphonNonzeroProj`, and
`AssumptionNetworkNonzeroProj` on `boolConstFiltration` and `boolUniformMeasure`. -/
theorem witness_simpleGraphonIntervention_and_nonzeroProj :
    let ℱ := boolConstFiltration
    let P := boolUniformMeasure
    let T : ℝ≥0 := 1
    let W := Graphon.const (volume : Measure unitInterval) 1
    let c : ActionSpace ℱ P T := Lp.const 2 (progDomainMeasure ℱ P T) (1 : ℝ)
    let θ := scalarProfileFromProcess c (Lp.const 2 (volume : Measure unitInterval) (1 : ℝ))
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    let θN : NetworkActionSpace ℱ P T 2 := ![c, (2 : ℝ) • c]
    AssumptionNetworkNonzeroProj ℱ P T hG θN ∧
    ∃ θHat : Lp (ActionSpace ℱ P T) 2 (volume : Measure unitInterval),
      IsSimpleGraphonIntervention 1 1 W θ θHat ∧ ‖θHat‖ ^ 2 = 1 := by
  intro ℱ P T W c θ G hG θN
  have hc_ae : ∀ᵐ p ∂progDomainMeasure ℱ P T, c p = 1 := by
    filter_upwards [Lp.coeFn_const 2 (progDomainMeasure ℱ P T) (1 : ℝ)] with p hp
    exact hp
  refine ⟨?_, ?_⟩
  · rw [assumptionNetworkNonzeroProj_iff]
    intro k
    set v := networkEigenvector hG k
    have hv_norm : ‖v‖ = 1 := norm_networkEigenvector hG k
    have hmul := mulVec_networkEigenvector hG k
    set lam := networkEigenvalue hG k
    have h0 : v 1 = lam * v 0 := by
      have := congrFun hmul 0
      simpa [v, lam, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul] using this
    have h1 : v 0 = lam * v 1 := by
      have := congrFun hmul 1
      simpa [v, lam, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul] using this
    have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have hs := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow, Fin.sum_univ_two] at hs
      simpa [Real.norm_eq_abs, sq_abs] using hs.symm
    have hlam : lam = 1 ∨ lam = -1 := by
      have hsq_lam : lam ^ 2 * (v 0 ^ 2 + v 1 ^ 2) = v 0 ^ 2 + v 1 ^ 2 := by
        calc
          lam ^ 2 * (v 0 ^ 2 + v 1 ^ 2) = (lam * v 0) ^ 2 + (lam * v 1) ^ 2 := by ring
          _ = v 1 ^ 2 + v 0 ^ 2 := by rw [← h0, ← h1]
          _ = v 0 ^ 2 + v 1 ^ 2 := by ring
      rw [hsq, mul_one] at hsq_lam
      exact sq_eq_one_iff.mp hsq_lam
    have hcomb : v 0 + 2 * v 1 ≠ 0 := by
      rcases hlam with hlam1 | hlam1
      · rw [hlam1, one_mul] at h0
        have hv0 : v 0 ^ 2 = 1 / 2 := by
          have : v 0 ^ 2 + v 0 ^ 2 = 1 := by simpa [h0] using hsq
          linarith
        intro hz
        have : v 0 = 0 := by linarith
        nlinarith
      · rw [hlam1, neg_one_mul] at h0
        have hv0 : v 0 ^ 2 = 1 / 2 := by
          have : v 0 ^ 2 + (-v 0) ^ 2 = 1 := by simpa [h0] using hsq
          nlinarith
        intro hz
        have : v 0 = 0 := by linarith
        nlinarith
    have hae : (networkPCProj hG θN k : ActionSpace ℱ P T) =ᵐ[progDomainMeasure ℱ P T]
        fun p ↦ v 0 * θN 0 p + v 1 * θN 1 p := by
      rw [networkPCProj_def, Fin.sum_univ_two]
      filter_upwards [Lp.coeFn_add (v 0 • θN 0) (v 1 • θN 1),
        Lp.coeFn_smul (v 0) (θN 0),
        Lp.coeFn_smul (v 1) (θN 1)] with p hpadd hp0 hp1
      rw [hpadd, Pi.add_apply, hp0, hp1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [hae, hc_ae, Lp.coeFn_smul (2 : ℝ) c] with p hp hcp h2c
    rw [hp]
    have hθ0 : θN 0 p = 1 := hcp
    have hθ1 : θN 1 p = 2 := by
      change ((2 : ℝ) • c : ActionSpace ℱ P T) p = 2
      rw [h2c, Pi.smul_apply, hcp, smul_eq_mul, mul_one]
    rw [hθ0, hθ1]
    intro hzero
    exact hcomb (by linarith)
  · obtain ⟨_, hmult, _⟩ := witness_graphonEigenspace_const_one
    have hne : Nonempty (GraphonEigenIndex W 1) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hfin0 : Module.finrank ℝ (graphonEigenspace W 1) = 0 := by
        have htop0 : (⊤ : Submodule ℝ (graphonEigenspace W 1)) = ⊥ := by
          ext x
          simp only [Submodule.mem_top, Submodule.mem_bot, true_iff]
          have hsum := (graphonEigenBasis W 1).hasSum_repr x
          have h0 : HasSum (fun _ : GraphonEigenIndex W 1 ↦ (0 : graphonEigenspace W 1)) 0 :=
            hasSum_zero
          have hfun : (fun i : GraphonEigenIndex W 1 ↦
              ((graphonEigenBasis W 1).repr x i) • graphonEigenBasis W 1 i) =
              fun _ : GraphonEigenIndex W 1 ↦ (0 : graphonEigenspace W 1) := by
            funext i
            exact False.elim (hempty.false i)
          rw [hfun] at hsum
          exact hsum.unique h0
        rw [← finrank_top, htop0, finrank_bot]
      rw [graphonMultiplicity_def, hfin0] at hmult
      norm_num at hmult
    obtain ⟨j⟩ := hne
    set e := (graphonEigenBasis W 1 j : Lp ℝ 2 (volume : Measure unitInterval))
    have he_mem : e ∈ graphonEigenspace W 1 := (graphonEigenBasis W 1 j).2
    obtain ⟨he_span, _, _⟩ := witness_graphonEigenspace_const_one
    rw [he_span, Submodule.mem_span_singleton] at he_mem
    rcases he_mem with ⟨s, hs⟩
    set u : Lp ℝ 2 (volume : Measure unitInterval) :=
      Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)
    have hu_norm : ‖u‖ = 1 := by
      rw [Lp.norm_const' 2 (volume : Measure unitInterval) (1 : ℝ)
        two_ne_zero ENNReal.ofNat_ne_top]
      simp [Measure.real]
    have he_norm : ‖e‖ = 1 := (orthonormal_graphonEigenBasis W 1).norm_eq_one j
    have hs_eq : s = 1 ∨ s = -1 := by
      have hsnorm : |s| = 1 := by
        calc
          |s| = ‖s‖ := (Real.norm_eq_abs s).symm
          _ = ‖s‖ * ‖u‖ := by rw [hu_norm, mul_one]
          _ = ‖s • u‖ := (norm_smul s u).symm
          _ = ‖e‖ := by rw [hs]
          _ = 1 := he_norm
      exact abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsnorm
    refine ⟨scalarProfileFromProcess (simpleInterventionScaleProcess 1 W θ 1 j) e,
      ⟨1, j, hmult, Or.inl ⟨zero_lt_one, fun mu hmu ↦ ?_⟩, rfl⟩, ?_⟩
    · have : Nontrivial (Lp ℝ 2 (volume : Measure unitInterval)) := ⟨⟨0, u, fun h ↦ by
        rw [← h, norm_zero] at hu_norm; norm_num at hu_norm⟩⟩
      have : NormOneClass (Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ]
          Lp ℝ 2 (volume : Measure unitInterval)) := ⟨ContinuousLinearMap.norm_id⟩
      have hle := (spectrum.norm_le_norm_of_mem hmu).trans
        (norm_kernelIntegralCLM_graphon_le_one W)
      exact (abs_le.mp (by simpa [Real.norm_eq_abs] using hle)).2
    · have hmode : graphonModeCoeff θ e = s • c := by
        rw [← hs, graphonModeCoeff_smul_right,
          graphonModeCoeff_scalarProfileFromProcess_self c hu_norm]
      have hmode_ne : graphonModeCoeff θ e ≠ 0 := by
        rw [hmode, smul_ne_zero_iff]
        refine ⟨by rcases hs_eq with rfl | rfl <;> norm_num, fun hc0 ↦ ?_⟩
        have hpos : 0 < (progDomainMeasure ℱ P T).real Set.univ :=
          ENNReal.toReal_pos progDomainMeasure_bool_univ_pos.ne'
            (measure_ne_top (progDomainMeasure ℱ P T) Set.univ)
        have hcnorm : ‖c‖ ≠ 0 := by
          rw [Lp.norm_const' 2 (progDomainMeasure ℱ P T) (1 : ℝ)
            two_ne_zero ENNReal.ofNat_ne_top]
          simp [ENNReal.toReal_ofNat, (Real.rpow_pos_of_pos hpos _).ne']
        exact hcnorm (hc0 ▸ norm_zero)
      rw [norm_sq_scalarProfileFromProcess,
        norm_simpleInterventionScaleProcess 1 W θ 1 j hmode_ne, he_norm]
      norm_num

end Papers.arxiv_2507_00561

end
