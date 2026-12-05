module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Nicola Bastianello,
   Themistoklis Charalambous, Karl H. Johansson, "Distributed Optimization and Learning for
   Automated Stepsize Selection with Finite Time Coordination", arXiv:2508.05887 (v1),
   https://arxiv.org/abs/2508.05887, DOI: https://doi.org/10.1109/CDC57313.2025.11312517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Papers.arxiv_2508_05887.FiniteTimeConsensus

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Problem Formulation, Consensus Projection, Operational Assumptions, and Algorithm 1 Updates

This module formalizes Section IV (Problem Formulation, Equations (8a)–(8b) and (9), and
Operational Assumptions 1–4), Section V.A (Algorithm 1 DLAS-R-FTC local and coordinated update
rules, Equation (10)), and Section VI (linear regression local cost Equation (15) and normalized
distance-to-optimal metric Equation (16)) of `arXiv:2508.05887v1`:

1. **Distributed Optimization Problem (Equations (8a)–(8b) and (9))**:
   On the $N$-fold Hilbert product space $\mathcal{H} = \mathrm{PiLp}\ 2\ (\mathrm{fun}\ \_ : V
   \mapsto E)$, we define the global cost function $F(\mathbf{x}) = \sum_{i \in V} f_i(x_i)$
   (`globalCost`), global gradient $\nabla F(\mathbf{x})$ (`globalGrad`), finite-sum local empirical
   risk $f_i(x_i) = \frac{1}{m_i} \sum_{h=1}^{m_i} \ell_i^h(x_i; \xi_i^h)$ (`finiteSumLocalCost`),
   and consensus subspace $C = \{\mathbf{x} \mid \forall i, j, x_i = x_j\}$ (`consensusSubspace`).
2. **Orthogonal Projection onto the Consensus Subspace**:
   Using `Matrix.consensusEmbed` and `Matrix.consensusCoord`, we define $\mathrm{proj}_C$
   (`projConsensus`), prove that
   $(\mathrm{proj}_C(\mathbf{x}))_i = \frac{1}{|V|} \sum_{j \in V} x_j$
   coincides with the exact average computed by Algorithm 2 (`distributedFterc` / `ftercRatio`),
   establish its $\arg\min_{\mathbf{y} \in C} \|\mathbf{x} - \mathbf{y}\|$ characterization
   (Section II, line 237), and prove that $\mathrm{proj}_C$ is $1$-Lipschitz continuous
   (Appendix A, line 831).
3. **Operational Assumptions 1–4 and Smoothness/Strong-Convexity Aggregation (Assumption 2)**:
   We prove the claim of Assumption 2 that if each local cost $f_i$ is
   $L_i$-smooth (`TauCeti.HasLipschitzGrad (L_loc i) (f i) (g i)`) and $\mu_i$-strongly convex
   (`StrongConvexOn Set.univ (μ_loc i) (f i)`), then the global cost $F$ is $L$-smooth with
   $L \le \sum_{i \in V} L_i$ and $\mu$-strongly convex with $\mu \ge \min_{i \in V} \mu_i$, and any
   consensus minimizer $\mathbf{x}^* \in C$ is unique and satisfies the fixed-point equation
   $\mathbf{x}^* = \mathrm{proj}_C(\mathbf{x}^* - \lambda \nabla F(\mathbf{x}^*))$.
4. **Algorithm 1 (DLAS-R-FTC) and Section VI Linear Regression**:
   We formalize the Algorithm 1 update steps (`localStochGradStep`, `localLipschitzEst`,
   `filteredLipschitzEst`, `localAdaptiveStepsize`, `coordinatedStepsize`, `dlasStateStep`,
   `stepsizeRatio`) and the Section VI quadratic linear-regression local cost
   (`linearRegressionLocalCost`, Equation (15)) and normalized error metric
   (`simulationNormalizedError`, Equation (16)).

## Main declarations

- `Papers.«arxiv-2508.05887».globalCost`,
  `Papers.«arxiv-2508.05887».globalGrad`,
  `Papers.«arxiv-2508.05887».finiteSumLocalCost`,
  `Papers.«arxiv-2508.05887».consensusSubspace`,
  `Papers.«arxiv-2508.05887».constConsensusVec`,
  `Papers.«arxiv-2508.05887».projConsensus`
- `Papers.«arxiv-2508.05887».projConsensus_apply`,
  `Papers.«arxiv-2508.05887».projConsensus_real_eq_distributedFterc`,
  `Papers.«arxiv-2508.05887».norm_sub_projConsensus_le`,
  `Papers.«arxiv-2508.05887».norm_projConsensus_sub_le`,
  `Papers.«arxiv-2508.05887».lipschitzWith_one_projConsensus`
- `Papers.«arxiv-2508.05887».hasLipschitzGrad_globalCost`,
  `Papers.«arxiv-2508.05887».strongConvexOn_globalCost`,
  `Papers.«arxiv-2508.05887».projConsensus_grad_eq_zero_of_isMinOn_consensusSubspace`,
  `Papers.«arxiv-2508.05887».projConsensus_gradStep_eq_self_of_isMinOn_consensusSubspace`,
  `Papers.«arxiv-2508.05887».eq_of_isMinOn_consensusSubspace`,
  `Papers.«arxiv-2508.05887».existsUnique_isMinOn_consensusSubspace`
- `Papers.«arxiv-2508.05887».localStochGradStep`,
  `Papers.«arxiv-2508.05887».localLipschitzEst`,
  `Papers.«arxiv-2508.05887».filteredLipschitzEst`,
  `Papers.«arxiv-2508.05887».localAdaptiveStepsize`,
  `Papers.«arxiv-2508.05887».coordinatedStepsize`,
  `Papers.«arxiv-2508.05887».dlasStateStep`,
  `Papers.«arxiv-2508.05887».stepsizeRatio`,
  `Papers.«arxiv-2508.05887».linearRegressionLocalCost`,
  `Papers.«arxiv-2508.05887».simulationNormalizedError`

## Source correspondence

- `main_old7_UPLOAD_Arxiv.tex` (`arXiv:2508.05887v1`):
  - Section II, line 237 and Section IV, Equations (8a)–(8b) (lines 463–469):
    `globalCost`, `globalGrad`, `consensusSubspace`, `projConsensus`,
    `norm_sub_projConsensus_le`, `norm_projConsensus_sub_le`.
  - Section IV, Equation (9) (lines 471–475): `finiteSumLocalCost`.
  - Section IV, Assumption 2 (lines 485–488, 507–508) and Appendix A line 814:
    `hasLipschitzGrad_globalCost`, `strongConvexOn_globalCost`,
    `projConsensus_gradStep_eq_self_of_isMinOn_consensusSubspace`,
    `eq_of_isMinOn_consensusSubspace`, `existsUnique_isMinOn_consensusSubspace`.
  - Section V.A, Algorithm 1 (Equation (10), lines 539–576): `localStochGradStep`,
    `localLipschitzEst`, `filteredLipschitzEst`, `localAdaptiveStepsize`, `coordinatedStepsize`,
    `dlasStateStep`, `stepsizeRatio`.
  - Section VI, Equations (15)–(16) (lines 694–720): `linearRegressionLocalCost`,
    `simulationNormalizedError`.
-/

@[expose] public section

namespace Papers.arxiv_2508_05887

open Finset Matrix Set TauCeti
open scoped InnerProductSpace NNReal

/-! ### 1. Global Cost, Finite-Sum Local Cost, Consensus Subspace, and Orthogonal Projection -/

section BasicDefinitions

variable {V E : Type*}

/-- **Equation (8a) Global Cost Function**:
$F(\mathbf{x}) \equiv \sum_{i \in V} f_i(x_i)$ on the concatenated state space
$\mathrm{PiLp}\ 2\ (\mathrm{fun}\ \_ : V \mapsto E)$. -/
def globalCost [Fintype V] (f : V → E → ℝ) (x : PiLp 2 fun _ : V ↦ E) : ℝ :=
  ∑ i : V, f i (x i)

/-- Definitional unfolding of `globalCost`. -/
lemma globalCost_def [Fintype V] (f : V → E → ℝ) (x : PiLp 2 fun _ : V ↦ E) :
    globalCost f x = ∑ i : V, f i (x i) := rfl

/-- Evaluation of `globalCost`. -/
@[simp, grind =] theorem globalCost_apply [Fintype V] (f : V → E → ℝ)
    (x : PiLp 2 fun _ : V ↦ E) :
    globalCost f x = ∑ i : V, f i (x i) := rfl

/-- Concatenated gradient field $\nabla F(\mathbf{x}) = (\nabla f_i(x_i))_{i \in V}$ on
$\mathrm{PiLp}\ 2\ (\mathrm{fun}\ \_ : V \mapsto E)$. -/
def globalGrad (g : V → E → E) (x : PiLp 2 fun _ : V ↦ E) : PiLp 2 fun _ : V ↦ E :=
  WithLp.toLp 2 fun i : V ↦ g i (x i)

/-- Definitional unfolding of `globalGrad`. -/
lemma globalGrad_def (g : V → E → E) (x : PiLp 2 fun _ : V ↦ E) :
    globalGrad g x = WithLp.toLp 2 fun i : V ↦ g i (x i) := rfl

/-- Evaluation of `globalGrad` at node `i`. -/
@[simp, grind =] theorem globalGrad_apply (g : V → E → E) (x : PiLp 2 fun _ : V ↦ E) (i : V) :
    globalGrad g x i = g i (x i) := rfl

/-- **Equation (9) Finite-Sum Local Cost Function**:
$f_i(x_i) = \frac{1}{m_i} \sum_{h=1}^{m_i} \ell_i^h(x_i; \xi_i^h)$. -/
noncomputable def finiteSumLocalCost {H : V → Type*} [∀ i, Fintype (H i)] {Ξ : Type*}
    (loss : ∀ i : V, H i → E → Ξ → ℝ) (ξ : ∀ i : V, H i → Ξ) (i : V) (x_i : E) : ℝ :=
  (Fintype.card (H i) : ℝ)⁻¹ * ∑ h : H i, loss i h x_i (ξ i h)

/-- Definitional unfolding of `finiteSumLocalCost`. -/
lemma finiteSumLocalCost_def {H : V → Type*} [∀ i, Fintype (H i)] {Ξ : Type*}
    (loss : ∀ i : V, H i → E → Ξ → ℝ) (ξ : ∀ i : V, H i → Ξ) (i : V) (x_i : E) :
    finiteSumLocalCost loss ξ i x_i =
      (Fintype.card (H i) : ℝ)⁻¹ * ∑ h : H i, loss i h x_i (ξ i h) := rfl

/-- Constant replicated state $\mathbf{1}_V \otimes z \in C$ with every node holding $z \in E$. -/
def constConsensusVec (V : Type*) {E : Type*} (z : E) : PiLp 2 fun _ : V ↦ E :=
  WithLp.toLp 2 fun _ : V ↦ z

/-- Definitional unfolding of `constConsensusVec`. -/
lemma constConsensusVec_def (V : Type*) (z : E) :
    constConsensusVec V z = WithLp.toLp 2 fun _ : V ↦ z := rfl

/-- Evaluation of `constConsensusVec` at node `i`. -/
@[simp, grind =] theorem constConsensusVec_apply (z : E) (i : V) :
    constConsensusVec V z i = z := rfl

end BasicDefinitions

section ConsensusSubspaceOnly

/-- **Equation (8b) Consensus Subspace**:
$C \equiv \{\mathbf{x} \in \mathrm{PiLp}\ 2\ (\mathrm{fun}\ \_ : V \mapsto E) \mid
\forall v_i, v_j \in V,\ x_i = x_j\}$. -/
def consensusSubspace (V E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (PiLp 2 fun _ : V ↦ E) where
  carrier := {x | ∀ i j : V, x i = x j}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy i j ↦ by simp [hx i j, hy i j]
  smul_mem' := fun c _ hx i j ↦ by simp [hx i j]

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership in `consensusSubspace V E`. -/
@[simp, grind =] theorem mem_consensusSubspace_iff (x : PiLp 2 fun _ : V ↦ E) :
    x ∈ consensusSubspace V E ↔ ∀ i j : V, x i = x j := Iff.rfl

/-- Every constant replicated state `constConsensusVec V z` lies in `consensusSubspace V E`. -/
theorem constConsensusVec_mem_consensusSubspace (z : E) :
    constConsensusVec V z ∈ consensusSubspace V E :=
  fun _ _ ↦ rfl

/-- On a nonempty vertex set $V$, a state $\mathbf{x}$ lies in `consensusSubspace V E` if and only
if $\mathbf{x} = \mathrm{constConsensusVec}\ V\ z$ for some $z \in E$. -/
theorem mem_consensusSubspace_iff_exists_const [Nonempty V] (x : PiLp 2 fun _ : V ↦ E) :
    x ∈ consensusSubspace V E ↔ ∃ z : E, x = constConsensusVec V z := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine ⟨fun hx ↦ ⟨x i₀, ?_⟩, fun ⟨z, hz⟩ ↦ hz ▸ constConsensusVec_mem_consensusSubspace z⟩
  ext i
  exact hx i i₀

end ConsensusSubspaceOnly

section ConsensusProjection

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Orthogonal Projection onto the Consensus Subspace ($\mathrm{proj}_C$, Section II line 237)**:
Defined as the composition $\mathrm{consensusEmbed} \circ \mathrm{consensusCoord} =
(r \otimes I_E)(r^\top \otimes I_E)$ on $\mathrm{PiLp}\ 2\ (\mathrm{fun}\ \_ : V \mapsto E)$. -/
noncomputable def projConsensus :
    (PiLp 2 fun _ : V ↦ E) →L[ℝ] (PiLp 2 fun _ : V ↦ E) :=
  (Matrix.consensusEmbed (ι := V) (E := E)).comp (Matrix.consensusCoord (ι := V) (E := E))

/-- Definitional unfolding of `projConsensus`. -/
lemma projConsensus_def :
    projConsensus (V := V) (E := E) =
      (Matrix.consensusEmbed (ι := V) (E := E)).comp
        (Matrix.consensusCoord (ι := V) (E := E)) := rfl

/-- At every node $v_i \in V$, $(\mathrm{proj}_C(\mathbf{x}))_i = \frac{1}{|V|} \sum_{j \in V} x_j$.
-/
@[simp, grind =] theorem projConsensus_apply (x : PiLp 2 fun _ : V ↦ E) (i : V) :
    projConsensus x i = (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x j := by
  simp only [projConsensus, ContinuousLinearMap.comp_apply, Matrix.consensusEmbed_apply,
    Matrix.consensusCoord_apply, Matrix.consensusUnitVec_apply, ← smul_sum, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- For scalar node states ($E = \mathbb{R}$), `projConsensus` coincides with the output
`distributedFterc` of Algorithm 2. -/
theorem projConsensus_real_eq_distributedFterc (x : PiLp 2 fun _ : V ↦ ℝ) (i : V) :
    projConsensus x i = distributedFterc (fun j ↦ x j) i := by
  rw [projConsensus_apply, distributedFterc_apply, smul_eq_mul, inv_mul_eq_div]

/-- Every projected state $\mathrm{proj}_C(\mathbf{x})$ lies in the consensus subspace $C$. -/
theorem projConsensus_mem_consensusSubspace (x : PiLp 2 fun _ : V ↦ E) :
    projConsensus x ∈ consensusSubspace V E := by
  intro i j
  simp

/-- `projConsensus` fixes every constant consensus vector on a nonempty network $V$. -/
@[simp] theorem projConsensus_constConsensusVec [Nonempty V] (z : E) :
    projConsensus (constConsensusVec V z) = constConsensusVec V z := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i
  rw [projConsensus_apply]
  simp only [constConsensusVec_apply, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- `projConsensus` fixes every vector $\mathbf{y} \in C$ on a nonempty network $V$. -/
theorem projConsensus_eq_self_of_mem [Nonempty V] {y : PiLp 2 fun _ : V ↦ E}
    (hy : y ∈ consensusSubspace V E) :
    projConsensus y = y := by
  obtain ⟨z, rfl⟩ := (mem_consensusSubspace_iff_exists_const y).mp hy
  exact projConsensus_constConsensusVec z

/-- `projConsensus` is idempotent on a nonempty network $V$. -/
@[simp] theorem projConsensus_idem [Nonempty V] (x : PiLp 2 fun _ : V ↦ E) :
    projConsensus (projConsensus x) = projConsensus x :=
  projConsensus_eq_self_of_mem (projConsensus_mem_consensusSubspace x)

/-- The residual $\mathbf{x} - \mathrm{proj}_C(\mathbf{x})$ is orthogonal to every vector
$\mathbf{y} \in C$. -/
theorem inner_sub_projConsensus_eq_zero [Nonempty V] (x : PiLp 2 fun _ : V ↦ E)
    {y : PiLp 2 fun _ : V ↦ E} (hy : y ∈ consensusSubspace V E) :
    ⟪x - projConsensus x, y⟫_ℝ = 0 := by
  have hsymm : ⟪projConsensus x, y⟫_ℝ = ⟪x, projConsensus y⟫_ℝ := by
    simp only [projConsensus, ContinuousLinearMap.comp_apply, Matrix.inner_consensusEmbed_left,
      Matrix.inner_consensusEmbed_right]
  rw [inner_sub_left, hsymm, projConsensus_eq_self_of_mem hy, sub_self]

/-- Pythagorean decomposition $\|\mathbf{x} - \mathbf{y}\|^2 =
\|\mathbf{x} - \mathrm{proj}_C(\mathbf{x})\|^2 + \|\mathrm{proj}_C(\mathbf{x}) - \mathbf{y}\|^2$
for all $\mathbf{y} \in C$. -/
theorem norm_sub_sq_eq_norm_sub_projConsensus_add [Nonempty V] (x : PiLp 2 fun _ : V ↦ E)
    {y : PiLp 2 fun _ : V ↦ E} (hy : y ∈ consensusSubspace V E) :
    ‖x - y‖ ^ 2 = ‖x - projConsensus x‖ ^ 2 + ‖projConsensus x - y‖ ^ 2 := by
  have hsplit : x - y = (x - projConsensus x) + (projConsensus x - y) := by abel
  have horth : ⟪x - projConsensus x, projConsensus x - y⟫_ℝ = 0 :=
    inner_sub_projConsensus_eq_zero x
      (Submodule.sub_mem (consensusSubspace V E) (projConsensus_mem_consensusSubspace x) hy)
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- **Section II Line 237 Closest-Point Characterization of $\mathrm{proj}_C$**:
For any $\mathbf{x}$ and any $\mathbf{y} \in C$,
$\|\mathbf{x} - \mathrm{proj}_C(\mathbf{x})\| \le \|\mathbf{x} - \mathbf{y}\|$. -/
theorem norm_sub_projConsensus_le [Nonempty V] (x : PiLp 2 fun _ : V ↦ E)
    {y : PiLp 2 fun _ : V ↦ E} (hy : y ∈ consensusSubspace V E) :
    ‖x - projConsensus x‖ ≤ ‖x - y‖ := by
  have hsq : ‖x - projConsensus x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_eq_norm_sub_projConsensus_add x hy]
    linarith [sq_nonneg ‖projConsensus x - y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Uniqueness in Section II Line 237**
($\arg\min_{\mathbf{y} \in C} \|\mathbf{x} - \mathbf{y}\|$):
For $\mathbf{y} \in C$,
$\|\mathbf{x} - \mathbf{y}\| = \|\mathbf{x} - \mathrm{proj}_C(\mathbf{x})\|$
if and only if $\mathbf{y} = \mathrm{proj}_C(\mathbf{x})$. -/
theorem norm_sub_eq_norm_sub_projConsensus_iff [Nonempty V] (x : PiLp 2 fun _ : V ↦ E)
    {y : PiLp 2 fun _ : V ↦ E} (hy : y ∈ consensusSubspace V E) :
    ‖x - y‖ = ‖x - projConsensus x‖ ↔ y = projConsensus x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := norm_sub_sq_eq_norm_sub_projConsensus_add x hy
  rw [h] at hsq
  have hzero : ‖projConsensus x - y‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm

/-- Operator norm contraction $\|\mathrm{proj}_C(\mathbf{x})\| \le \|\mathbf{x}\|$. -/
theorem norm_projConsensus_le (x : PiLp 2 fun _ : V ↦ E) :
    ‖projConsensus x‖ ≤ ‖x‖ := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have h0 : projConsensus x = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact norm_nonneg x
  | inr _ =>
    rw [projConsensus, ContinuousLinearMap.comp_apply, Matrix.norm_consensusEmbed]
    exact Matrix.norm_consensusCoord_le x

/-- **Appendix A Line 831 ($1$-Lipschitz Continuity / Nonexpansiveness of $\mathrm{proj}_C$)**:
$\|\mathrm{proj}_C(\mathbf{x}) - \mathrm{proj}_C(\mathbf{y})\| \le \|\mathbf{x} - \mathbf{y}\|$. -/
theorem norm_projConsensus_sub_le (x y : PiLp 2 fun _ : V ↦ E) :
    ‖projConsensus x - projConsensus y‖ ≤ ‖x - y‖ := by
  rw [← map_sub]
  exact norm_projConsensus_le (x - y)

/-- `projConsensus` is $1$-Lipschitz (`LipschitzWith 1 projConsensus`, citing
Bauschke & Combettes Proposition 4.16 in Appendix A line 831). -/
theorem lipschitzWith_one_projConsensus :
    LipschitzWith 1 (projConsensus (V := V) (E := E)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm] using norm_projConsensus_sub_le x y

end ConsensusProjection

/-! ### 2. Operational Assumptions and Global Smoothness/Strong-Convexity (Assumption 2) -/

section OperationalAssumptions

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of the global cost $F(\mathbf{x}) = \sum_{i \in V} f_i(x_i)$ on
$\mathrm{PiLp}\ 2\ (\mathrm{fun}\ \_ : V \mapsto E)$. -/
theorem hasFDerivAt_globalCost {f : V → E → ℝ} {g : V → E → E}
    (hd : ∀ i : V, ∀ z : E, HasFDerivAt (f i) (innerSL ℝ (g i z)) z)
    (x : PiLp 2 fun _ : V ↦ E) :
    HasFDerivAt (globalCost f) (innerSL ℝ (globalGrad g x)) x := by
  classical
  have hsum : ∀ s : Finset V,
      HasFDerivAt (fun y : PiLp 2 fun _ : V ↦ E ↦ ∑ i ∈ s, f i (y i))
        (∑ i ∈ s, (innerSL ℝ (g i (x i))).comp (PiLp.proj 2 (fun _ : V ↦ E) i)) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using hasFDerivAt_const (0 : ℝ) x
    | @insert i s hi ih =>
      simp_rw [sum_insert hi]
      exact ((hd i (x i)).comp x (PiLp.proj 2 (fun _ : V ↦ E) i).hasFDerivAt).add ih
  refine (hsum univ).congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, globalGrad]

/-- **First Consequence of Assumption 2 (lines 485–488)**:
If each node's local cost $f_i$ has $L_i$-Lipschitz gradient $g_i$, then the global cost
$F = \mathrm{globalCost}\ f$ has $L$-Lipschitz gradient $\nabla F = \mathrm{globalGrad}\ g$ for
any $L \ge \max_{i \in V} L_i$, and in particular for $L = \sum_{i \in V} L_i$. -/
theorem hasLipschitzGrad_globalCost_of_le {f : V → E → ℝ} {g : V → E → E} {L_loc : V → ℝ}
    {L : ℝ} (hL0 : 0 ≤ L) (hsmooth : ∀ i : V, HasLipschitzGrad (L_loc i) (f i) (g i))
    (hL : ∀ i : V, L_loc i ≤ L) :
    HasLipschitzGrad L (globalCost f) (globalGrad g) := by
  refine ⟨hL0, hasFDerivAt_globalCost (fun i ↦ (hsmooth i).hasFDerivAt), fun x y ↦ ?_⟩
  have hsq : ‖globalGrad g x - globalGrad g y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hli : ‖g i (x i) - g i (y i)‖ ≤ L * ‖x i - y i‖ :=
      ((hsmooth i).lipschitz (x i) (y i)).trans
        (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
    simpa [globalGrad, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hli 2
  exact le_of_sq_le_sq hsq (mul_nonneg hL0 (norm_nonneg _))

/-- **Assumption 2 Smoothness Bound (line 487)**:
If each local cost $f_i$ is $L_i$-smooth, then $F$ is $(\sum_{i \in V} L_i)$-smooth
($L \le \sum_{i \in V} L_i$). -/
theorem hasLipschitzGrad_globalCost {f : V → E → ℝ} {g : V → E → E} {L_loc : V → ℝ}
    (hsmooth : ∀ i : V, HasLipschitzGrad (L_loc i) (f i) (g i)) :
    HasLipschitzGrad (∑ i : V, L_loc i) (globalCost f) (globalGrad g) :=
  hasLipschitzGrad_globalCost_of_le
    (sum_nonneg fun i _ ↦ (hsmooth i).nonneg) hsmooth
    (fun i ↦ single_le_sum (fun j _ ↦ (hsmooth j).nonneg) (mem_univ i))

/-- **Second Consequence of Assumption 2 (lines 485–488)**:
If each local cost $f_i$ is $\mu_i$-strongly convex and $\mu \le \mu_i$ for all $i \in V$, then the
global cost $F = \mathrm{globalCost}\ f$ is $\mu$-strongly convex on
$\mathrm{PiLp}\ 2\ (\mathrm{fun}\ \_ : V \mapsto E)$. -/
theorem strongConvexOn_globalCost_of_le {f : V → E → ℝ} {μ_loc : V → ℝ} {μ : ℝ}
    (hsc : ∀ i : V, StrongConvexOn univ (μ_loc i) (f i)) (hμ : ∀ i : V, μ ≤ μ_loc i) :
    StrongConvexOn univ μ (globalCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [globalCost_apply, smul_eq_mul]
  have hnorm : a * b * (μ / 2 * ‖x - y‖ ^ 2) =
      ∑ i : V, a * b * (μ / 2 * ‖x i - y i‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply]
  rw [mul_sum, mul_sum, ← sum_add_distrib, hnorm, ← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hi := (hsc i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
  simp only [smul_eq_mul] at hi
  have hμi : a * b * (μ / 2 * ‖x i - y i‖ ^ 2) ≤ a * b * (μ_loc i / 2 * ‖x i - y i‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hb)
    exact mul_le_mul_of_nonneg_right (by linarith [hμ i]) (sq_nonneg _)
  exact hi.trans (by linarith)

/-- **Assumption 2 Strong Convexity Bound (line 488)**:
On a nonempty network $V$, if each local cost $f_i$ is $\mu_i$-strongly convex, then $F$ is
$(\min_{i \in V} \mu_i)$-strongly convex ($\mu = \inf'_{i \in V} \mu_i \ge \min_{i \in V} \mu_i$).
-/
theorem strongConvexOn_globalCost [Nonempty V] {f : V → E → ℝ} {μ_loc : V → ℝ}
    (hsc : ∀ i : V, StrongConvexOn univ (μ_loc i) (f i)) :
    StrongConvexOn univ (univ.inf' univ_nonempty μ_loc) (globalCost f) :=
  strongConvexOn_globalCost_of_le hsc (fun i ↦ inf'_le μ_loc (mem_univ i))

/-- First-order stationarity on the consensus subspace $C$: if $F$ is $L$-smooth with gradient
$G$ (`HasLipschitzGrad L F G`) and $\mathbf{x}^* \in C$ minimizes $F$ on $C$, then
$\mathrm{proj}_C(G(\mathbf{x}^*)) = 0$. -/
theorem projConsensus_grad_eq_zero_of_isMinOn_consensusSubspace [Nonempty V]
    {F : (PiLp 2 fun _ : V ↦ E) → ℝ} {G : (PiLp 2 fun _ : V ↦ E) → (PiLp 2 fun _ : V ↦ E)}
    {L : ℝ} (hsmooth : HasLipschitzGrad L F G)
    {xStar : PiLp 2 fun _ : V ↦ E} (hxStar : xStar ∈ consensusSubspace V E)
    (hmin : IsMinOn F (consensusSubspace V E) xStar) :
    projConsensus (G xStar) = 0 := by
  let d : PiLp 2 fun _ : V ↦ E := projConsensus (G xStar)
  have hd_mem : d ∈ consensusSubspace V E := projConsensus_mem_consensusSubspace _
  have hL0 : 0 ≤ L := hsmooth.nonneg
  let t : ℝ := (L + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  let y : PiLp 2 fun _ : V ↦ E := xStar - t • d
  have hy_mem : y ∈ consensusSubspace V E :=
    Submodule.sub_mem _ hxStar (Submodule.smul_mem _ t hd_mem)
  have hmin_y : F xStar ≤ F y := hmin hy_mem
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq xStar y
  have hsub : y - xStar = -(t • d) := sub_sub_cancel_left xStar (t • d)
  have horth : ⟪G xStar, d⟫_ℝ = ‖d‖ ^ 2 := by
    have h0 := inner_sub_projConsensus_eq_zero (G xStar) hd_mem
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [h0, real_inner_self_eq_norm_sq]
  have hinn : ⟪G xStar, y - xStar⟫_ℝ = -t * ‖d‖ ^ 2 := by
    rw [hsub, inner_neg_right, real_inner_smul_right, horth]
    ring
  have hnorm : ‖y - xStar‖ ^ 2 = t ^ 2 * ‖d‖ ^ 2 := by
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
  rw [hinn, hnorm] at hdesc
  have hcoeff : t - L / 2 * t ^ 2 = t ^ 2 * (L / 2 + 1) := by
    have hne : L + 1 ≠ 0 := by linarith
    dsimp [t]
    field_simp
    ring
  have hpos_coeff : 0 < t ^ 2 * (L / 2 + 1) := by positivity
  have hnonpos : (t ^ 2 * (L / 2 + 1)) * ‖d‖ ^ 2 ≤ 0 := by
    rw [← hcoeff]
    linarith
  have hsq_zero : ‖d‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hnonpos hpos_coeff) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- **Appendix A Line 814 Fixed-Point Identity**:
If $F$ is $L$-smooth with gradient $G$ (`HasLipschitzGrad L F G`) and $\mathbf{x}^* \in C$
minimizes $F$ on $C$, then for every stepsize $\lambda \in \mathbb{R}$,
$\mathbf{x}^* = \mathrm{proj}_C(\mathbf{x}^* - \lambda G(\mathbf{x}^*))$. -/
theorem projConsensus_gradStep_eq_self_of_isMinOn_consensusSubspace [Nonempty V]
    {F : (PiLp 2 fun _ : V ↦ E) → ℝ} {G : (PiLp 2 fun _ : V ↦ E) → (PiLp 2 fun _ : V ↦ E)}
    {L : ℝ} (hsmooth : HasLipschitzGrad L F G)
    {xStar : PiLp 2 fun _ : V ↦ E} (hxStar : xStar ∈ consensusSubspace V E)
    (hmin : IsMinOn F (consensusSubspace V E) xStar) (lam : ℝ) :
    projConsensus (xStar - lam • G xStar) = xStar := by
  rw [map_sub, map_smul, projConsensus_eq_self_of_mem hxStar,
    projConsensus_grad_eq_zero_of_isMinOn_consensusSubspace hsmooth hxStar hmin,
    smul_zero, sub_zero]

/-- **Section IV Line 508 Uniqueness of the Consensus Minimizer**:
If $F$ is $\mu$-strongly convex with $\mu > 0$, then the minimizer $\mathbf{x}^* \in C$ of $F$ on
$C$ is unique. -/
theorem eq_of_isMinOn_consensusSubspace {F : (PiLp 2 fun _ : V ↦ E) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hsc : StrongConvexOn univ μ F)
    {xStar yStar : PiLp 2 fun _ : V ↦ E}
    (hx : xStar ∈ consensusSubspace V E) (hy : yStar ∈ consensusSubspace V E)
    (hmin_x : IsMinOn F (consensusSubspace V E) xStar)
    (hmin_y : IsMinOn F (consensusSubspace V E) yStar) :
    xStar = yStar := by
  have hmid_mem : (2⁻¹ : ℝ) • xStar + (2⁻¹ : ℝ) • yStar ∈ consensusSubspace V E :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
  have hmid_ge_x : F xStar ≤ F ((2⁻¹ : ℝ) • xStar + (2⁻¹ : ℝ) • yStar) := hmin_x hmid_mem
  have hfx_eq_fy : F xStar = F yStar := le_antisymm (hmin_x hy) (hmin_y hx)
  have hconv := hsc.2 (mem_univ xStar) (mem_univ yStar) (by positivity) (by positivity)
    (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
  simp only [smul_eq_mul, ← hfx_eq_fy] at hconv
  have hsq_nonpos : ‖xStar - yStar‖ ^ 2 ≤ 0 := by nlinarith
  have hsq_zero : ‖xStar - yStar‖ ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- **Section IV Lines 507–508 Existence and Uniqueness of the Consensus Minimizer**:
On a finite-dimensional real inner product space $E$ (in particular $\mathbb{R}^n$), if $F$ is
$\mu$-strongly convex ($\mu > 0$) and $L$-smooth with gradient $G$, then $F$ admits a unique
global minimizer $\mathbf{x}^* \in C$ on the consensus subspace $C$. -/
theorem existsUnique_isMinOn_consensusSubspace [FiniteDimensional ℝ E]
    {F : (PiLp 2 fun _ : V ↦ E) → ℝ} {G : (PiLp 2 fun _ : V ↦ E) → (PiLp 2 fun _ : V ↦ E)}
    {L μ : ℝ} (hμ : 0 < μ) (hsc : StrongConvexOn univ μ F)
    (hsmooth : HasLipschitzGrad L F G) :
    ∃! xStar : PiLp 2 fun _ : V ↦ E,
      xStar ∈ consensusSubspace V E ∧ IsMinOn F (consensusSubspace V E) xStar := by
  have hquad : ∀ x : PiLp 2 fun _ : V ↦ E,
      F 0 + ⟪G 0, x⟫_ℝ + μ / 2 * ‖x‖ ^ 2 ≤ F x := by
    intro x
    have hcont_t : Filter.Tendsto (fun t : ℝ ↦ (F (t • x) - F 0) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪G 0, x⟫_ℝ) := by
      have hcomp : HasDerivAt (fun t : ℝ ↦ F (t • x)) ⟪G 0, x⟫_ℝ 0 := by
        have h1 : HasFDerivAt F (innerSL ℝ (G 0)) ((0 : ℝ) • x) := by
          simpa using hsmooth.hasFDerivAt 0
        have h2 : HasFDerivAt (fun t : ℝ ↦ t • x)
            (ContinuousLinearMap.toSpanSingleton ℝ x) (0 : ℝ) :=
          (ContinuousLinearMap.toSpanSingleton ℝ x).hasFDerivAt
        have h3 := (h1.comp (0 : ℝ) h2).hasDerivAt
        simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using h3
      have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
      refine (hslope.mono_left (nhdsWithin_mono 0 (fun t ht ↦ ne_of_gt ht))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
    have hupper : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (F (t • x) - F 0) / t ≤ F x - F 0 - (1 - t) * (μ / 2 * ‖x‖ ^ 2) := by
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo] with t ht
      have hconv := hsc.2 (mem_univ (0 : PiLp 2 fun _ : V ↦ E)) (mem_univ x)
        (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
      simp only [smul_zero, zero_add, zero_sub, norm_neg, smul_eq_mul] at hconv
      rw [div_le_iff₀ ht.1]
      linarith
    have hlim_rhs : Filter.Tendsto (fun t : ℝ ↦ F x - F 0 - (1 - t) * (μ / 2 * ‖x‖ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (F x - F 0 - μ / 2 * ‖x‖ ^ 2)) := by
      have hc : Continuous fun t : ℝ ↦ F x - F 0 - (1 - t) * (μ / 2 * ‖x‖ ^ 2) := by
        fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hle' := le_of_tendsto_of_tendsto hcont_t hlim_rhs hupper
    linarith
  let R : ℝ := 2 * ‖G 0‖ / μ + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (PiLp 2 fun _ : V ↦ E) :=
    (consensusSubspace V E : Set (PiLp 2 fun _ : V ↦ E)) ∩ Metric.closedBall 0 R
  have hK_closed : IsClosed K :=
    (Submodule.isClosed_of_finiteDimensional (consensusSubspace V E)).inter
      Metric.isClosed_closedBall
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : PiLp 2 fun _ : V ↦ E) R).of_isClosed_subset hK_closed
      Set.inter_subset_right
  have h0K : (0 : PiLp 2 fun _ : V ↦ E) ∈ K :=
    ⟨Submodule.zero_mem _, Metric.mem_closedBall_self hR_pos.le⟩
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hsmooth.hasFDerivAt x).continuousAt
  obtain ⟨xStar, hxStarK, hminK⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩ hF_cont.continuousOn
  have hmin_all : IsMinOn F (consensusSubspace V E) xStar := by
    rw [isMinOn_iff]
    intro y hy
    by_cases hyR : ‖y‖ ≤ R
    · exact hminK ⟨hy, by simpa [Metric.mem_closedBall, dist_zero_right] using hyR⟩
    · have hy_gt : R < ‖y‖ := not_le.mp hyR
      have h0le : F xStar ≤ F 0 := hminK h0K
      have hq := hquad y
      have hcs : -(‖G 0‖ * ‖y‖) ≤ ⟪G 0, y⟫_ℝ := by
        have h := neg_le_of_abs_le (abs_real_inner_le_norm (G 0) y)
        linarith
      have hmul : ‖G 0‖ < μ / 2 * ‖y‖ := by
        have h1 : 2 * ‖G 0‖ / μ < ‖y‖ := by linarith
        have h2 : 2 * ‖G 0‖ < ‖y‖ * μ := (div_lt_iff₀ hμ).mp h1
        linarith
      have hsq_gt : ‖G 0‖ * ‖y‖ < μ / 2 * ‖y‖ ^ 2 := by
        have hy_pos : 0 < ‖y‖ := hR_pos.trans hy_gt
        have hprod := mul_lt_mul_of_pos_right hmul hy_pos
        linarith
      linarith
  exact ⟨xStar, ⟨hxStarK.1, hmin_all⟩, fun y ⟨hy_mem, hy_min⟩ ↦
    eq_of_isMinOn_consensusSubspace hμ hsc hy_mem hxStarK.1 hy_min hmin_all⟩

end OperationalAssumptions

/-! ### 3. Algorithm 1 (DLAS-R-FTC) Updates and Section VI Linear Regression -/

section Algorithm1AndSimulation

/-- **Equation (10) Local Stochastic Gradient Update (lines 549, 565)**:
$x_i^{[k + 1/2]} = x_i^{[k]} - \lambda_i^{[k]} \hat{\nabla} f_i(x_i^{[k]})$. -/
def localStochGradStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x_i : E) (lam_i : ℝ) (gHat_i : E) : E :=
  x_i - lam_i • gHat_i

/-- Definitional unfolding of `localStochGradStep`. -/
lemma localStochGradStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x_i : E) (lam_i : ℝ) (gHat_i : E) :
    localStochGradStep x_i lam_i gHat_i = x_i - lam_i • gHat_i := rfl

/-- **Algorithm 1 Step 8 Local Lipschitz Estimate (line 557)**:
$L_i^{[k]} = \frac{\|\hat{\nabla} f_i(x_i^{[k]}) - \hat{\nabla} f_i(x_i^{[k-1]})\|}{\|x_i^{[k]} -
x_i^{[k-1]}\|}$. -/
noncomputable def localLipschitzEst {E : Type*} [NormedAddCommGroup E]
    (x_curr x_prev gHat_curr gHat_prev : E) : ℝ :=
  ‖gHat_curr - gHat_prev‖ / ‖x_curr - x_prev‖

/-- Definitional unfolding of `localLipschitzEst`. -/
lemma localLipschitzEst_def {E : Type*} [NormedAddCommGroup E]
    (x_curr x_prev gHat_curr gHat_prev : E) :
    localLipschitzEst x_curr x_prev gHat_curr gHat_prev =
      ‖gHat_curr - gHat_prev‖ / ‖x_curr - x_prev‖ := rfl

/-- **Algorithm 1 Step 9 Exponential Moving Average Lipschitz Filter (line 558)**:
$\widetilde{L}_i^{[k]} = (1 - \kappa) L_i^{[k]} + \kappa \widetilde{L}_i^{[k-1]}$. -/
def filteredLipschitzEst (κ L_est L_tilde_prev : ℝ) : ℝ :=
  (1 - κ) * L_est + κ * L_tilde_prev

/-- Definitional unfolding of `filteredLipschitzEst`. -/
lemma filteredLipschitzEst_def (κ L_est L_tilde_prev : ℝ) :
    filteredLipschitzEst κ L_est L_tilde_prev = (1 - κ) * L_est + κ * L_tilde_prev := rfl

/-- **Algorithm 1 Step 10 Local Adaptive Stepsize (line 559)**:
$\eta_i^{[k]} = \min\bigl(\sqrt{1 + \theta_i^{[k-1]}}\, \eta_i^{[k-1]},
\frac{\alpha}{\widetilde{L}_i^{[k]}}\bigr)$. -/
noncomputable def localAdaptiveStepsize (α θ_prev η_prev L_tilde : ℝ) : ℝ :=
  min (Real.sqrt (1 + θ_prev) * η_prev) (α / L_tilde)

/-- Definitional unfolding of `localAdaptiveStepsize`. -/
lemma localAdaptiveStepsize_def (α θ_prev η_prev L_tilde : ℝ) :
    localAdaptiveStepsize α θ_prev η_prev L_tilde =
      min (Real.sqrt (1 + θ_prev) * η_prev) (α / L_tilde) := rfl

/-- **Algorithm 1 Step 11 Coordinated Stepsize via Algorithm 2 (line 561)**:
$\lambda_i^{[k]} = \mathrm{Algorithm\ 2}(\bm{\eta}^{[k]})_i =
\frac{1}{|V|} \sum_{j \in V} \eta_j^{[k]}$. -/
noncomputable def coordinatedStepsize {V : Type*} [Fintype V] (η : V → ℝ) (i : V) : ℝ :=
  distributedFterc η i

/-- Definitional unfolding of `coordinatedStepsize`. -/
lemma coordinatedStepsize_def {V : Type*} [Fintype V] (η : V → ℝ) (i : V) :
    coordinatedStepsize η i = distributedFterc η i := rfl

/-- **Remark 1 Elimination of Stepsize Heterogeneity (lines 619–623)**:
Every node $v_i \in V$ obtains the same coordinated stepsize
$\lambda_i^{[k]} = \lambda_j^{[k]} = \frac{1}{|V|} \sum_{l \in V} \eta_l^{[k]}$. -/
theorem coordinatedStepsize_eq {V : Type*} [Fintype V] (η : V → ℝ) (i j : V) :
    coordinatedStepsize η i = coordinatedStepsize η j := rfl

/-- If every node's local adaptive stepsize $\eta_i^{[k]}$ is positive on a nonempty network $V$,
then the coordinated stepsize $\lambda_i^{[k]}$ is strictly positive. -/
theorem coordinatedStepsize_pos {V : Type*} [Fintype V] [Nonempty V] {η : V → ℝ}
    (hη : ∀ j : V, 0 < η j) (i : V) :
    0 < coordinatedStepsize η i := by
  rw [coordinatedStepsize, distributedFterc_apply]
  exact div_pos (sum_pos (fun j _ ↦ hη j) univ_nonempty) (Nat.cast_pos.mpr Fintype.card_pos)

/-- **Algorithm 1 Steps 12–13 Full One-Step State Update (lines 549–552, 565–569)**:
$\mathbf{x}^{[k+1]} =
\mathrm{proj}_C(\mathbf{x}^{[k]} - \lambda^{[k]} \hat{\nabla} F(\mathbf{x}^{[k]}))$. -/
noncomputable def dlasStateStep {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : V ↦ E) (lam_step : ℝ)
    (gHat : PiLp 2 fun _ : V ↦ E) : PiLp 2 fun _ : V ↦ E :=
  projConsensus (x - lam_step • gHat)

/-- Definitional unfolding of `dlasStateStep`. -/
lemma dlasStateStep_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : V ↦ E) (lam_step : ℝ)
    (gHat : PiLp 2 fun _ : V ↦ E) :
    dlasStateStep x lam_step gHat = projConsensus (x - lam_step • gHat) := rfl

/-- **Algorithm 1 Step 14 Local Stepsize Ratio Update (line 571)**:
$\theta_i^{[k]} = \frac{\eta_i^{[k]}}{\eta_i^{[k-1]}}$. -/
noncomputable def stepsizeRatio (η_curr η_prev : ℝ) : ℝ :=
  η_curr / η_prev

/-- Definitional unfolding of `stepsizeRatio`. -/
lemma stepsizeRatio_def (η_curr η_prev : ℝ) :
    stepsizeRatio η_curr η_prev = η_curr / η_prev := rfl

/-- **Equation (15) Linear Regression Local Cost Function**:
$f_i(x_i) = \frac{1}{m_i} \sum_{h=1}^{m_i} \|x_i - \xi_i^h\|^2$. -/
noncomputable def linearRegressionLocalCost {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (ξ_i : Fin m → E) (x_i : E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ h : Fin m, ‖x_i - ξ_i h‖ ^ 2

/-- Definitional unfolding of `linearRegressionLocalCost`. -/
lemma linearRegressionLocalCost_def {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (ξ_i : Fin m → E) (x_i : E) :
    linearRegressionLocalCost ξ_i x_i = (m : ℝ)⁻¹ * ∑ h : Fin m, ‖x_i - ξ_i h‖ ^ 2 := rfl

/-- **Equation (16) Normalized Simulation Error**:
$\varepsilon^{[k]} = \sqrt{\sum_{i \in V} \frac{(x_i^{[k]} - \vartheta)^2}{(x_i^{[0]} -
\vartheta)^2}}$. -/
noncomputable def simulationNormalizedError {V : Type*} [Fintype V]
    (x_k x_0 : V → ℝ) (ϑ : ℝ) : ℝ :=
  Real.sqrt (∑ i : V, (x_k i - ϑ) ^ 2 / (x_0 i - ϑ) ^ 2)

/-- Definitional unfolding of `simulationNormalizedError`. -/
lemma simulationNormalizedError_def {V : Type*} [Fintype V] (x_k x_0 : V → ℝ) (ϑ : ℝ) :
    simulationNormalizedError x_k x_0 ϑ =
      Real.sqrt (∑ i : V, (x_k i - ϑ) ^ 2 / (x_0 i - ϑ) ^ 2) := rfl

/-- The normalized simulation error $\varepsilon^{[k]}$ is non-negative and vanishes when
$x_i^{[k]} = \vartheta$ for all $v_i \in V$. -/
theorem simulationNormalizedError_nonneg_and_eq_zero_at_opt {V : Type*} [Fintype V]
    (x_k x_0 : V → ℝ) (ϑ : ℝ) :
    0 ≤ simulationNormalizedError x_k x_0 ϑ ∧
      simulationNormalizedError (fun _ : V ↦ ϑ) x_0 ϑ = 0 :=
  ⟨Real.sqrt_nonneg _, by simp [simulationNormalizedError]⟩

end Algorithm1AndSimulation

end Papers.arxiv_2508_05887
