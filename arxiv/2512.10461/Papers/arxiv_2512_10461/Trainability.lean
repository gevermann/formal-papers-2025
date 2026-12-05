module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Yao Zhang, Jiashen Ren, Qingchun
   Hou, "T-SKM-Net: Trainable Neural Network Framework for Linear Constraint Satisfaction via
   Sampling Kaczmarz-Motzkin Method", arXiv:2512.10461 (v1), https://arxiv.org/abs/2512.10461v1,
   DOI: https://doi.org/10.1609/aaai.v40i17.38459. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2512_10461.SKMProjection

/-!
# End-to-End Trainability of T-SKM-Net (Assumptions 1–5, Lemmas 1–3, Theorem 3, Corollary 1)

This module formalizes the end-to-end trainability analysis of the Sampling Kaczmarz–Motzkin
(SKM) layer in Section 4.3 and Appendix A.2 of `arXiv:2512.10461v1`:

1. **Parameterized SKM Setup and Regularity Assumptions**
   (`HasRowNonDegeneracy`, `HasBoundedDerivatives`, `HasUniformBounds`, `IsValidStepSize`,
   `HasOpenNonVanishingTieEvents`, `HasNonDegenerateTieEvents`, `RegularityConditions`): formalizes
   Assumptions 1–5 of Appendix A.2 (combined as Assumption 1 in Section 4.3).
2. **Lemma 1 (`paramSkmIter_fejer`, `norm_paramSkmIter_le_two_mul_of_mem_polyhedron`,
   `exists_bound_paramSkmIter_of_polyhedron_nonempty`)**: Fejér monotonicity and uniform boundedness
   of SKM iterates.
3. **Lemma 2 (`skmDirectionProj`, `skmDirectionJacobian`, `skmBJacobian`, `skmRowAJacobian`,
   `skmAJacobian`, `hasFDerivAt_skmActiveRowStep_param`, `opNorm_skmDirectionJacobian_le_one`,
   `opNorm_skmBJacobian_le`, `opNorm_skmAJacobian_le`)**: exact Fréchet derivatives and operator
   norm bounds for the active single-step SKM map with respect to $w$, $b$, and $A$.
4. **Lemma 3 (`volume_tieEventAt_eq_zero`, `volume_tieEventUnion_eq_zero`,
   `volume_allPathsExtendedTieEventUnion_eq_zero`)**: Lebesgue-nullness of tie and boundary events.
5. **Theorem 3 (`skm_trainability`, `skm_trainability_with_bound`)**: almost-everywhere
   differentiability of $\mathbb{E}_\omega[W_K(x, \omega)]$, finite gradient variance, and
   unbiasedness of pathwise automatic-differentiation gradients.
6. **Corollary 1 (`skm_composite_loss_unbiased_gradient`)**: unbiasedness and finite variance for
   composite loss functions $\mathcal{L}(W_K(f_\theta(x), \omega))$ with respect to upstream
   network parameters $\theta$.

## Main declarations

- `Papers.arxiv_2512_10461.paramSkmIter`: parameterized $k$-step SKM output $W_k(x, \omega)$.
- `Papers.arxiv_2512_10461.RegularityConditions`: combined regularity conditions
  (Assumptions 1–5, with repaired tie-locus non-degeneracy).
- `Papers.arxiv_2512_10461.norm_paramSkmIter_le_two_mul_of_mem_polyhedron`: Lemma 1.
- `Papers.arxiv_2512_10461.opNorm_skmDirectionJacobian_le_one`,
  `Papers.arxiv_2512_10461.opNorm_skmBJacobian_le`,
  `Papers.arxiv_2512_10461.opNorm_skmAJacobian_le`: Lemma 2.
- `Papers.arxiv_2512_10461.volume_tieEventAt_eq_zero`,
  `Papers.arxiv_2512_10461.volume_tieEventUnion_eq_zero`: Lemma 3.
- `Papers.arxiv_2512_10461.skm_trainability`,
  `Papers.arxiv_2512_10461.skm_trainability_with_bound`: Theorem 3.
- `Papers.arxiv_2512_10461.skm_composite_loss_unbiased_gradient`: Corollary 1.

## Source correspondence

- `paper.tex`:
  - Section 4.3, Assumption 1 (`\label{assump:regularity}`, lines 326–336):
    `RegularityConditions`.
  - Section 4.3, Theorem 3 (`\label{thm:trainability}`, lines 340–346): `skm_trainability`.
- `appendix/appendix.tex`:
  - Appendix A.2.1, Assumptions 1–5 (`\label{assump:nondeg}`–`\label{assump:tie}`, lines 231–254):
    `HasRowNonDegeneracy`, `HasBoundedDerivatives`, `HasUniformBounds`, `IsValidStepSize`,
    `HasOpenNonVanishingTieEvents`, `HasNonDegenerateTieEvents`.
  - Theorem 3 (`\label{thm:appendix-trainability}`, lines 256–266): `skm_trainability`,
    `skm_trainability_with_bound`.
  - Lemma 1 (`\label{lem:boundedness}`, lines 271–276): `paramSkmIter_fejer`,
    `norm_paramSkmIter_le_two_mul_of_mem_polyhedron`.
  - Lemma 2 (`\label{lem:jacobian}`, lines 278–292): `skmDirectionProj`,
    `skmDirectionJacobian`, `opNorm_skmDirectionJacobian_le_one`,
    `opNorm_skmDirectionJacobian_eq_one`, `skmBJacobian`, `opNorm_skmBJacobian_le`,
    `skmRowAJacobian`, `skmAJacobian`, `opNorm_skmAJacobian_le`,
    `hasFDerivAt_skmActiveRowStep_param`.
  - Lemma 3 (`\label{lem:tie}`, lines 294–307): `tieEventAt`, `tieEventUnion`,
    `volume_tieEventAt_eq_zero`, `volume_tieEventUnion_eq_zero`,
    `volume_allPathsExtendedTieEventUnion_eq_zero`.
  - Corollary 1 (lines 329–331): `skm_composite_loss_unbiased_gradient`.

## Formalization Notes

Assumption 5 in the source states only that tie and boundary functions do
not vanish identically on any nonempty open subset (`HasOpenNonVanishingTieEvents`), which does
not by itself rule out nowhere-dense closed zero sets of positive Lebesgue measure (for example,
fat-Cantor-type sets) and hence does not entail Lemma 3 or Theorem 3 without strengthening to
Lebesgue-null tie and boundary loci (`HasNonDegenerateTieEvents`, as holds for real-analytic or
regular-value constraints). See `README.md#formalization-notes` and
`Papers/arxiv_2512_10461/TrainabilityErrata.lean`.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory Topology
open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2512_10461

/-- Frobenius metric topology on `Matrix p m α`, aligned with
`Matrix.frobeniusSeminormedAddCommGroup` so Fréchet derivatives and `ContinuousLinearMap` operator
norms synthesize consistently. -/
@[instance_reducible]
noncomputable scoped instance (priority := 2000) frobeniusTopologicalSpace {p m α : Type*}
    [Fintype p] [Fintype m] [SeminormedAddCommGroup α] : TopologicalSpace (Matrix p m α) :=
  (Matrix.frobeniusSeminormedAddCommGroup
    (m := p) (n := m) (α := α)).toUniformSpace.toTopologicalSpace

open scoped Papers.arxiv_2512_10461

/-! ### Appendix A.2.1: Parameterized SKM Setup and Assumptions 1–5 -/

section SetupAndAssumptions

variable {n_in p m : Type*} [Fintype m] [LinearOrder p]

/-- Parameterized SKM output $W_k(x, \omega)$ after $k$ iterations starting from $w_0 = 0$ on the
parameterized inequality system $A(x) w \le b(x)$ (Appendix A.2.1, lines 221–229). -/
noncomputable def paramSkmIter
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (k : ℕ) (x : EuclideanSpace ℝ n_in) : EuclideanSpace ℝ m :=
  skmIter (A x) (b x) δ 0 ω k

/-- Definitional expansion of `paramSkmIter`. -/
theorem paramSkmIter_def
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (k : ℕ) (x : EuclideanSpace ℝ n_in) :
    paramSkmIter A b δ ω k x = skmIter (A x) (b x) δ 0 ω k := rfl

/-- Initial iterate $W_0(x, \omega) = 0$. -/
@[simp, grind =]
theorem paramSkmIter_zero
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (x : EuclideanSpace ℝ n_in) :
    paramSkmIter A b δ ω 0 x = 0 := rfl

/-- Single-step recurrence $W_{k+1}(x, \omega) = \mathrm{skmStep}(A(x), b(x), \delta, \omega(k),
W_k(x, \omega))$. -/
@[simp, grind =]
theorem paramSkmIter_succ
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (k : ℕ) (x : EuclideanSpace ℝ n_in) :
    paramSkmIter A b δ ω (k + 1) x =
      skmStep (A x) (b x) δ (ω k) (paramSkmIter A b δ ω k x) := rfl

omit [LinearOrder p] in
/-- **Assumption 1 (Non-degeneracy)** (`\label{assump:nondeg}`, Appendix A.2.1, lines 231–234):
there exists $c > 0$ such that $\|a_i(x)\| \ge c$ for all constraint indices $i$ and inputs $x$. -/
structure HasRowNonDegeneracy (A : EuclideanSpace ℝ n_in → Matrix p m ℝ) (c : ℝ) : Prop where
  /-- Lower bound constant is strictly positive. -/
  c_pos : 0 < c
  /-- Every row norm is uniformly bounded below by $c$. -/
  norm_rowVec_ge : ∀ (i : p) (x : EuclideanSpace ℝ n_in), c ≤ ‖rowVec (A x) i‖

end SetupAndAssumptions

section FintypeAssumptions

variable {n_in p m : Type*} [Fintype n_in] [Fintype p] [Fintype m] [LinearOrder p]

omit [LinearOrder p] in
/-- **Assumption 2 (Differentiability)** (`\label{assump:diff}`, Appendix A.2.1, lines 236–239):
$A(x)$ and $b(x)$ are Fréchet differentiable everywhere with uniformly bounded derivatives
$\|\nabla_x A(x)\| \le L_A$ and $\|\nabla_x b(x)\| \le L_b$. -/
structure HasBoundedDerivatives
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p) (L_A L_b : ℝ) : Prop where
  /-- Derivative bound constant for $A$ is strictly positive. -/
  L_A_pos : 0 < L_A
  /-- Derivative bound constant for $b$ is strictly positive. -/
  L_b_pos : 0 < L_b
  /-- $A$ is Fréchet differentiable at every $x$. -/
  differentiableAt_A : ∀ x : EuclideanSpace ℝ n_in, DifferentiableAt ℝ A x
  /-- Operator norm of $\nabla_x A(x)$ is at most $L_A$. -/
  norm_fderiv_A_le : ∀ x : EuclideanSpace ℝ n_in, ‖fderiv ℝ A x‖ ≤ L_A
  /-- $b$ is Fréchet differentiable at every $x$. -/
  differentiableAt_b : ∀ x : EuclideanSpace ℝ n_in, DifferentiableAt ℝ b x
  /-- Operator norm of $\nabla_x b(x)$ is at most $L_b$. -/
  norm_fderiv_b_le : ∀ x : EuclideanSpace ℝ n_in, ‖fderiv ℝ b x‖ ≤ L_b

omit [Fintype n_in] [LinearOrder p] in
/-- **Assumption 3 (Boundedness)** (`\label{assump:bound}`, Appendix A.2.1, lines 241–244):
there exists $M > 0$ such that $\|A(x)\| \le M$ and $\|b(x)\| \le M$ for all $x$. -/
structure HasUniformBounds
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p) (M : ℝ) : Prop where
  /-- Uniform norm bound is strictly positive. -/
  M_pos : 0 < M
  /-- Uniform bound on $A(x)$. -/
  norm_A_le : ∀ x : EuclideanSpace ℝ n_in, ‖A x‖ ≤ M
  /-- Uniform bound on $b(x)$. -/
  norm_b_le : ∀ x : EuclideanSpace ℝ n_in, ‖b x‖ ≤ M

omit [Fintype n_in] [Fintype p] [Fintype m] [LinearOrder p] in
/-- **Assumption 4 (Step Size)** (`\label{assump:step}`, Appendix A.2.1, lines 246–249):
the step size parameter satisfies $0 < \delta < 2$. -/
structure IsValidStepSize (δ : ℝ) : Prop where
  /-- Step size is strictly positive. -/
  delta_pos : 0 < δ
  /-- Step size is strictly less than $2$. -/
  delta_lt_two : δ < 2

/-- Tie event at iteration $k$ along sampling path $\omega$ (`\label{lem:tie}`, Appendix A.2,
line 297): inputs $x$ where two distinct constraints $i \ne j$ in $\mathcal{S}_k = \omega(k)$
attain identical residuals at $W_k(x, \omega)$. -/
def tieEventAt
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (k : ℕ) : Set (EuclideanSpace ℝ n_in) :=
  {x | ∃ i ∈ ω k, ∃ j ∈ ω k, i ≠ j ∧
    constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i =
      constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) j}

/-- Activation-boundary event at iteration $k$ along sampling path $\omega$ (Appendix A.2,
line 302): inputs $x$ where some sampled constraint $i \in \omega(k)$ satisfies
$a_i(x)^\top W_k(x, \omega) - b_i(x) = 0$. -/
def boundaryEventAt
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (k : ℕ) : Set (EuclideanSpace ℝ n_in) :=
  {x | ∃ i ∈ ω k, constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i = 0}

/-- Extended tie and activation-boundary event at step $k$: $T_k^{\mathrm{ext}}(\omega) =
T_k(\omega) \cup B_k(\omega)$. Off this set, every $\arg\max$ selection and active/inactive
branch at step $k$ is locally constant. -/
def extendedTieEventAt
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (k : ℕ) : Set (EuclideanSpace ℝ n_in) :=
  tieEventAt A b δ ω k ∪ boundaryEventAt A b δ ω k

/-- Union of tie events over steps $k < K$: $\bigcup_{k=0}^{K-1} T_k(\omega)$. -/
def tieEventUnion
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (K : ℕ) : Set (EuclideanSpace ℝ n_in) :=
  ⋃ k ∈ Finset.range K, tieEventAt A b δ ω k

/-- Union of extended tie and boundary events over steps $k < K$. -/
def extendedTieEventUnion
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ : ℝ) (ω : ℕ → Finset p) (K : ℕ) : Set (EuclideanSpace ℝ n_in) :=
  ⋃ k ∈ Finset.range K, extendedTieEventAt A b δ ω k

/-- **Literal Assumption 5 (Open Non-Vanishing of Tie Events)** (`\label{assump:tie}`, Appendix
A.2.1, lines 251–254): for any fixed sampling sequence $\omega$, step $k$, and distinct constraint
indices $i \neq j$, neither the tie residual difference
$(a_i(x) - a_j(x))^\top W_k(x, \omega) - (b_i(x) - b_j(x))$ nor the activation boundary
$a_i(x)^\top W_k(x, \omega) - b_i(x)$ vanishes identically on any nonempty open set. -/
structure HasOpenNonVanishingTieEvents
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p) (δ : ℝ) : Prop where
  /-- Pairwise residual differences do not vanish identically on any nonempty open set. -/
  not_identically_zero_tie :
    ∀ (ω : ℕ → Finset p) (k : ℕ) (i j : p), i ≠ j →
      ∀ U : Set (EuclideanSpace ℝ n_in), IsOpen U → U.Nonempty →
        ∃ x ∈ U, constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i ≠
          constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) j
  /-- Single-constraint residuals do not vanish identically on any nonempty open set. -/
  not_identically_zero_boundary :
    ∀ (ω : ℕ → Finset p) (k : ℕ) (i : p),
      ∀ U : Set (EuclideanSpace ℝ n_in), IsOpen U → U.Nonempty →
        ∃ x ∈ U, constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i ≠ 0

/-- **Assumption 5 (Repaired Non-degeneracy of Tie Events)** (`\label{assump:tie}`, Appendix A.2.1,
lines 251–254, and Lemma 3 proof, lines 301–304): strengthens `HasOpenNonVanishingTieEvents` by
requiring each pairwise tie and activation-boundary locus to have Lebesgue measure zero. -/
structure HasNonDegenerateTieEvents
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p) (δ : ℝ) : Prop
    extends HasOpenNonVanishingTieEvents A b δ where
  /-- Each pairwise tie hypersurface has Lebesgue measure zero. -/
  volume_tie_locus_eq_zero :
    ∀ (ω : ℕ → Finset p) (k : ℕ) (i j : p), i ≠ j →
      volume {x : EuclideanSpace ℝ n_in |
        constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i =
          constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) j} = 0
  /-- Each activation boundary hypersurface has Lebesgue measure zero. -/
  volume_boundary_locus_eq_zero :
    ∀ (ω : ℕ → Finset p) (k : ℕ) (i : p),
      volume {x : EuclideanSpace ℝ n_in |
        constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i = 0} = 0

/-- **Assumption 1 / Regularity Conditions** (`\label{assump:regularity}`, Section 4.3,
lines 326–336; combining Assumptions 1–5 of Appendix A.2.1). -/
structure RegularityConditions
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    (δ c L_A L_b M : ℝ) : Prop where
  /-- Assumption 1: uniform lower bound on row norms $\|a_i(x)\| \ge c > 0$. -/
  nondeg : HasRowNonDegeneracy A c
  /-- Assumption 2: differentiability and uniform gradient bounds $L_A, L_b > 0$. -/
  diff : HasBoundedDerivatives A b L_A L_b
  /-- Assumption 3: uniform norm bounds $\|A(x)\|, \|b(x)\| \le M$. -/
  bound : HasUniformBounds A b M
  /-- Assumption 4: valid SKM step size $0 < \delta < 2$. -/
  step : IsValidStepSize δ
  /-- Assumption 5: non-degeneracy of tie and activation-boundary events. -/
  tie : HasNonDegenerateTieEvents A b δ

end FintypeAssumptions

/-! ### Lemma 1: Fejér Monotonicity and Boundedness of Iteration Sequence -/

section Lemma1Boundedness

variable {n_in p m : Type*} [Fintype m] [LinearOrder p]

/-- **Lemma 1 (Fejér Monotonicity)** (`\label{lem:boundedness}`, Appendix A.2, lines 271–274):
for any feasible point $w^* \in \mathcal{C}(x) = \{w : A(x) w \le b(x)\}$ and any nonempty sampled
set $\mathcal{S}_k = \omega(k)$,
$$\|w_{k+1} - w^*\|^2 \le \|w_k - w^*\|^2 - \delta(2 - \delta)
  \frac{(r_{i^*}^+)^2}{\|a_{i^*}\|^2}.$$ -/
theorem paramSkmIter_fejer
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    {δ : ℝ} (hδ : 0 ≤ δ) (ω : ℕ → Finset p) (k : ℕ)
    (hSk : (ω k).Nonempty) (x : EuclideanSpace ℝ n_in)
    {wStar : EuclideanSpace ℝ m} (hwStar : wStar ∈ polyhedron (A x) (b x)) :
    ‖paramSkmIter A b δ ω (k + 1) x - wStar‖ ^ 2 ≤
      ‖paramSkmIter A b δ ω k x - wStar‖ ^ 2 -
        δ * (2 - δ) *
          (constraintViolation (A x) (b x) (paramSkmIter A b δ ω k x)
              (argmaxResidual (A x) (b x) (ω k) hSk (paramSkmIter A b δ ω k x)) ^ 2 /
            ‖rowVec (A x)
              (argmaxResidual (A x) (b x) (ω k) hSk (paramSkmIter A b δ ω k x))‖ ^ 2) := by
  rw [paramSkmIter_succ, paramSkmIter_def]
  exact norm_skmStep_sub_sq_le hδ hSk _ hwStar

/-- **Lemma 1 (Explicit Uniform Bound)** (`\label{lem:boundedness}`, Appendix A.2, line 275):
for any feasible point $w^* \in \mathcal{C}(x) = \{w : A(x) w \le b(x)\}$ and $0 \le \delta \le 2$,
the SKM iterates starting from $w_0 = 0$ satisfy $\|W_k(x, \omega)\| \le 2 \|w^*\|$ for all
$k \in \mathbb{N}$ and all sampling paths $\omega$. -/
theorem norm_paramSkmIter_le_two_mul_of_mem_polyhedron
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2) (ω : ℕ → Finset p) (k : ℕ)
    (x : EuclideanSpace ℝ n_in) {wStar : EuclideanSpace ℝ m}
    (hwStar : wStar ∈ polyhedron (A x) (b x)) :
    ‖paramSkmIter A b δ ω k x‖ ≤ 2 * ‖wStar‖ := by
  have hsub : ‖paramSkmIter A b δ ω k x - wStar‖ ≤ ‖wStar‖ := by
    simpa [paramSkmIter_def] using
      norm_skmIter_sub_le_of_mem_polyhedron hδ₀ hδ₂ 0 hwStar ω k
  calc ‖paramSkmIter A b δ ω k x‖
      = ‖(paramSkmIter A b δ ω k x - wStar) + wStar‖ := by simp
    _ ≤ ‖paramSkmIter A b δ ω k x - wStar‖ + ‖wStar‖ := norm_add_le _ _
    _ ≤ ‖wStar‖ + ‖wStar‖ := add_le_add hsub le_rfl
    _ = 2 * ‖wStar‖ := by ring

/-- **Lemma 1 (Existential Boundedness)**: whenever $\mathcal{C}(x)$ is nonempty and
$0 \le \delta \le 2$, there exists $B \ge 0$ such that $\sup_{k \ge 0} \|W_k(x, \omega)\| \le B$
independently of $k$ and $\omega$. -/
theorem exists_bound_paramSkmIter_of_polyhedron_nonempty
    (A : EuclideanSpace ℝ n_in → Matrix p m ℝ)
    (b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2) (x : EuclideanSpace ℝ n_in)
    (hC : (polyhedron (A x) (b x)).Nonempty) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ω : ℕ → Finset p) (k : ℕ), ‖paramSkmIter A b δ ω k x‖ ≤ B := by
  obtain ⟨wStar, hwStar⟩ := hC
  exact ⟨2 * ‖wStar‖, by positivity, fun ω k ↦
    norm_paramSkmIter_le_two_mul_of_mem_polyhedron A b hδ₀ hδ₂ ω k x hwStar⟩

omit [LinearOrder p] in
/-- Every row norm $\|a_i\|$ is bounded above by the Frobenius norm $\|A\|$. -/
theorem norm_rowVec_le_frobenius_norm [Fintype p] (A : Matrix p m ℝ) (i : p) :
    ‖rowVec A i‖ ≤ ‖A‖ := by
  rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : m, ‖(rowVec A i).ofLp j‖ ^ (2 : ℕ)
      = ∑ j : m, ‖A i j‖ ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [rowVec_apply, Real.rpow_two]
    _ ≤ ∑ i' : p, ∑ j : m, ‖A i' j‖ ^ (2 : ℝ) :=
        Finset.single_le_sum (f := fun i' : p ↦ ∑ j : m, ‖A i' j‖ ^ (2 : ℝ))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)

/-- Single-step norm growth bound independent of feasibility: under Assumptions 1, 3, and 4,
$\|w_{k+1}\| \le (1 + \delta) \|w_k\| + \delta M / c$. -/
theorem norm_skmStep_le_of_bounds [Fintype p]
    {A : Matrix p m ℝ} {b : EuclideanSpace ℝ p} {δ c M : ℝ}
    (hc : 0 < c) (hrow : ∀ i : p, c ≤ ‖rowVec A i‖) (hb : ‖b‖ ≤ M) (hδ : 0 ≤ δ)
    (S : Finset p) (w : EuclideanSpace ℝ m) :
    ‖skmStep A b δ S w‖ ≤ (1 + δ) * ‖w‖ + δ * M / c := by
  rw [skmStep_def]
  split_ifs with hS
  · set iStar := argmaxResidual A b S hS w
    have hci : c ≤ ‖rowVec A iStar‖ := hrow iStar
    have hpos_i : 0 < ‖rowVec A iStar‖ := lt_of_lt_of_le hc hci
    rw [skmRowStep_def]
    have hviol : constraintViolation A b w iStar ≤ ‖rowVec A iStar‖ * ‖w‖ + M := by
      rw [constraintViolation_def]
      calc posPart (constraintResidual A b w iStar)
          ≤ |constraintResidual A b w iStar| := posPart_le_abs _
        _ = |⟪rowVec A iStar, w⟫ - b.ofLp iStar| := rfl
        _ ≤ |⟪rowVec A iStar, w⟫| + |b.ofLp iStar| := abs_sub _ _
        _ ≤ ‖rowVec A iStar‖ * ‖w‖ + ‖b‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (PiLp.norm_apply_le b iStar)
        _ ≤ ‖rowVec A iStar‖ * ‖w‖ + M := add_le_add le_rfl hb
    have hstep_norm :
        ‖(δ * (constraintViolation A b w iStar / ‖rowVec A iStar‖ ^ 2)) • rowVec A iStar‖ ≤
          δ * ‖w‖ + δ * M / c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hδ (div_nonneg (constraintViolation_nonneg _ _ _ _) (sq_nonneg _)))]
      calc δ * (constraintViolation A b w iStar / ‖rowVec A iStar‖ ^ 2) * ‖rowVec A iStar‖
          = δ * (constraintViolation A b w iStar / ‖rowVec A iStar‖) := by
            field_simp [hpos_i.ne']
        _ ≤ δ * ((‖rowVec A iStar‖ * ‖w‖ + M) / ‖rowVec A iStar‖) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hviol hpos_i.le) hδ
        _ = δ * ‖w‖ + δ * M / ‖rowVec A iStar‖ := by
            field_simp [hpos_i.ne']
        _ ≤ δ * ‖w‖ + δ * M / c := by
            refine add_le_add le_rfl ?_
            have hM0 : 0 ≤ M := (norm_nonneg b).trans hb
            exact div_le_div_of_nonneg_left (mul_nonneg hδ hM0) hc hci
    calc ‖w - (δ * (constraintViolation A b w iStar / ‖rowVec A iStar‖ ^ 2)) • rowVec A iStar‖
        ≤ ‖w‖ + ‖(δ * (constraintViolation A b w iStar / ‖rowVec A iStar‖ ^ 2)) •
            rowVec A iStar‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + (δ * ‖w‖ + δ * M / c) := add_le_add le_rfl hstep_norm
      _ = (1 + δ) * ‖w‖ + δ * M / c := by ring
  · have hM0 : 0 ≤ M := (norm_nonneg b).trans hb
    have h1 : ‖w‖ ≤ (1 + δ) * ‖w‖ := by nlinarith [norm_nonneg w]
    have h2 : 0 ≤ δ * M / c := div_nonneg (mul_nonneg hδ hM0) hc.le
    linarith

/-- Unconditional $K$-horizon uniform iterate bound (valid for all $x \in
\mathbb{R}^{n_{\mathrm{in}}}$, all sampling paths $\omega$, and all $k \le K$). -/
noncomputable def horizonIterateBound (δ c M : ℝ) (K : ℕ) : ℝ :=
  ((1 + δ) ^ K - 1) * (M / c)

omit [Fintype m] [LinearOrder p] in
/-- Nonnegativity of `horizonIterateBound`. -/
theorem horizonIterateBound_nonneg {δ c M : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (hM : 0 ≤ M) (K : ℕ) :
    0 ≤ horizonIterateBound δ c M K := by
  unfold horizonIterateBound
  have hpow : 1 ≤ (1 + δ) ^ K := one_le_pow₀ (by linarith)
  exact mul_nonneg (sub_nonneg.mpr hpow) (div_nonneg hM hc.le)

/-- Every iterate $W_k(x, \omega)$ for $k \le K$ is bounded uniformly in $(x, \omega)$ by
`horizonIterateBound δ c M K` under Assumptions 1, 3, and 4. -/
theorem norm_paramSkmIter_le_horizonBound [Fintype p]
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p}
    {δ c M : ℝ}
    (hnondeg : HasRowNonDegeneracy A c) (hbound : HasUniformBounds A b M) (hδ : 0 ≤ δ)
    (ω : ℕ → Finset p) (x : EuclideanSpace ℝ n_in) {k K : ℕ} (hk : k ≤ K) :
    ‖paramSkmIter A b δ ω k x‖ ≤ horizonIterateBound δ c M K := by
  have hind : ∀ j : ℕ, ‖paramSkmIter A b δ ω j x‖ ≤ horizonIterateBound δ c M j := by
    intro j
    induction j with
    | zero => simp [horizonIterateBound]
    | succ j ih =>
      rw [paramSkmIter_succ]
      have hstep := norm_skmStep_le_of_bounds hnondeg.c_pos
        (fun i ↦ hnondeg.norm_rowVec_ge i x) (hbound.norm_b_le x) hδ (ω j)
        (paramSkmIter A b δ ω j x)
      have hrec : (1 + δ) * horizonIterateBound δ c M j + δ * M / c =
          horizonIterateBound δ c M (j + 1) := by
        unfold horizonIterateBound
        ring
      calc ‖skmStep (A x) (b x) δ (ω j) (paramSkmIter A b δ ω j x)‖
          ≤ (1 + δ) * ‖paramSkmIter A b δ ω j x‖ + δ * M / c := hstep
        _ ≤ (1 + δ) * horizonIterateBound δ c M j + δ * M / c :=
            add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) le_rfl
        _ = horizonIterateBound δ c M (j + 1) := hrec
  refine (hind k).trans ?_
  unfold horizonIterateBound
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hbound.M_pos.le hnondeg.c_pos.le)
  exact sub_le_sub_right (pow_le_pow_right₀ (by linarith) hk) 1

end Lemma1Boundedness

/-! ### Lemma 2: Jacobian Operators, Norm Bounds, and Fréchet Derivatives -/

section Lemma2Jacobians

section RowAndCoordMaps

variable {p m : Type*}

/-- Continuous linear map extracting the $i$-th row vector $a_i \in \mathbb{R}^m$ of a matrix
$A \in \mathbb{R}^{p \times m}$ under the Frobenius norm. -/
noncomputable def rowVecCLM [Fintype p] [Fintype m] (i : p) :
    Matrix p m ℝ →L[ℝ] EuclideanSpace ℝ m :=
  let f : Matrix p m ℝ →ₗ[ℝ] EuclideanSpace ℝ m :=
    { toFun := fun A ↦ rowVec A i
      map_add' := fun A B ↦ by ext j; simp
      map_smul' := fun r A ↦ by ext j; simp }
  LinearMap.mkContinuous f 1 fun A ↦ by
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_rowVec_le_frobenius_norm A i

/-- Evaluation of `rowVecCLM`. -/
@[simp, grind =]
theorem rowVecCLM_apply [Fintype p] [Fintype m] (i : p) (A : Matrix p m ℝ) :
    rowVecCLM i A = rowVec A i := rfl

/-- The row-extraction linear map has operator norm at most $1$. -/
theorem opNorm_rowVecCLM_le_one [Fintype p] [Fintype m] (i : p) :
    ‖(rowVecCLM (m := m) i)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun A ↦ by
    change ‖rowVec A i‖ ≤ 1 * ‖A‖
    rw [one_mul]
    exact norm_rowVec_le_frobenius_norm A i

/-- Continuous linear map extracting the $i$-th coordinate $b_i \in \mathbb{R}$ of a vector
$b \in \mathbb{R}^p$. -/
noncomputable def coordCLM (i : p) : EuclideanSpace ℝ p →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : p ↦ ℝ) i

/-- Evaluation of `coordCLM`. -/
@[simp, grind =]
theorem coordCLM_apply (i : p) (b : EuclideanSpace ℝ p) :
    coordCLM i b = b.ofLp i := rfl

/-- The coordinate-projection linear map has operator norm at most $1$. -/
theorem opNorm_coordCLM_le_one [Fintype p] (i : p) : ‖coordCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ by
    simpa only [coordCLM_apply, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le b i

end RowAndCoordMaps

section DirectionJacobian

variable {m : Type*} [Fintype m]

/-- Rank-1 orthogonal projection operator $P_a = \frac{a a^\top}{\|a\|^2}$ onto the span of
$a \in \mathbb{R}^m$ (`\label{lem:jacobian}`, Appendix A.2, line 283). -/
noncomputable def skmDirectionProj (a : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  (‖a‖ ^ 2)⁻¹ • rankOne ℝ a a

/-- Application formula $P_a v = \frac{\langle a, v \rangle}{\|a\|^2} a$. -/
@[simp, grind =]
theorem skmDirectionProj_apply (a v : EuclideanSpace ℝ m) :
    skmDirectionProj a v = (⟪a, v⟫ / ‖a‖ ^ 2) • a := by
  simp [skmDirectionProj, rankOne_apply, smul_smul, div_eq_inv_mul]

/-- Idempotence $P_a \circ P_a = P_a$ of the rank-1 projection $P_a$. -/
theorem skmDirectionProj_idempotent (a : EuclideanSpace ℝ m) :
    (skmDirectionProj a).comp (skmDirectionProj a) = skmDirectionProj a := by
  ext1 v
  by_cases ha : a = 0
  · simp [ha]
  · have hnorm_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    simp only [ContinuousLinearMap.comp_apply, skmDirectionProj_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    congr 1
    field_simp [hnorm_ne]

/-- Symmetry $\langle P_a u, v \rangle = \langle u, P_a v \rangle$ of the rank-1 projection. -/
theorem inner_skmDirectionProj_left (a u v : EuclideanSpace ℝ m) :
    ⟪skmDirectionProj a u, v⟫ = ⟪u, skmDirectionProj a v⟫ := by
  simp only [skmDirectionProj_apply, real_inner_smul_right, real_inner_comm]
  ring

/-- Orthogonality $\langle P_a v, v - P_a v \rangle = 0$ for every $v \in \mathbb{R}^m$. -/
theorem inner_skmDirectionProj_sub_self_eq_zero (a v : EuclideanSpace ℝ m) :
    ⟪skmDirectionProj a v, v - skmDirectionProj a v⟫ = 0 := by
  have hcomp : skmDirectionProj a (skmDirectionProj a v) = skmDirectionProj a v :=
    DFunLike.congr_fun (skmDirectionProj_idempotent a) v
  rw [inner_sub_right, inner_skmDirectionProj_left a v (skmDirectionProj a v), hcomp,
    ← inner_skmDirectionProj_left a v v, sub_self]

/-- Single-step $w$-Jacobian operator $\frac{\partial F}{\partial w} = I - \delta P_a$
(`skmDirectionJacobian δ a`, Appendix A.2, line 283). -/
noncomputable def skmDirectionJacobian (δ : ℝ) (a : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) - δ • skmDirectionProj a

/-- Application formula $(I - \delta P_a) v = v - \delta P_a v$. -/
@[simp, grind =]
theorem skmDirectionJacobian_apply (δ : ℝ) (a v : EuclideanSpace ℝ m) :
    skmDirectionJacobian δ a v = v - δ • skmDirectionProj a v := rfl

/-- **Pythagorean norm identity for $I - \delta P_a$**:
$$\|(I - \delta P_a) v\|^2 = (1 - \delta)^2 \|P_a v\|^2 + \|v - P_a v\|^2.$$ -/
theorem norm_skmDirectionJacobian_apply_sq (δ : ℝ) (a v : EuclideanSpace ℝ m) :
    ‖skmDirectionJacobian δ a v‖ ^ 2 =
      (1 - δ) ^ 2 * ‖skmDirectionProj a v‖ ^ 2 + ‖v - skmDirectionProj a v‖ ^ 2 := by
  have hsplit : skmDirectionJacobian δ a v =
      (1 - δ) • skmDirectionProj a v + (v - skmDirectionProj a v) := by
    rw [skmDirectionJacobian_apply, sub_smul, one_smul]
    abel
  have horth : ⟪(1 - δ) • skmDirectionProj a v, v - skmDirectionProj a v⟫ = 0 := by
    rw [real_inner_smul_left, inner_skmDirectionProj_sub_self_eq_zero, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- **Lemma 2(1) (Operator Norm Bound)** (`\label{lem:jacobian}`, Appendix A.2, line 285):
for $0 \le \delta \le 2$, the $w$-Jacobian satisfies
$\left\|\frac{\partial F}{\partial w}\right\|_2 = \|I - \delta P_a\| \le 1$. -/
theorem opNorm_skmDirectionJacobian_le_one {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2)
    (a : EuclideanSpace ℝ m) :
    ‖skmDirectionJacobian δ a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hv_sq : ‖v‖ ^ 2 = ‖skmDirectionProj a v‖ ^ 2 + ‖v - skmDirectionProj a v‖ ^ 2 := by
    have h0 := norm_skmDirectionJacobian_apply_sq 0 a v
    simpa using h0
  rw [norm_skmDirectionJacobian_apply_sq, hv_sq]
  have hcoef : (1 - δ) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ‖skmDirectionProj a v‖]

/-- **Lemma 2(1) (Exact Norm in Dimension $\ge 2$)**: when $0 < \delta < 2$, $a \ne 0$, and
$\dim(\mathbb{R}^m) \ge 2$, $\|(I - \delta P_a)\|_2 = \max\{|1 - \delta|, 1\} = 1$. -/
theorem opNorm_skmDirectionJacobian_eq_one {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    {a : EuclideanSpace ℝ m} (ha : a ≠ 0) (hm : 2 ≤ Fintype.card m) :
    ‖skmDirectionJacobian δ a‖ = 1 := by
  refine le_antisymm (opNorm_skmDirectionJacobian_le_one hδ₀.le hδ₂.le a) ?_
  have hfin : Fintype.card m = Module.finrank ℝ (EuclideanSpace ℝ m) := finrank_euclideanSpace.symm
  have hsub_ne : (Submodule.span ℝ ({a} : Set (EuclideanSpace ℝ m)))ᗮ ≠ ⊥ := by
    intro hbot
    have hrank_span : Module.finrank ℝ (Submodule.span ℝ ({a} : Set (EuclideanSpace ℝ m))) ≤ 1 :=
      finrank_span_singleton ha |>.le
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({a} : Set (EuclideanSpace ℝ m)))
    rw [hbot, finrank_bot, add_zero] at hsum
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
  let v := (‖u‖⁻¹) • u
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hu_ne
  have hv_orth : ⟪a, v⟫ = 0 := by
    have hmem_a : a ∈ Submodule.span ℝ ({a} : Set (EuclideanSpace ℝ m)) :=
      Submodule.subset_span (Set.mem_singleton a)
    have hu_orth := (Submodule.mem_orthogonal _ u).mp hu_mem a hmem_a
    rw [real_inner_smul_right, hu_orth, mul_zero]
  have hv_map : skmDirectionJacobian δ a v = v := by
    simp [skmDirectionJacobian_apply, skmDirectionProj_apply, hv_orth]
  have hle := (skmDirectionJacobian δ a).le_opNorm v
  rw [hv_map, hv_norm, mul_one] at hle
  exact hle

end DirectionJacobian

section BAndAJacobians

variable {p m : Type*} [Fintype p] [Fintype m]

omit [Fintype p] in
/-- Single-step $b$-Jacobian operator $\frac{\partial F}{\partial b}(\Delta b) =
\delta \frac{(\Delta b)_i}{\|a\|^2} a$ (`\label{lem:jacobian}`, Appendix A.2, line 288). -/
noncomputable def skmBJacobian (δ : ℝ) (a : EuclideanSpace ℝ m) (i : p) :
    EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ m :=
  (δ / ‖a‖ ^ 2) • (coordCLM i).smulRight a

omit [Fintype p] in
/-- Application formula for `skmBJacobian`. -/
@[simp, grind =]
theorem skmBJacobian_apply (δ : ℝ) (a : EuclideanSpace ℝ m) (i : p)
    (db : EuclideanSpace ℝ p) :
    skmBJacobian δ a i db = (δ * db.ofLp i / ‖a‖ ^ 2) • a := by
  simp [skmBJacobian, smul_smul]
  ring_nf

/-- Operator norm bound constant $C_b = \delta / c$ from Lemma 2(2). -/
noncomputable def jacobianBoundB (δ c : ℝ) : ℝ := δ / c

/-- **Lemma 2(2) ($b$-Jacobian Norm Bound)** (`\label{lem:jacobian}`, Appendix A.2, line 288):
whenever $0 \le \delta$, $0 < c \le \|a\|$,
$$\left\|\frac{\partial F}{\partial b}\right\| \le \frac{\delta}{c} =: C_b.$$ -/
theorem opNorm_skmBJacobian_le {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c)
    {a : EuclideanSpace ℝ m} (ha : c ≤ ‖a‖) (i : p) :
    ‖skmBJacobian δ a i‖ ≤ jacobianBoundB δ c := by
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hc ha
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hδ hc.le) fun db ↦ ?_
  rw [skmBJacobian_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hδ,
    abs_of_nonneg (sq_nonneg ‖a‖)]
  calc (δ * |db.ofLp i| / ‖a‖ ^ 2) * ‖a‖
      = (δ / ‖a‖) * |db.ofLp i| := by field_simp [ha_pos.ne']
    _ ≤ (δ / c) * ‖db‖ :=
        mul_le_mul (div_le_div_of_nonneg_left hδ hc ha) (PiLp.norm_apply_le db i)
          (abs_nonneg _) (div_nonneg hδ hc.le)
    _ = jacobianBoundB δ c * ‖db‖ := rfl

/-- Single-step row-$A$-Jacobian operator $\frac{\partial F}{\partial a_i}(\Delta a)$ at active
row $a = a_i$ (`\label{lem:jacobian}`, Appendix A.2, lines 290–291):
$$\frac{\partial F}{\partial a}(\Delta a) =
  -\delta \left(\frac{\langle \Delta a, w \rangle}{\|a\|^2} a +
  \frac{\langle a, w \rangle - b_i}{\|a\|^2} \Delta a -
  \frac{2(\langle a, w \rangle - b_i)\langle a, \Delta a \rangle}{\|a\|^4} a\right).$$ -/
noncomputable def skmRowAJacobian (δ : ℝ) (w : EuclideanSpace ℝ m) (bi : ℝ)
    (a : EuclideanSpace ℝ m) : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  -(δ / ‖a‖ ^ 2) •
    (rankOne ℝ a w +
      (⟪a, w⟫ - bi) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) -
      ((2 * (⟪a, w⟫ - bi)) / ‖a‖ ^ 2) • rankOne ℝ a a)

/-- Application formula for `skmRowAJacobian`. -/
theorem skmRowAJacobian_apply (δ : ℝ) (w : EuclideanSpace ℝ m) (bi : ℝ)
    (a da : EuclideanSpace ℝ m) :
    skmRowAJacobian δ w bi a da =
      -(δ / ‖a‖ ^ 2) •
        (⟪w, da⟫ • a + (⟪a, w⟫ - bi) • da -
          (((2 * (⟪a, w⟫ - bi)) / ‖a‖ ^ 2) * ⟪a, da⟫) • a) := by
  simp [skmRowAJacobian, rankOne_apply, smul_smul]

/-- Single-step $A$-Jacobian operator $\frac{\partial F}{\partial A} : \mathbb{R}^{p \times m}
\to \mathbb{R}^m$ obtained by composing `skmRowAJacobian` with row extraction `rowVecCLM i`. -/
noncomputable def skmAJacobian (δ : ℝ) (w : EuclideanSpace ℝ m)
    (bi : ℝ) (A : Matrix p m ℝ) (i : p) : Matrix p m ℝ →L[ℝ] EuclideanSpace ℝ m :=
  (skmRowAJacobian δ w bi (rowVec A i)).comp (rowVecCLM i)

/-- Operator norm bound constant $C_A = \delta \left(\frac{B}{c} + \frac{3(M B + M)}{c^2}\right)$
from Lemma 2(3) (Appendix A.2, line 291). -/
noncomputable def jacobianBoundA (δ c M B : ℝ) : ℝ :=
  δ * (B / c + 3 * (M * B + M) / c ^ 2)

/-- Residual bound $|a_i^\top w - b_i| \le M B + M$ whenever $\|A\| \le M$, $\|b\| \le M$, and
$\|w\| \le B$ (Appendix A.2, line 290). -/
theorem abs_constraintResidual_le_of_bounds
    {A : Matrix p m ℝ} {b : EuclideanSpace ℝ p}
    {w : EuclideanSpace ℝ m} {M B : ℝ} (hA : ‖A‖ ≤ M) (hb : ‖b‖ ≤ M) (hw : ‖w‖ ≤ B) (i : p) :
    |constraintResidual A b w i| ≤ M * B + M := by
  have ha : ‖rowVec A i‖ ≤ M := (norm_rowVec_le_frobenius_norm A i).trans hA
  have hbi : |b.ofLp i| ≤ M := (PiLp.norm_apply_le b i).trans hb
  rw [constraintResidual_def]
  calc |⟪rowVec A i, w⟫ - b.ofLp i|
      ≤ |⟪rowVec A i, w⟫| + |b.ofLp i| := abs_sub _ _
    _ ≤ ‖rowVec A i‖ * ‖w‖ + |b.ofLp i| := add_le_add (abs_real_inner_le_norm _ _) le_rfl
    _ ≤ M * B + M := add_le_add (mul_le_mul ha hw (norm_nonneg w) ((norm_nonneg _).trans ha)) hbi

/-- Norm bound on `skmRowAJacobian`: when $0 \le \delta$, $0 < c \le \|a\|$, $\|w\| \le B$, and
$|\langle a, w \rangle - b_i| \le M B + M$,
$$\|\mathrm{skmRowAJacobian}(\delta, w, b_i, a)\| \le
  \delta \left(\frac{B}{c} + \frac{3(M B + M)}{c^2}\right).$$ -/
theorem opNorm_skmRowAJacobian_le {δ c M B bi : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c)
    {a w : EuclideanSpace ℝ m} (ha : c ≤ ‖a‖) (hw : ‖w‖ ≤ B)
    (hr : |⟪a, w⟫ - bi| ≤ M * B + M) :
    ‖skmRowAJacobian δ w bi a‖ ≤ jacobianBoundA δ c M B := by
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hc ha
  have hB : 0 ≤ B := (norm_nonneg w).trans hw
  have hMB : 0 ≤ M * B + M := (abs_nonneg _).trans hr
  have hbound_nonneg : 0 ≤ jacobianBoundA δ c M B := by
    unfold jacobianBoundA
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nonneg fun da ↦ ?_
  rw [skmRowAJacobian_apply, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg hδ (sq_nonneg ‖a‖))]
  set r : ℝ := ⟪a, w⟫ - bi
  have htri : ‖⟪w, da⟫ • a + r • da - (2 * r / ‖a‖ ^ 2 * ⟪a, da⟫) • a‖ ≤
      ‖⟪w, da⟫ • a‖ + ‖r • da‖ + ‖(2 * r / ‖a‖ ^ 2 * ⟪a, da⟫) • a‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1 : ‖⟪w, da⟫ • a‖ ≤ B * ‖a‖ * ‖da‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪w, da⟫| * ‖a‖ ≤ (‖w‖ * ‖da‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w da) ha_pos.le
      _ ≤ (B * ‖da‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (norm_nonneg da)) ha_pos.le
      _ = B * ‖a‖ * ‖da‖ := by ring
  have h2 : ‖r • da‖ ≤ (M * B + M) * ‖da‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg da)
  have h3 : ‖(2 * r / ‖a‖ ^ 2 * ⟪a, da⟫) • a‖ ≤ 2 * (M * B + M) * ‖da‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos two_pos,
      abs_of_nonneg (sq_nonneg ‖a‖)]
    calc (2 * |r| / ‖a‖ ^ 2 * |⟪a, da⟫|) * ‖a‖
        ≤ (2 * (M * B + M) / ‖a‖ ^ 2 * (‖a‖ * ‖da‖)) * ‖a‖ := by
          gcongr
          exact abs_real_inner_le_norm a da
      _ = 2 * (M * B + M) * ‖da‖ := by field_simp [ha_pos.ne']
  have hsum : (δ / ‖a‖ ^ 2) * ‖⟪w, da⟫ • a + r • da - (2 * r / ‖a‖ ^ 2 * ⟪a, da⟫) • a‖ ≤
      (δ / ‖a‖ ^ 2) * (B * ‖a‖ * ‖da‖ + (M * B + M) * ‖da‖ + 2 * (M * B + M) * ‖da‖) :=
    mul_le_mul_of_nonneg_left (htri.trans (add_le_add (add_le_add h1 h2) h3))
      (div_nonneg hδ (sq_nonneg _))
  refine hsum.trans ?_
  have hrw : (δ / ‖a‖ ^ 2) * (B * ‖a‖ * ‖da‖ + (M * B + M) * ‖da‖ + 2 * (M * B + M) * ‖da‖) =
      δ * (B / ‖a‖ + 3 * (M * B + M) / ‖a‖ ^ 2) * ‖da‖ := by
    field_simp [ha_pos.ne']
    ring
  rw [hrw]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg da)
  refine mul_le_mul_of_nonneg_left ?_ hδ
  refine add_le_add (div_le_div_of_nonneg_left hB hc ha) ?_
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hc 2)
    (pow_le_pow_left₀ hc.le ha 2)

/-- **Lemma 2(3) ($A$-Jacobian Norm Bound)** (`\label{lem:jacobian}`, Appendix A.2, lines 290–291):
when $0 \le \delta$, $0 < c \le \|a_i\|$, $\|A\| \le M$, $\|b\| \le M$, and $\|w\| \le B$,
$$\left\|\frac{\partial F}{\partial A}\right\| \le
  \delta \left(\frac{B}{c} + \frac{3(M B + M)}{c^2}\right) =: C_A.$$ -/
theorem opNorm_skmAJacobian_le
    {δ c M B : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c)
    {A : Matrix p m ℝ} {b : EuclideanSpace ℝ p} {w : EuclideanSpace ℝ m}
    (hA : ‖A‖ ≤ M) (hb : ‖b‖ ≤ M) (hw : ‖w‖ ≤ B) {i : p} (ha : c ≤ ‖rowVec A i‖) :
    ‖skmAJacobian δ w (b.ofLp i) A i‖ ≤ jacobianBoundA δ c M B := by
  have hr : |⟪rowVec A i, w⟫ - b.ofLp i| ≤ M * B + M :=
    abs_constraintResidual_le_of_bounds hA hb hw i
  have hbound_nonneg : 0 ≤ jacobianBoundA δ c M B := by
    have hB : 0 ≤ B := (norm_nonneg w).trans hw
    have hMB : 0 ≤ M * B + M := (abs_nonneg _).trans hr
    unfold jacobianBoundA
    positivity
  calc ‖skmAJacobian δ w (b.ofLp i) A i‖
      = ‖(skmRowAJacobian δ w (b.ofLp i) (rowVec A i)).comp (rowVecCLM i)‖ := rfl
    _ ≤ ‖skmRowAJacobian δ w (b.ofLp i) (rowVec A i)‖ * ‖rowVecCLM (m := m) i‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ jacobianBoundA δ c M B * 1 :=
        mul_le_mul (opNorm_skmRowAJacobian_le hδ hc ha hw hr) (opNorm_rowVecCLM_le_one i)
          (norm_nonneg _) hbound_nonneg
    _ = jacobianBoundA δ c M B := mul_one _

/-- Active single-row SKM step without positive-part truncation:
$$w - \delta \frac{\langle a_i, w \rangle - b_i}{\|a_i\|^2} a_i.$$ -/
noncomputable def skmActiveRowStep (w : EuclideanSpace ℝ m) (A : Matrix p m ℝ)
    (b : EuclideanSpace ℝ p) (δ : ℝ) (i : p) : EuclideanSpace ℝ m :=
  w - (δ * (constraintResidual A b w i / ‖rowVec A i‖ ^ 2)) • rowVec A i

omit [Fintype p] in
/-- When constraint $i$ is active ($a_i^\top w - b_i \ge 0$), `skmActiveRowStep` agrees with
`skmRowStep`. -/
theorem skmActiveRowStep_eq_skmRowStep
    {w : EuclideanSpace ℝ m} {A : Matrix p m ℝ}
    {b : EuclideanSpace ℝ p} (δ : ℝ) {i : p} (hact : 0 ≤ constraintResidual A b w i) :
    skmActiveRowStep w A b δ i = skmRowStep A b δ i w := by
  rw [skmActiveRowStep, skmRowStep_def, constraintViolation_def, posPart_of_nonneg hact]

/-- **Chain-rule Fréchet derivative of the active SKM update** with respect to any parameter space
`E`: computes the exact derivative in terms of `skmDirectionJacobian`, `skmAJacobian`, and
`skmBJacobian`. -/
theorem hasFDerivAt_skmActiveRowStep_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → EuclideanSpace ℝ m} {A : E → Matrix p m ℝ} {b : E → EuclideanSpace ℝ p}
    {w' : E →L[ℝ] EuclideanSpace ℝ m} {A' : E →L[ℝ] Matrix p m ℝ}
    {b' : E →L[ℝ] EuclideanSpace ℝ p} {x : E} (δ : ℝ) (i : p)
    (hw : HasFDerivAt w w' x) (hA : HasFDerivAt A A' x) (hb : HasFDerivAt b b' x)
    (ha_ne : rowVec (A x) i ≠ 0) :
    HasFDerivAt (fun x' ↦ skmActiveRowStep (w x') (A x') (b x') δ i)
      ((skmDirectionJacobian δ (rowVec (A x) i)).comp w' +
        (skmAJacobian δ (w x) ((b x).ofLp i) (A x) i).comp A' +
        (skmBJacobian δ (rowVec (A x) i) i).comp b') x := by
  let a : E → EuclideanSpace ℝ m := fun x' ↦ rowVec (A x') i
  let a' : E →L[ℝ] EuclideanSpace ℝ m := (rowVecCLM i).comp A'
  have ha : HasFDerivAt a a' x :=
    ((rowVecCLM i).hasFDerivAt.comp x hA : HasFDerivAt (fun x' ↦ rowVecCLM i (A x')) _ x)
  let bi : E → ℝ := fun x' ↦ (b x').ofLp i
  let bi' : E →L[ℝ] ℝ := (coordCLM i).comp b'
  have hbi : HasFDerivAt bi bi' x :=
    ((coordCLM i).hasFDerivAt.comp x hb : HasFDerivAt (fun x' ↦ coordCLM i (b x')) _ x)
  let r : E → ℝ := fun x' ↦ ⟪a x', w x'⟫ - bi x'
  let r' : E →L[ℝ] ℝ :=
    (fderivInnerCLM ℝ (a x, w x)).comp (a'.prod w') - bi'
  have hr : HasFDerivAt r r' x := (ha.inner ℝ hw).sub hbi
  let denom : E → ℝ := fun x' ↦ ‖a x'‖ ^ 2
  let denom' : E →L[ℝ] ℝ := 2 • (innerSL ℝ (a x)).comp a'
  have hdenom : HasFDerivAt denom denom' x := ha.norm_sq
  have hdenom_ne : denom x ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha_ne)
  let invDenom : E → ℝ := fun x' ↦ (denom x')⁻¹
  let invDenom' : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (-(denom x ^ 2)⁻¹)).comp denom'
  have hinvDenom : HasFDerivAt invDenom invDenom' x :=
    (hasFDerivAt_inv hdenom_ne).comp x hdenom
  let cScalar : E → ℝ := fun x' ↦ δ * (r x' * invDenom x')
  let cScalar' : E →L[ℝ] ℝ := δ • (r x • invDenom' + invDenom x • r')
  have hcScalar : HasFDerivAt cScalar cScalar' x := (hr.mul hinvDenom).const_smul δ
  have hsmul : HasFDerivAt (fun x' ↦ cScalar x' • a x')
      (cScalar x • a' + cScalar'.smulRight (a x)) x := hcScalar.smul ha
  have hfull : HasFDerivAt (fun x' ↦ w x' - cScalar x' • a x')
      (w' - (cScalar x • a' + cScalar'.smulRight (a x))) x := hw.sub hsmul
  have hfun_eq : (fun x' ↦ skmActiveRowStep (w x') (A x') (b x') δ i) =
      (fun x' ↦ w x' - cScalar x' • a x') := by
    ext x'
    simp [skmActiveRowStep, constraintResidual_def, cScalar, r, invDenom, denom, a, bi,
      div_eq_mul_inv]
  rw [hfun_eq]
  convert hfull using 1
  ext1 v
  have hnorm4 : ‖a x‖ ^ 4 = (‖a x‖ ^ 2) ^ 2 := by ring
  simp only [add_apply, FunLike.coe_sub, ContinuousLinearMap.coe_comp, FunLike.coe_smul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Pi.sub_apply, Pi.smul_apply, Function.comp_apply,
    skmDirectionJacobian_apply, skmDirectionProj_apply, skmAJacobian,
    skmRowAJacobian_apply, rowVecCLM_apply, skmBJacobian_apply, coordCLM_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply, smul_eq_mul,
    cScalar, cScalar', r, r', invDenom, invDenom', denom, denom', a, a', bi, bi',
    real_inner_comm (w x)]
  simp only [smul_add, smul_sub, smul_smul]
  rw [← hnorm4]
  module

omit [Fintype p] in
/-- **Lemma 2(1) (Partial Fréchet Derivative in $w$)** (`\label{lem:jacobian}`, Appendix A.2,
line 283). -/
theorem hasFDerivAt_skmActiveRowStep_wrt_w
    (A : Matrix p m ℝ) (b : EuclideanSpace ℝ p) (δ : ℝ) (i : p)
    (w : EuclideanSpace ℝ m) (ha_ne : rowVec A i ≠ 0) :
    HasFDerivAt (fun w' ↦ skmActiveRowStep w' A b δ i)
      (skmDirectionJacobian δ (rowVec A i)) w := by
  let A1 : Matrix (Fin 1) m ℝ := fun _ j ↦ A i j
  let b1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ b.ofLp i)
  have hrow1 : rowVec A1 0 = rowVec A i := rfl
  have ha1_ne : rowVec A1 0 ≠ 0 := by rwa [hrow1]
  have h := hasFDerivAt_skmActiveRowStep_param (w := id) (A := fun _ ↦ A1) (b := fun _ ↦ b1)
    δ 0 (hasFDerivAt_id w) (hasFDerivAt_const A1 w) (hasFDerivAt_const b1 w) ha1_ne
  have h' : HasFDerivAt (fun w' ↦ skmActiveRowStep w' A1 b1 δ 0)
      (skmDirectionJacobian δ (rowVec A1 0)) w := by
    simpa only [id_eq, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero, add_zero] using h
  have hfun : (fun w' ↦ skmActiveRowStep w' A1 b1 δ 0) =
      (fun w' ↦ skmActiveRowStep w' A b δ i) := by
    ext w' j
    rfl
  rwa [hfun, hrow1] at h'

omit [Fintype p] in
/-- **Lemma 2(2) (Partial Fréchet Derivative in $b$)** (`\label{lem:jacobian}`, Appendix A.2,
line 288). -/
theorem hasFDerivAt_skmActiveRowStep_wrt_b [Finite p]
    (w : EuclideanSpace ℝ m) (A : Matrix p m ℝ) (δ : ℝ) (i : p)
    (b : EuclideanSpace ℝ p) (ha_ne : rowVec A i ≠ 0) :
    HasFDerivAt (fun b' ↦ skmActiveRowStep w A b' δ i)
      (skmBJacobian δ (rowVec A i) i) b := by
  have := Fintype.ofFinite p
  have h := hasFDerivAt_skmActiveRowStep_param (w := fun _ ↦ w) (A := fun _ ↦ A) (b := id)
    δ i (hasFDerivAt_const w b) (hasFDerivAt_const A b) (hasFDerivAt_id b) ha_ne
  simpa only [id_eq, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_id, add_zero,
    zero_add] using h

/-- **Lemma 2(3) (Partial Fréchet Derivative in $A$)** (`\label{lem:jacobian}`, Appendix A.2,
line 291). -/
theorem hasFDerivAt_skmActiveRowStep_wrt_A
    (w : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ p) (δ : ℝ) (i : p)
    (A : Matrix p m ℝ) (ha_ne : rowVec A i ≠ 0) :
    HasFDerivAt (fun A' ↦ skmActiveRowStep w A' b δ i)
      (skmAJacobian δ w (b.ofLp i) A i) A := by
  have h := hasFDerivAt_skmActiveRowStep_param (w := fun _ ↦ w) (A := id) (b := fun _ ↦ b)
    δ i (hasFDerivAt_const w A) (hasFDerivAt_id A) (hasFDerivAt_const b A) ha_ne
  simpa only [id_eq, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_id, zero_add,
    add_zero] using h

end BAndAJacobians

end Lemma2Jacobians

/-! ### Lemma 3: Zero Lebesgue Measure of Tie Events -/

section Lemma3TieEvents

variable {n_in p m : Type*} [Fintype n_in] [Fintype m] [LinearOrder p]

/-- **Lemma 3 (Zero Measure of Single-Step Tie Event)** (`\label{lem:tie}`, Appendix A.2,
lines 294–305): under Assumption 5, $\mu(T_k(\omega)) = 0$ where $\mu$ is Lebesgue measure on
$\mathbb{R}^{n_{\mathrm{in}}}$. -/
theorem volume_tieEventAt_eq_zero
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p} {δ : ℝ}
    (htie : HasNonDegenerateTieEvents A b δ) (ω : ℕ → Finset p) (k : ℕ) :
    volume (tieEventAt A b δ ω k) = 0 := by
  classical
  have hsub : tieEventAt A b δ ω k ⊆
      ⋃ i ∈ ω k, ⋃ j ∈ (ω k).filter (· ≠ i),
        {x : EuclideanSpace ℝ n_in |
          constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i =
            constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) j} := by
    intro x hx
    rcases hx with ⟨i, hi, j, hj, hij, heq⟩
    refine Set.mem_biUnion hi ?_
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hj, hij.symm⟩) heq
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff (ω k).countable_toSet).mpr fun i _ ↦ ?_
  refine (measure_biUnion_null_iff ((ω k).filter (· ≠ i)).countable_toSet).mpr fun j hj ↦ ?_
  exact htie.volume_tie_locus_eq_zero ω k i j (Finset.mem_filter.mp hj).2.symm

/-- Under Assumption 5, the activation-boundary event $B_k(\omega)$ has Lebesgue measure zero. -/
theorem volume_boundaryEventAt_eq_zero
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p} {δ : ℝ}
    (htie : HasNonDegenerateTieEvents A b δ) (ω : ℕ → Finset p) (k : ℕ) :
    volume (boundaryEventAt A b δ ω k) = 0 := by
  have hsub : boundaryEventAt A b δ ω k ⊆
      ⋃ i ∈ ω k, {x : EuclideanSpace ℝ n_in |
        constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i = 0} := by
    intro x hx
    rcases hx with ⟨i, hi, heq⟩
    exact Set.mem_biUnion hi heq
  refine measure_mono_null hsub ?_
  exact (measure_biUnion_null_iff (ω k).countable_toSet).mpr fun i _ ↦
    htie.volume_boundary_locus_eq_zero ω k i

/-- Under Assumption 5, the extended tie and activation-boundary event $T_k^{\mathrm{ext}}(\omega)$
has Lebesgue measure zero. -/
theorem volume_extendedTieEventAt_eq_zero
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p} {δ : ℝ}
    (htie : HasNonDegenerateTieEvents A b δ) (ω : ℕ → Finset p) (k : ℕ) :
    volume (extendedTieEventAt A b δ ω k) = 0 :=
  measure_union_null (volume_tieEventAt_eq_zero htie ω k)
    (volume_boundaryEventAt_eq_zero htie ω k)

/-- **Lemma 3 (Zero Measure of $K$-Step Tie Union)** (`\label{lem:tie}`, Appendix A.2, line 306):
$$\mu\left(\bigcup_{k=0}^{K-1} T_k(\omega)\right) = 0.$$ -/
theorem volume_tieEventUnion_eq_zero
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p} {δ : ℝ}
    (htie : HasNonDegenerateTieEvents A b δ) (ω : ℕ → Finset p) (K : ℕ) :
    volume (tieEventUnion A b δ ω K) = 0 :=
  (measure_biUnion_null_iff (Finset.range K).countable_toSet).mpr fun k _ ↦
    volume_tieEventAt_eq_zero htie ω k

/-- Under Assumption 5, the $K$-step extended tie and activation-boundary union has Lebesgue
measure zero. -/
theorem volume_extendedTieEventUnion_eq_zero
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p} {δ : ℝ}
    (htie : HasNonDegenerateTieEvents A b δ) (ω : ℕ → Finset p) (K : ℕ) :
    volume (extendedTieEventUnion A b δ ω K) = 0 :=
  (measure_biUnion_null_iff (Finset.range K).countable_toSet).mpr fun k _ ↦
    volume_extendedTieEventAt_eq_zero htie ω k

/-- For any finite family of sampling paths `sample : Ω → ℕ → Finset p`, the union of extended tie
events across all $\omega \in \Omega$ and $k < K$ has Lebesgue measure zero. -/
theorem volume_allPathsExtendedTieEventUnion_eq_zero
    {Ω : Type*} [Finite Ω]
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p} {δ : ℝ}
    (htie : HasNonDegenerateTieEvents A b δ) (sample : Ω → ℕ → Finset p) (K : ℕ) :
    volume (⋃ ω : Ω, extendedTieEventUnion A b δ (sample ω) K) = 0 :=
  measure_iUnion_null fun ω ↦ volume_extendedTieEventUnion_eq_zero htie (sample ω) K

/-- Almost every input $x \in \mathbb{R}^{n_{\mathrm{in}}}$ avoids the extended tie events across
all sampling paths $\omega \in \Omega$ and steps $k < K$. -/
theorem ae_not_mem_allPathsExtendedTieEventUnion
    {Ω : Type*} [Finite Ω]
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p} {δ : ℝ}
    (htie : HasNonDegenerateTieEvents A b δ) (sample : Ω → ℕ → Finset p) (K : ℕ) :
    ∀ᵐ x : EuclideanSpace ℝ n_in ∂volume,
      ∀ ω : Ω, x ∉ extendedTieEventUnion A b δ (sample ω) K := by
  have hnull : volume (⋃ ω : Ω, extendedTieEventUnion A b δ (sample ω) K) = 0 :=
    volume_allPathsExtendedTieEventUnion_eq_zero htie sample K
  rw [← compl_mem_ae_iff] at hnull
  filter_upwards [hnull] with x hx ω hmem
  exact hx (Set.mem_iUnion.mpr ⟨ω, hmem⟩)

end Lemma3TieEvents

/-! ### Section 4.3 & Appendix A.2: Theorem 3 (End-to-End Trainability) & Corollary 1 -/

section TrainabilityTheorem

variable {n_in p m : Type*} [Fintype n_in] [Fintype p] [Fintype m] [LinearOrder p]

/-- Per-step gradient growth constant $C = C_A L_A + C_b L_b$ from Appendix A.2, line 315. -/
noncomputable def gradStepConst (δ c M B L_A L_b : ℝ) : ℝ :=
  jacobianBoundA δ c M B * L_A + jacobianBoundB δ c * L_b

/-- Nonnegativity of `gradStepConst`. -/
theorem gradStepConst_nonneg {δ c M B L_A L_b : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c) (hM : 0 ≤ M) (hB : 0 ≤ B) (hLA : 0 ≤ L_A) (hLB : 0 ≤ L_b) :
    0 ≤ gradStepConst δ c M B L_A L_b := by
  unfold gradStepConst jacobianBoundA jacobianBoundB
  positivity

/-- **Piecewise Differentiability and Linear Gradient Bound along a Non-Tie Path** (Appendix A.2,
lines 311–317): at any input $x$ outside `extendedTieEventUnion A b δ ω K`, if iterates satisfy
$\|W_j(x, \omega)\| \le B$ for all $j < K$, then $W_k(\cdot, \omega)$ is Fréchet differentiable at
$x$ for all $k \le K$ and satisfies
$$\|\nabla_x W_k(x, \omega)\| \le k (C_A L_A + C_b L_b).$$ -/
theorem differentiableAt_paramSkmIter_and_norm_fderiv_le
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p}
    {δ c L_A L_b M B : ℝ}
    (hreg : RegularityConditions A b δ c L_A L_b M)
    (ω : ℕ → Finset p) (K : ℕ) {x : EuclideanSpace ℝ n_in}
    (hx_not_tie : x ∉ extendedTieEventUnion A b δ ω K)
    (hB : ∀ j < K, ‖paramSkmIter A b δ ω j x‖ ≤ B) :
    ∀ k ≤ K, DifferentiableAt ℝ (paramSkmIter A b δ ω k) x ∧
      ‖fderiv ℝ (paramSkmIter A b δ ω k) x‖ ≤ ↑k * gradStepConst δ c M B L_A L_b := by
  intro k hk
  induction k with
  | zero =>
    have h0 : paramSkmIter A b δ ω 0 = fun _ ↦ 0 := rfl
    rw [h0]
    simp [differentiableAt_const]
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    obtain ⟨hwk_diff, hwk_norm⟩ := ih hk_lt.le
    have hx_not_k : x ∉ extendedTieEventAt A b δ ω k := fun hmem ↦
      hx_not_tie (Set.mem_biUnion (Finset.mem_range.mpr hk_lt) hmem)
    have hnot_tie_k : ∀ i ∈ ω k, ∀ j ∈ ω k, i ≠ j →
        constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i ≠
          constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) j := fun i hi j hj hij heq ↦
      hx_not_k (Or.inl ⟨i, hi, j, hj, hij, heq⟩)
    have hnot_bd_k : ∀ i ∈ ω k,
        constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) i ≠ 0 := fun i hi heq ↦
      hx_not_k (Or.inr ⟨i, hi, heq⟩)
    by_cases hSk : (ω k).Nonempty
    · set iStar := argmaxResidual (A x) (b x) (ω k) hSk (paramSkmIter A b δ ω k x)
      have hiStar_mem : iStar ∈ ω k := argmaxResidual_mem _ _ _ hSk _
      have hres_cont : ∀ i : p, ContinuousAt
          (fun x' ↦ constraintResidual (A x') (b x') (paramSkmIter A b δ ω k x') i) x := by
        intro i
        have ha_cont : ContinuousAt (fun x' ↦ rowVec (A x') i) x :=
          ((rowVecCLM i).continuous.continuousAt.comp
            (hreg.diff.differentiableAt_A x).continuousAt : ContinuousAt _ x)
        have hb_cont : ContinuousAt (fun x' ↦ (b x').ofLp i) x :=
          ((coordCLM i).continuous.continuousAt.comp
            (hreg.diff.differentiableAt_b x).continuousAt : ContinuousAt _ x)
        exact (ha_cont.inner hwk_diff.continuousAt).sub hb_cont
      have hargmax_ev : ∀ᶠ x' in 𝓝 x,
          argmaxResidual (A x') (b x') (ω k) hSk (paramSkmIter A b δ ω k x') = iStar := by
        have hlt_all : ∀ j ∈ ω k, j ≠ iStar →
            ∀ᶠ x' in 𝓝 x,
              constraintResidual (A x') (b x') (paramSkmIter A b δ ω k x') j <
                constraintResidual (A x') (b x') (paramSkmIter A b δ ω k x') iStar := by
          intro j hj hne
          have hle := le_constraintResidual_argmaxResidual (A x) (b x) (ω k) hSk
            (paramSkmIter A b δ ω k x) hj
          have hne_val := hnot_tie_k j hj iStar hiStar_mem hne
          have hlt_val : constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) j <
              constraintResidual (A x) (b x) (paramSkmIter A b δ ω k x) iStar :=
            lt_of_le_of_ne hle hne_val
          exact (hres_cont j).eventually_lt (hres_cont iStar) hlt_val
        have hfin_ev : ∀ᶠ x' in 𝓝 x, ∀ j ∈ ω k, j ≠ iStar →
            constraintResidual (A x') (b x') (paramSkmIter A b δ ω k x') j <
              constraintResidual (A x') (b x') (paramSkmIter A b δ ω k x') iStar := by
          rw [eventually_all_finset]
          intro j hj
          by_cases hne : j = iStar
          · exact Eventually.of_forall fun _ hne' ↦ False.elim (hne' hne)
          · exact (hlt_all j hj hne).mono fun _ hx' _ ↦ hx'
        filter_upwards [hfin_ev] with x' hx'
        exact argmaxResidual_eq_of_strict_max hSk hiStar_mem hx'
      rcases lt_or_gt_of_ne (hnot_bd_k iStar hiStar_mem) with hneg | hpos
      · have hneg_ev : ∀ᶠ x' in 𝓝 x,
            constraintResidual (A x') (b x') (paramSkmIter A b δ ω k x') iStar < 0 :=
          (hres_cont iStar).eventually_lt continuousAt_const hneg
        have heq_wk : paramSkmIter A b δ ω (k + 1) =ᶠ[𝓝 x] paramSkmIter A b δ ω k := by
          filter_upwards [hargmax_ev, hneg_ev] with x' harg hlt
          rw [paramSkmIter_succ, skmStep_of_nonempty _ _ _ hSk, skmRowStep_def, harg,
            constraintViolation_def, posPart_of_nonpos hlt.le]
          simp
        have hdiff_succ : HasFDerivAt (paramSkmIter A b δ ω (k + 1))
            (fderiv ℝ (paramSkmIter A b δ ω k) x) x :=
          hwk_diff.hasFDerivAt.congr_of_eventuallyEq heq_wk
        refine ⟨hdiff_succ.differentiableAt, ?_⟩
        rw [hdiff_succ.fderiv]
        have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB k hk_lt)
        have hC0 : 0 ≤ gradStepConst δ c M B L_A L_b :=
          gradStepConst_nonneg hreg.step.delta_pos.le hreg.nondeg.c_pos hreg.bound.M_pos.le
            hB0 hreg.diff.L_A_pos.le hreg.diff.L_b_pos.le
        calc ‖fderiv ℝ (paramSkmIter A b δ ω k) x‖
            ≤ ↑k * gradStepConst δ c M B L_A L_b := hwk_norm
          _ ≤ (↑k + 1) * gradStepConst δ c M B L_A L_b := by nlinarith
          _ = ↑(k + 1) * gradStepConst δ c M B L_A L_b := by push_cast; ring
      · have hpos_ev : ∀ᶠ x' in 𝓝 x,
            0 < constraintResidual (A x') (b x') (paramSkmIter A b δ ω k x') iStar :=
          continuousAt_const.eventually_lt (hres_cont iStar) hpos
        have heq_act : paramSkmIter A b δ ω (k + 1) =ᶠ[𝓝 x]
            (fun x' ↦ skmActiveRowStep (paramSkmIter A b δ ω k x') (A x') (b x') δ iStar) := by
          filter_upwards [hargmax_ev, hpos_ev] with x' harg hgt
          rw [paramSkmIter_succ, skmStep_of_nonempty _ _ _ hSk, harg,
            skmActiveRowStep_eq_skmRowStep δ hgt.le]
        have ha_ge : c ≤ ‖rowVec (A x) iStar‖ := hreg.nondeg.norm_rowVec_ge iStar x
        have ha_ne : rowVec (A x) iStar ≠ 0 :=
          norm_ne_zero_iff.mp (lt_of_lt_of_le hreg.nondeg.c_pos ha_ge).ne'
        have hact_fderiv := hasFDerivAt_skmActiveRowStep_param δ iStar
          hwk_diff.hasFDerivAt (hreg.diff.differentiableAt_A x).hasFDerivAt
          (hreg.diff.differentiableAt_b x).hasFDerivAt ha_ne
        have hsucc_fderiv := hact_fderiv.congr_of_eventuallyEq heq_act
        refine ⟨hsucc_fderiv.differentiableAt, ?_⟩
        rw [hsucc_fderiv.fderiv]
        have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB k hk_lt)
        have hM0 : 0 ≤ M := hreg.bound.M_pos.le
        have hc0 : 0 < c := hreg.nondeg.c_pos
        have hδ0 : 0 ≤ δ := hreg.step.delta_pos.le
        have hJA0 : 0 ≤ jacobianBoundA δ c M B := by
          unfold jacobianBoundA
          positivity
        have hW_norm : ‖skmDirectionJacobian δ (rowVec (A x) iStar)‖ ≤ 1 :=
          opNorm_skmDirectionJacobian_le_one hδ0 hreg.step.delta_lt_two.le _
        have hA_norm : ‖skmAJacobian δ (paramSkmIter A b δ ω k x) ((b x).ofLp iStar)
            (A x) iStar‖ ≤ jacobianBoundA δ c M B :=
          opNorm_skmAJacobian_le hδ0 hc0
            (hreg.bound.norm_A_le x) (hreg.bound.norm_b_le x) (hB k hk_lt) ha_ge
        have hb_norm : ‖skmBJacobian δ (rowVec (A x) iStar) iStar‖ ≤ jacobianBoundB δ c :=
          opNorm_skmBJacobian_le hδ0 hc0 ha_ge iStar
        have hterm1 :
            ‖(skmDirectionJacobian δ (rowVec (A x) iStar)).comp
                (fderiv ℝ (paramSkmIter A b δ ω k) x)‖ ≤
              ↑k * gradStepConst δ c M B L_A L_b := by
          calc ‖(skmDirectionJacobian δ (rowVec (A x) iStar)).comp
                  (fderiv ℝ (paramSkmIter A b δ ω k) x)‖
              ≤ ‖skmDirectionJacobian δ (rowVec (A x) iStar)‖ *
                  ‖fderiv ℝ (paramSkmIter A b δ ω k) x‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * (↑k * gradStepConst δ c M B L_A L_b) :=
                mul_le_mul hW_norm hwk_norm (norm_nonneg _) zero_le_one
            _ = ↑k * gradStepConst δ c M B L_A L_b := one_mul _
        have hterm2 :
            ‖(skmAJacobian δ (paramSkmIter A b δ ω k x) ((b x).ofLp iStar) (A x) iStar).comp
                (fderiv ℝ A x)‖ ≤
              jacobianBoundA δ c M B * L_A := by
          calc ‖(skmAJacobian δ (paramSkmIter A b δ ω k x) ((b x).ofLp iStar) (A x) iStar).comp
                  (fderiv ℝ A x)‖
              ≤ ‖skmAJacobian δ (paramSkmIter A b δ ω k x) ((b x).ofLp iStar) (A x) iStar‖ *
                  ‖fderiv ℝ A x‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ jacobianBoundA δ c M B * L_A :=
                mul_le_mul hA_norm (hreg.diff.norm_fderiv_A_le x) (norm_nonneg _) hJA0
        have hterm3 :
            ‖(skmBJacobian δ (rowVec (A x) iStar) iStar).comp (fderiv ℝ b x)‖ ≤
              jacobianBoundB δ c * L_b := by
          calc ‖(skmBJacobian δ (rowVec (A x) iStar) iStar).comp (fderiv ℝ b x)‖
              ≤ ‖skmBJacobian δ (rowVec (A x) iStar) iStar‖ * ‖fderiv ℝ b x‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ jacobianBoundB δ c * L_b :=
                mul_le_mul hb_norm (hreg.diff.norm_fderiv_b_le x) (norm_nonneg _)
                  (div_nonneg hδ0 hc0.le)
        calc ‖(skmDirectionJacobian δ (rowVec (A x) iStar)).comp
                  (fderiv ℝ (paramSkmIter A b δ ω k) x) +
                (skmAJacobian δ (paramSkmIter A b δ ω k x) ((b x).ofLp iStar) (A x) iStar).comp
                  (fderiv ℝ A x) +
                (skmBJacobian δ (rowVec (A x) iStar) iStar).comp (fderiv ℝ b x)‖
            ≤ ‖(skmDirectionJacobian δ (rowVec (A x) iStar)).comp
                  (fderiv ℝ (paramSkmIter A b δ ω k) x) +
                (skmAJacobian δ (paramSkmIter A b δ ω k x) ((b x).ofLp iStar) (A x) iStar).comp
                  (fderiv ℝ A x)‖ +
                ‖(skmBJacobian δ (rowVec (A x) iStar) iStar).comp (fderiv ℝ b x)‖ :=
              norm_add_le _ _
          _ ≤ (‖(skmDirectionJacobian δ (rowVec (A x) iStar)).comp
                  (fderiv ℝ (paramSkmIter A b δ ω k) x)‖ +
                ‖(skmAJacobian δ (paramSkmIter A b δ ω k x) ((b x).ofLp iStar) (A x) iStar).comp
                  (fderiv ℝ A x)‖) +
                ‖(skmBJacobian δ (rowVec (A x) iStar) iStar).comp (fderiv ℝ b x)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ↑k * gradStepConst δ c M B L_A L_b +
                jacobianBoundA δ c M B * L_A + jacobianBoundB δ c * L_b :=
              add_le_add (add_le_add hterm1 hterm2) hterm3
          _ = ↑(k + 1) * gradStepConst δ c M B L_A L_b := by
              unfold gradStepConst
              push_cast
              ring
    · have hSk_empty : ω k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSk
      have hconst : paramSkmIter A b δ ω (k + 1) = paramSkmIter A b δ ω k := by
        ext1 x'
        simp [paramSkmIter_succ, skmStep_def, hSk_empty]
      rw [hconst]
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB k hk_lt)
      have hC0 : 0 ≤ gradStepConst δ c M B L_A L_b :=
        gradStepConst_nonneg hreg.step.delta_pos.le hreg.nondeg.c_pos hreg.bound.M_pos.le
          hB0 hreg.diff.L_A_pos.le hreg.diff.L_b_pos.le
      refine ⟨hwk_diff, hwk_norm.trans ?_⟩
      calc ↑k * gradStepConst δ c M B L_A L_b
          ≤ (↑k + 1) * gradStepConst δ c M B L_A L_b := by nlinarith
        _ = ↑(k + 1) * gradStepConst δ c M B L_A L_b := by push_cast; ring

/-- Helper lemma: for any finite measure $\mu$ on $\Omega$ and any family of functions
$g_\omega : E \to F$ differentiable at $x$, the expected function
$x' \mapsto \int g_\omega(x')\,d\mu$ is differentiable at $x$ with derivative
$\int \nabla_x g_\omega(x)\,d\mu$. -/
private theorem hasFDerivAt_integral_fintype {E F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → E → F) (x : E) (hg : ∀ ω : Ω, DifferentiableAt ℝ (g ω) x) :
    HasFDerivAt (fun x' ↦ ∫ ω, g ω x' ∂μ)
      (∫ ω, fderiv ℝ (g ω) x ∂μ) x := by
  have := Fintype.ofFinite Ω
  have hsum_fderiv : HasFDerivAt (fun x' ↦ ∑ ω : Ω, (μ.real {ω}) • g ω x')
      (∑ ω : Ω, (μ.real {ω}) • fderiv ℝ (g ω) x) x :=
    HasFDerivAt.fun_sum fun ω _ ↦ (hg ω).hasFDerivAt.const_smul (μ.real {ω})
  have heq_fn : (fun x' ↦ ∫ ω, g ω x' ∂μ) = (fun x' ↦ ∑ ω : Ω, (μ.real {ω}) • g ω x') := by
    ext x'
    exact integral_fintype Integrable.of_finite
  have heq_df : (∫ ω, fderiv ℝ (g ω) x ∂μ) = ∑ ω : Ω, (μ.real {ω}) • fderiv ℝ (g ω) x :=
    integral_fintype Integrable.of_finite
  rw [heq_fn, heq_df]
  exact hsum_fderiv

/-- Variance identity and bound for continuous linear maps (`E →L[ℝ] F`):
$\int \|Z(\omega) - \mathbb{E}[Z]\|^2\,d\mu \le (2 D)^2$ and
$\int \|Z(\omega)\|^2\,d\mu \le D^2$ whenever $\|Z(\omega)\| \le D$. -/
private theorem clm_second_moment_and_variance_le {Ω V : Type*}
    [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Z : Ω → V) {D : ℝ} (hZ : ∀ ω : Ω, ‖Z ω‖ ≤ D) :
    (∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ D ^ 2) ∧
    (∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ ≤ (2 * D) ^ 2) := by
  have := Fintype.ofFinite Ω
  have h1 : ∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ D ^ 2 := by
    calc ∫ ω, ‖Z ω‖ ^ 2 ∂μ
        ≤ ∫ _, D ^ 2 ∂μ := integral_mono Integrable.of_finite (integrable_const _)
          fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hZ ω) 2
      _ = D ^ 2 := by simp
  have hmean_norm : ‖∫ ω', Z ω' ∂μ‖ ≤ D := by
    calc ‖∫ ω', Z ω' ∂μ‖
        ≤ ∫ ω', ‖Z ω'‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, D ∂μ := integral_mono Integrable.of_finite (integrable_const _) hZ
      _ = D := by simp
  have h2 : ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ ≤ (2 * D) ^ 2 := by
    calc ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ
        ≤ ∫ _, (2 * D) ^ 2 ∂μ := by
          refine integral_mono Integrable.of_finite (integrable_const _) fun ω ↦ ?_
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖Z ω - ∫ ω', Z ω' ∂μ‖
              ≤ ‖Z ω‖ + ‖∫ ω', Z ω' ∂μ‖ := norm_sub_le _ _
            _ ≤ D + D := add_le_add (hZ ω) hmean_norm
            _ = 2 * D := by ring
      _ = (2 * D) ^ 2 := by simp
  exact ⟨h1, h2⟩

/-- **Theorem 3 (End-to-End Trainability of SKM with Uniform Feasible Bound)**
(`\label{thm:trainability}`, Section 4.3, lines 340–346, and `\label{thm:appendix-trainability}`,
Appendix A.2, lines 256–266 & 311–327):
Under Assumptions 1–5 (`RegularityConditions A b δ c L_A L_b M`) and uniform iterate bound $B$
(guaranteed by Lemma 1 whenever $\mathcal{C}(x)$ contains a uniformly bounded feasible point),
for any finite probability distribution $\mu$ over sampling paths `sample : Ω → ℕ → Finset p`,
Lebesgue-almost every input $x \in \mathbb{R}^{n_{\mathrm{in}}}$ satisfies:
1. **(i) Well-defined Expected Gradient**: $x' \mapsto \mathbb{E}_\omega[W_K(x', \omega)]$ is
   Fréchet differentiable at $x$, and $\|\nabla_x \mathbb{E}_\omega[W_K(x, \omega)]\| \le K C$.
2. **(ii) Finite Gradient Variance**: $\mathbb{E}_\omega[\|\nabla_x W_K(x, \omega)\|^2] \le
   (K C)^2 < \infty$ and
   $\mathbb{E}_\omega[\|\nabla_x W_K(x, \omega) - \mathbb{E}[\nabla_x W_K(x, \omega)]\|^2] \le
   (2 K C)^2 < \infty$.
3. **(iii) Unbiased Gradient Estimation**:
   $$\mathbb{E}_\omega[\nabla_x W_K(x, \omega)] = \nabla_x \mathbb{E}_\omega[W_K(x, \omega)].$$ -/
theorem skm_trainability_with_bound
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p}
    {δ c L_A L_b M B : ℝ}
    (hreg : RegularityConditions A b δ c L_A L_b M)
    (sample : Ω → ℕ → Finset p) (K : ℕ)
    (hB : ∀ x : EuclideanSpace ℝ n_in, ∀ ω : Ω, ∀ j < K,
      ‖paramSkmIter A b δ (sample ω) j x‖ ≤ B) :
    let C := gradStepConst δ c M B L_A L_b
    ∀ᵐ x : EuclideanSpace ℝ n_in ∂volume,
      DifferentiableAt ℝ (fun x' ↦ ∫ ω, paramSkmIter A b δ (sample ω) K x' ∂μ) x ∧
      ‖fderiv ℝ (fun x' ↦ ∫ ω, paramSkmIter A b δ (sample ω) K x' ∂μ) x‖ ≤ ↑K * C ∧
      (∫ ω, ‖fderiv ℝ (paramSkmIter A b δ (sample ω) K) x‖ ^ 2 ∂μ ≤ (↑K * C) ^ 2) ∧
      (∫ ω, ‖fderiv ℝ (paramSkmIter A b δ (sample ω) K) x -
          ∫ ω', fderiv ℝ (paramSkmIter A b δ (sample ω') K) x ∂μ‖ ^ 2 ∂μ ≤ (2 * (↑K * C)) ^ 2) ∧
      (∫ ω, fderiv ℝ (paramSkmIter A b δ (sample ω) K) x ∂μ =
        fderiv ℝ (fun x' ↦ ∫ ω, paramSkmIter A b δ (sample ω) K x' ∂μ) x) := by
  intro C
  have := Fintype.ofFinite Ω
  filter_upwards [ae_not_mem_allPathsExtendedTieEventUnion hreg.tie sample K] with x hx_not_tie
  have hpath (ω : Ω) := differentiableAt_paramSkmIter_and_norm_fderiv_le hreg (sample ω) K
    (hx_not_tie ω) (hB x ω) K le_rfl
  have hdiff_all : ∀ ω : Ω, DifferentiableAt ℝ (paramSkmIter A b δ (sample ω) K) x :=
    fun ω ↦ (hpath ω).1
  have hnorm_all : ∀ ω : Ω, ‖fderiv ℝ (paramSkmIter A b δ (sample ω) K) x‖ ≤ ↑K * C :=
    fun ω ↦ (hpath ω).2
  have hfderiv_int := hasFDerivAt_integral_fintype μ
    (fun ω x' ↦ paramSkmIter A b δ (sample ω) K x') x hdiff_all
  have hmom := clm_second_moment_and_variance_le μ
    (fun ω ↦ fderiv ℝ (paramSkmIter A b δ (sample ω) K) x) hnorm_all
  have hmean_norm : ‖∫ ω, fderiv ℝ (paramSkmIter A b δ (sample ω) K) x ∂μ‖ ≤ ↑K * C := by
    calc ‖∫ ω, fderiv ℝ (paramSkmIter A b δ (sample ω) K) x ∂μ‖
        ≤ ∫ ω, ‖fderiv ℝ (paramSkmIter A b δ (sample ω) K) x‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ↑K * C ∂μ := integral_mono Integrable.of_finite (integrable_const _) hnorm_all
      _ = ↑K * C := by simp
  refine ⟨hfderiv_int.differentiableAt, ?_, hmom.1, hmom.2, ?_⟩
  · rw [hfderiv_int.fderiv]
    exact hmean_norm
  · rw [hfderiv_int.fderiv]

/-- **Theorem 3 (End-to-End Trainability of SKM Algorithm)** (`\label{thm:trainability}`,
Section 4.3, lines 340–346, and `\label{thm:appendix-trainability}`, Appendix A.2, lines 256–266):
Under Assumptions 1–5 (`RegularityConditions A b δ c L_A L_b M`) alone, for any finite probability
distribution $\mu$ over sampling paths `sample : Ω → ℕ → Finset p` and any iteration count $K$,
for Lebesgue-almost every input $x \in \mathbb{R}^{n_{\mathrm{in}}}$:
1. **(i) Well-defined Expected Gradient**: $\mathbb{E}_\omega[W_K(x, \omega)]$ is Fréchet
   differentiable at $x$.
2. **(ii) Finite Gradient Variance**: $\mathbb{E}_\omega[\|\nabla_x W_K(x, \omega)\|^2] \le D_K^2
   < \infty$ and $\mathbb{E}_\omega[\|\nabla_x W_K(x, \omega) -
   \mathbb{E}[\nabla_x W_K(x, \omega)]\|^2] \le (2 D_K)^2 < \infty$ for $D_K = K C$.
3. **(iii) Unbiased Gradient Estimation**:
   $$\mathbb{E}_\omega[\nabla_x W_K(x, \omega)] = \nabla_x \mathbb{E}_\omega[W_K(x, \omega)].$$ -/
theorem skm_trainability
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p}
    {δ c L_A L_b M : ℝ}
    (hreg : RegularityConditions A b δ c L_A L_b M)
    (sample : Ω → ℕ → Finset p) (K : ℕ) :
    let B := horizonIterateBound δ c M K
    let D_K := ↑K * gradStepConst δ c M B L_A L_b
    ∀ᵐ x : EuclideanSpace ℝ n_in ∂volume,
      DifferentiableAt ℝ (fun x' ↦ ∫ ω, paramSkmIter A b δ (sample ω) K x' ∂μ) x ∧
      (∫ ω, ‖fderiv ℝ (paramSkmIter A b δ (sample ω) K) x‖ ^ 2 ∂μ ≤ D_K ^ 2) ∧
      (∫ ω, ‖fderiv ℝ (paramSkmIter A b δ (sample ω) K) x -
          ∫ ω', fderiv ℝ (paramSkmIter A b δ (sample ω') K) x ∂μ‖ ^ 2 ∂μ ≤ (2 * D_K) ^ 2) ∧
      (∫ ω, fderiv ℝ (paramSkmIter A b δ (sample ω) K) x ∂μ =
        fderiv ℝ (fun x' ↦ ∫ ω, paramSkmIter A b δ (sample ω) K x' ∂μ) x) := by
  intro B D_K
  have hB : ∀ x : EuclideanSpace ℝ n_in, ∀ ω : Ω, ∀ j < K,
      ‖paramSkmIter A b δ (sample ω) j x‖ ≤ B := fun x ω j hj ↦
    norm_paramSkmIter_le_horizonBound hreg.nondeg hreg.bound hreg.step.delta_pos.le
      (sample ω) x hj.le
  filter_upwards [skm_trainability_with_bound μ hreg sample K hB] with x hx
  exact ⟨hx.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

/-- **Corollary 1 (End-to-End Differentiability and Unbiased Gradient of Composite Loss)**
(Appendix A.2, lines 329–331, and Section 4.4, Equation 8, line 357):
given an upstream differentiable network $f : \Theta \to \mathbb{R}^{n_{\mathrm{in}}}$ and a
differentiable loss $\mathcal{L} : \mathbb{R}^m \to \mathbb{R}$, at any parameter
$\theta \in \Theta$ where $f$ is differentiable, $x = f(\theta)$ avoids all paths' extended tie
events, and $\mathcal{L}$ is differentiable at $W_K(f(\theta), \omega)$ for every $\omega \in
\Omega$:
1. Every sampled composite loss path $\theta' \mapsto \mathcal{L}(W_K(f(\theta'), \omega))$ is
   differentiable at $\theta$,
2. The expected composite loss $\theta' \mapsto \mathbb{E}_\omega[\mathcal{L}(W_K(f(\theta'),
   \omega))]$ is differentiable at $\theta$,
3. The pathwise loss gradient is square-integrable (finite variance), and
4. The automatic-differentiation estimator is unbiased:
   $$\mathbb{E}_\omega[\nabla_\theta \mathcal{L}(W_K(f(\theta), \omega))] =
     \nabla_\theta \mathbb{E}_\omega[\mathcal{L}(W_K(f(\theta), \omega))].$$ -/
theorem skm_composite_loss_unbiased_gradient
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ n_in → Matrix p m ℝ}
    {b : EuclideanSpace ℝ n_in → EuclideanSpace ℝ p}
    {δ c L_A L_b M : ℝ}
    (hreg : RegularityConditions A b δ c L_A L_b M)
    (sample : Ω → ℕ → Finset p) (K : ℕ)
    (f : Θ → EuclideanSpace ℝ n_in) (loss : EuclideanSpace ℝ m → ℝ)
    (θ : Θ) (hf : DifferentiableAt ℝ f θ)
    (hx_not_tie : ∀ ω : Ω, f θ ∉ extendedTieEventUnion A b δ (sample ω) K)
    (hloss : ∀ ω : Ω, DifferentiableAt ℝ loss (paramSkmIter A b δ (sample ω) K (f θ))) :
    (∀ ω : Ω, DifferentiableAt ℝ (fun θ' ↦ loss (paramSkmIter A b δ (sample ω) K (f θ'))) θ) ∧
    DifferentiableAt ℝ (fun θ' ↦ ∫ ω, loss (paramSkmIter A b δ (sample ω) K (f θ')) ∂μ) θ ∧
    Integrable (fun ω ↦
      ‖fderiv ℝ (fun θ' ↦ loss (paramSkmIter A b δ (sample ω) K (f θ'))) θ‖ ^ 2) μ ∧
    (∫ ω, fderiv ℝ (fun θ' ↦ loss (paramSkmIter A b δ (sample ω) K (f θ'))) θ ∂μ =
      fderiv ℝ (fun θ' ↦ ∫ ω, loss (paramSkmIter A b δ (sample ω) K (f θ')) ∂μ) θ) := by
  have := Fintype.ofFinite Ω
  let B := horizonIterateBound δ c M K
  have hW_diff : ∀ ω : Ω, DifferentiableAt ℝ (paramSkmIter A b δ (sample ω) K) (f θ) := by
    intro ω
    have hB : ∀ j < K, ‖paramSkmIter A b δ (sample ω) j (f θ)‖ ≤ B := fun j hj ↦
      norm_paramSkmIter_le_horizonBound hreg.nondeg hreg.bound hreg.step.delta_pos.le
        (sample ω) (f θ) hj.le
    exact (differentiableAt_paramSkmIter_and_norm_fderiv_le hreg (sample ω) K
      (hx_not_tie ω) hB K le_rfl).1
  have hcomp_diff : ∀ ω : Ω,
      DifferentiableAt ℝ (fun θ' ↦ loss (paramSkmIter A b δ (sample ω) K (f θ'))) θ := by
    intro ω
    exact (hloss ω).comp θ ((hW_diff ω).comp θ hf)
  have hfderiv_int := hasFDerivAt_integral_fintype μ
    (fun ω θ' ↦ loss (paramSkmIter A b δ (sample ω) K (f θ'))) θ hcomp_diff
  refine ⟨hcomp_diff, hfderiv_int.differentiableAt, Integrable.of_finite, ?_⟩
  rw [hfderiv_int.fderiv]

end TrainabilityTheorem

end Papers.arxiv_2512_10461
