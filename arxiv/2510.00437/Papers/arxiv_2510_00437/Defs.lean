module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaokai Chang, Junfeng Yang, Jianchao Bai,
   Jianxiong Cao, "A primal-dual splitting algorithm with convex combination and larger step
   sizes for composite monotone inclusion problems", arXiv:2510.00437,
   https://arxiv.org/abs/2510.00437. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Shared Definitions for `arxiv-2510.00437`

Shared problem formulations, weighted quadratic forms, block operators on `WithLp 2 (H × G)`,
parameter sets $\Theta$ and $\widehat{\Theta}$, the fixed-point operator $T_P$, the basic PDSA
scheme, Algorithms 3.1 and 5.1, and composite convex optimization objects from
Chang–Yang–Bai–Cao (`arXiv:2510.00437`).

All declarations live strictly in `namespace Papers.arxiv_2510_00437`.
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

/-! ### Weighted Inner Products and Quadratic Forms -/

section WeightedForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The $M$-weighted pairing $\langle x, y \rangle_M := \langle x, M y \rangle$ for a bounded
linear operator $M \in \mathcal{B}(E)$. -/
def innerWeighted (M : E →L[ℝ] E) (x y : E) : ℝ :=
  ⟪x, M y⟫_ℝ

/-- Definitional equality for `innerWeighted`. -/
theorem innerWeighted_def (M : E →L[ℝ] E) (x y : E) :
    innerWeighted M x y = ⟪x, M y⟫_ℝ := by
  rfl

/-- Evaluation simp lemma for `innerWeighted`. -/
@[simp]
theorem innerWeighted_apply (M : E →L[ℝ] E) (x y : E) :
    innerWeighted M x y = ⟪x, M y⟫_ℝ := by
  rfl

/-- The $M$-weighted quadratic form $\|x\|_M^2 := \langle x, M x \rangle$ for any bounded linear
operator $M \in \mathcal{B}(E)$, including self-adjoint operators that are not positive definite
(Section 2, p. 4). -/
def quadForm (M : E →L[ℝ] E) (x : E) : ℝ :=
  ⟪x, M x⟫_ℝ

/-- Definitional equality for `quadForm`. -/
theorem quadForm_def (M : E →L[ℝ] E) (x : E) :
    quadForm M x = ⟪x, M x⟫_ℝ := by
  rfl

/-- Evaluation simp lemma for `quadForm`. -/
@[simp]
theorem quadForm_apply (M : E →L[ℝ] E) (x : E) :
    quadForm M x = ⟪x, M x⟫_ℝ := by
  rfl

/-- For a metric operator $M$, `quadForm M x` agrees with `MonotoneOperator.metricNorm M x ^ 2`. -/
theorem quadForm_eq_metricNorm_sq {M : E →L[ℝ] E} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (x : E) :
    quadForm M x = MonotoneOperator.metricNorm M x ^ 2 := by
  exact (MonotoneOperator.metricNorm_sq hM x).symm

/-- `quadForm M 0 = 0`. -/
theorem quadForm_zero (M : E →L[ℝ] E) : quadForm M 0 = 0 := by
  simp

/-- `quadForm M (-x) = quadForm M x`. -/
theorem quadForm_neg (M : E →L[ℝ] E) (x : E) : quadForm M (-x) = quadForm M x := by
  simp

/-- `quadForm` is additive in the operator $M$. -/
theorem quadForm_add (M N : E →L[ℝ] E) (x : E) :
    quadForm (M + N) x = quadForm M x + quadForm N x := by
  simp [inner_add_right]

/-- `quadForm` respects subtraction of operators. -/
theorem quadForm_sub (M N : E →L[ℝ] E) (x : E) :
    quadForm (M - N) x = quadForm M x - quadForm N x := by
  simp [inner_sub_right]

/-- `quadForm` scales homogeneously in the operator $M$. -/
theorem quadForm_smul (c : ℝ) (M : E →L[ℝ] E) (x : E) :
    quadForm (c • M) x = c * quadForm M x := by
  simp [real_inner_smul_right]

/-- `quadForm` of the identity operator is the squared norm. -/
theorem quadForm_id (x : E) :
    quadForm (ContinuousLinearMap.id ℝ E) x = ‖x‖ ^ 2 := by
  simp

end WeightedForms

/-! ### Composite Monotone Inclusion Problem and Primal-Dual Solution Sets -/

section CompositeInclusion

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The primal solution set $\mathcal{P} = \mathrm{zer}(A + K^* B K)$ of Equation (1),
defined via `MonotoneOperator.zeroSet` and `MonotoneOperator.opAdd` (note: `K.adjoint '' B (K x)`
is used directly rather than `MetricResolvent.adjointCompOp` to avoid the private `Perturbation`
vs `Halpern` conflict when co-importing `MetricInverse`). -/
noncomputable def primalSolutions (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) : Set H :=
  MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (fun x ↦ K.adjoint '' B (K x)))

/-- Definitional equality for `primalSolutions`. -/
theorem primalSolutions_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) :
    primalSolutions A B K =
      MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (fun x ↦ K.adjoint '' B (K x))) := by
  rfl

/-- Membership characterization for `primalSolutions`. -/
@[simp]
theorem mem_primalSolutions_iff {A : H → Set H} {B : G → Set G} {K : H →L[ℝ] G} {x : H} :
    x ∈ primalSolutions A B K ↔ ∃ y ∈ B (K x), -K.adjoint y ∈ A x := by
  simp only [primalSolutions_def, MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff,
    Set.mem_image]
  constructor
  · rintro ⟨u, hu, _, ⟨y, hy, rfl⟩, hsum⟩
    have hu_eq : u = -K.adjoint y := eq_neg_of_add_eq_zero_left hsum
    exact ⟨y, hy, hu_eq ▸ hu⟩
  · rintro ⟨y, hy, hA⟩
    exact ⟨-K.adjoint y, hA, K.adjoint y, ⟨y, hy, rfl⟩, neg_add_cancel _⟩

/-- The Attouch–Théra dual operator $y \mapsto -K A^{-1}(-K^* y) + B^{-1}(y)$ (Equation (2)). -/
noncomputable def dualCompositeOp (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) : G → Set G :=
  MonotoneOperator.opAdd (fun y ↦ (-K ·) '' MonotoneOperator.opInv A (-K.adjoint y))
    (MonotoneOperator.opInv B)

/-- The Attouch–Théra dual solution set $\mathcal{D}$ of Equation (2). -/
noncomputable def dualSolutions (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) : Set G :=
  MonotoneOperator.zeroSet (dualCompositeOp A B K)

/-- Definitional equality for `dualSolutions`. -/
theorem dualSolutions_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) :
    dualSolutions A B K = MonotoneOperator.zeroSet (dualCompositeOp A B K) := by
  rfl

/-- Membership characterization for `dualSolutions`. -/
@[simp]
theorem mem_dualSolutions_iff {A : H → Set H} {B : G → Set G} {K : H →L[ℝ] G} {y : G} :
    y ∈ dualSolutions A B K ↔ ∃ x : H, -K.adjoint y ∈ A x ∧ y ∈ B (K x) := by
  simp only [dualSolutions_def, dualCompositeOp, MonotoneOperator.mem_zeroSet_iff,
    MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_opInv_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hxA, rfl⟩, w, hwB, hsum⟩
    have hw_eq : w = K x := by
      have h1 : -K x + w = 0 := hsum
      calc w = w + (-K x + K x) := by simp
        _ = (-K x + w) + K x := by abel
        _ = K x := by rw [h1, zero_add]
    exact ⟨x, hxA, hw_eq ▸ hwB⟩
  · rintro ⟨x, hxA, hxB⟩
    exact ⟨-K x, ⟨x, hxA, rfl⟩, K x, hxB, neg_add_cancel _⟩

/-- The primal-dual solution set
$\Omega := \{(x^\star, y^\star) \in \mathcal{H} \times \mathcal{G} \mid
-K^* y^\star \in A(x^\star) \text{ and } y^\star \in B(K x^\star)\}$ (Equation (8)). -/
noncomputable def primalDualSolutions (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) :
    Set (H × G) :=
  {p | -K.adjoint p.2 ∈ A p.1 ∧ p.2 ∈ B (K p.1)}

/-- Definitional equality for `primalDualSolutions`. -/
theorem primalDualSolutions_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) :
    primalDualSolutions A B K = {p | -K.adjoint p.2 ∈ A p.1 ∧ p.2 ∈ B (K p.1)} := by
  rfl

/-- Membership characterization for `primalDualSolutions`. -/
@[simp]
theorem mem_primalDualSolutions_iff {A : H → Set H} {B : G → Set G} {K : H →L[ℝ] G}
    {p : H × G} :
    p ∈ primalDualSolutions A B K ↔ -K.adjoint p.2 ∈ A p.1 ∧ p.2 ∈ B (K p.1) := by
  rfl

/-- $\Omega \subseteq \mathcal{P} \times \mathcal{D}$ (Section 2, after Equation (8)). -/
theorem primalDualSolutions_subset_prod (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) :
    primalDualSolutions A B K ⊆ primalSolutions A B K ×ˢ dualSolutions A B K := by
  rintro ⟨x, y⟩ hp
  obtain ⟨hxA, hyB⟩ := mem_primalDualSolutions_iff.mp hp
  exact ⟨mem_primalSolutions_iff.mpr ⟨y, hyB, hxA⟩, mem_dualSolutions_iff.mpr ⟨x, hxA, hyB⟩⟩

/-- $\mathcal{P}$ is nonempty iff $\Omega$ is nonempty. -/
theorem primalSolutions_nonempty_iff_primalDualSolutions_nonempty
    (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) :
    (primalSolutions A B K).Nonempty ↔ (primalDualSolutions A B K).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hyB, hxA⟩ := mem_primalSolutions_iff.mp hx
    exact ⟨(x, y), mem_primalDualSolutions_iff.mpr ⟨hxA, hyB⟩⟩
  · rintro ⟨⟨x, y⟩, hp⟩
    obtain ⟨hxA, hyB⟩ := mem_primalDualSolutions_iff.mp hp
    exact ⟨x, mem_primalSolutions_iff.mpr ⟨y, hyB, hxA⟩⟩

/-- $\mathcal{D}$ is nonempty iff $\Omega$ is nonempty. -/
theorem dualSolutions_nonempty_iff_primalDualSolutions_nonempty
    (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) :
    (dualSolutions A B K).Nonempty ↔ (primalDualSolutions A B K).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hxA, hyB⟩ := mem_dualSolutions_iff.mp hy
    exact ⟨(x, y), mem_primalDualSolutions_iff.mpr ⟨hxA, hyB⟩⟩
  · rintro ⟨⟨x, y⟩, hp⟩
    obtain ⟨hxA, hyB⟩ := mem_primalDualSolutions_iff.mp hp
    exact ⟨y, mem_dualSolutions_iff.mpr ⟨x, hxA, hyB⟩⟩

/-- $\mathcal{P} \neq \varnothing \iff \mathcal{D} \neq \varnothing$ (Section 2). -/
theorem primalSolutions_nonempty_iff_dualSolutions_nonempty
    (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) :
    (primalSolutions A B K).Nonempty ↔ (dualSolutions A B K).Nonempty :=
  (primalSolutions_nonempty_iff_primalDualSolutions_nonempty A B K).trans
    (dualSolutions_nonempty_iff_primalDualSolutions_nonempty A B K).symm

end CompositeInclusion

/-! ### Block Operators on `WithLp 2 (H × G)` and Parameter Sets -/

section BlockOperators

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The diagonal block operator
$P = \mathrm{Diag}(\theta I_{\mathcal{H}}, \eta\gamma I_{\mathcal{G}})$
used in Lemma 3.1, Corollary 4.1, and Theorem 5.1. -/
def diagP (θ η γ : ℝ) : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G) :=
  MonotoneOperator.prodMetricOp
    (θ • ContinuousLinearMap.id ℝ H) ((η * γ) • ContinuousLinearMap.id ℝ G)

/-- Definitional equality for `diagP`. -/
theorem diagP_def (θ η γ : ℝ) (z : WithLp 2 (H × G)) :
    diagP θ η γ z = WithLp.toLp 2 (θ • z.ofLp.1, (η * γ) • z.ofLp.2) := by
  rfl

/-- Evaluation simp lemma for `diagP`. -/
@[simp]
theorem diagP_apply (θ η γ : ℝ) (z : WithLp 2 (H × G)) :
    diagP θ η γ z = WithLp.toLp 2 (θ • z.ofLp.1, (η * γ) • z.ofLp.2) := by
  rfl

/-- The operator $\Phi_K := \begin{pmatrix} 2 I & \gamma K^* \\ \gamma K & 2\gamma I \end{pmatrix}$
defined in Proposition 3.1 (Equation `def:Phi`). -/
noncomputable def phiK [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (γ : ℝ) :
    WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G) :=
  ContinuousLinearMap.blockOp ((2 : ℝ) • ContinuousLinearMap.id ℝ H) (γ • K.adjoint)
    (γ • K) ((2 * γ) • ContinuousLinearMap.id ℝ G)

/-- Definitional equality for `phiK`. -/
theorem phiK_def [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (γ : ℝ)
    (z : WithLp 2 (H × G)) :
    phiK K γ z =
      WithLp.toLp 2 ((2 : ℝ) • z.ofLp.1 + γ • K.adjoint z.ofLp.2,
        γ • K z.ofLp.1 + (2 * γ) • z.ofLp.2) := by
  rfl

/-- Evaluation simp lemma for `phiK`. -/
@[simp]
theorem phiK_apply [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (γ : ℝ)
    (z : WithLp 2 (H × G)) :
    phiK K γ z =
      WithLp.toLp 2 ((2 : ℝ) • z.ofLp.1 + γ • K.adjoint z.ofLp.2,
        γ • K z.ofLp.1 + (2 * γ) • z.ofLp.2) := by
  rfl

/-- The nondiagonal block operator
$P = \begin{pmatrix} \theta I & \gamma K^* \\ \gamma K & \eta\gamma I \end{pmatrix}$
from Section 5.2 (Equation `def:P`). -/
noncomputable def nondiagP [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (θ η γ : ℝ) :
    WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G) :=
  ContinuousLinearMap.blockOp (θ • ContinuousLinearMap.id ℝ H) (γ • K.adjoint)
    (γ • K) ((η * γ) • ContinuousLinearMap.id ℝ G)

/-- Definitional equality for `nondiagP`. -/
theorem nondiagP_def [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (θ η γ : ℝ)
    (z : WithLp 2 (H × G)) :
    nondiagP K θ η γ z =
      WithLp.toLp 2 (θ • z.ofLp.1 + γ • K.adjoint z.ofLp.2,
        γ • K z.ofLp.1 + (η * γ) • z.ofLp.2) := by
  rfl

/-- Evaluation simp lemma for `nondiagP`. -/
@[simp]
theorem nondiagP_apply [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (θ η γ : ℝ)
    (z : WithLp 2 (H × G)) :
    nondiagP K θ η γ z =
      WithLp.toLp 2 (θ • z.ofLp.1 + γ • K.adjoint z.ofLp.2,
        γ • K z.ofLp.1 + (η * γ) • z.ofLp.2) := by
  rfl

/-- The operator $Q := M^* (\Phi_K - P) M$ defined in Proposition 3.1 (Equation `def:Q`). -/
noncomputable def qOp [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (γ : ℝ)
    (P M : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)) :
    WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G) :=
  M.adjoint.comp ((phiK K γ - P).comp M)

/-- Definitional equality for `qOp`. -/
theorem qOp_def [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (γ : ℝ)
    (P M : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)) :
    qOp K γ P M = M.adjoint.comp ((phiK K γ - P).comp M) := by
  rfl

/-- Evaluation simp lemma for `qOp`. -/
@[simp]
theorem qOp_apply [CompleteSpace H] [CompleteSpace G] (K : H →L[ℝ] G) (γ : ℝ)
    (P M : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)) (z : WithLp 2 (H × G)) :
    qOp K γ P M z = M.adjoint ((phiK K γ - P) (M z)) := by
  rfl

/-- The parameter set
$\Theta := \{(\theta, \eta, \gamma) \mid \theta \in (0, 2),\, \eta \in (0, 2),\, \gamma > 0,\,
\gamma \|K\|^2 < (2 - \theta)(2 - \eta)\}$ (Equation `def:parameter-set`). -/
def paramSet (K : H →L[ℝ] G) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 2 ∧ p.2.1 ∈ Ioo (0 : ℝ) 2 ∧ 0 < p.2.2 ∧
    p.2.2 * ‖K‖ ^ 2 < (2 - p.1) * (2 - p.2.1)}

/-- Membership characterization for `paramSet`. -/
@[simp]
theorem mem_paramSet_iff {K : H →L[ℝ] G} {θ η γ : ℝ} :
    (θ, η, γ) ∈ paramSet K ↔
      θ ∈ Ioo (0 : ℝ) 2 ∧ η ∈ Ioo (0 : ℝ) 2 ∧ 0 < γ ∧ γ * ‖K‖ ^ 2 < (2 - θ) * (2 - η) := by
  rfl

/-- The parameter set
$\widehat{\Theta} := \{(\theta, \eta, \gamma) \mid \theta \in (0, 2),\, \eta \in (0, 2),\,
\gamma > 0,\, \gamma \|K\|^2 < \theta\eta\}$ (Section 5.2). -/
def paramSetHat (K : H →L[ℝ] G) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 2 ∧ p.2.1 ∈ Ioo (0 : ℝ) 2 ∧ 0 < p.2.2 ∧
    p.2.2 * ‖K‖ ^ 2 < p.1 * p.2.1}

/-- Membership characterization for `paramSetHat`. -/
@[simp]
theorem mem_paramSetHat_iff {K : H →L[ℝ] G} {θ η γ : ℝ} :
    (θ, η, γ) ∈ paramSetHat K ↔
      θ ∈ Ioo (0 : ℝ) 2 ∧ η ∈ Ioo (0 : ℝ) 2 ∧ 0 < γ ∧ γ * ‖K‖ ^ 2 < θ * η := by
  rfl

end BlockOperators

/-! ### Fixed-Point Operator $T_P$ and Primal-Dual Splitting Algorithms -/

section Algorithms

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Auxiliary primal step $x(\mathbf{z}) := J_{\tau A}(v - \tau K^*(\sigma K v - u/\tau))$
from Equation `def:wa`. -/
noncomputable def pdsaX (A : H → Set H) (K : H →L[ℝ] G) (τ σ : ℝ)
    (z : WithLp 2 (H × G)) : H :=
  MonotoneOperator.resolvent A τ (z.ofLp.1 - τ • K.adjoint (σ • K z.ofLp.1 - τ⁻¹ • z.ofLp.2))

/-- Definitional equality for `pdsaX`. -/
theorem pdsaX_def (A : H → Set H) (K : H →L[ℝ] G) (τ σ : ℝ) (z : WithLp 2 (H × G)) :
    pdsaX A K τ σ z =
      MonotoneOperator.resolvent A τ
        (z.ofLp.1 - τ • K.adjoint (σ • K z.ofLp.1 - τ⁻¹ • z.ofLp.2)) := by
  rfl

/-- Auxiliary dual-side resolvent step
$w(\mathbf{z}) := J_{B/\sigma}(K v + K x(\mathbf{z}) - u/\gamma)$ (with $\gamma = \tau\sigma$)
from Equation `def:wb`. -/
noncomputable def pdsaW (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) (τ σ : ℝ)
    (z : WithLp 2 (H × G)) : G :=
  MonotoneOperator.resolvent B σ⁻¹
    (K z.ofLp.1 + K (pdsaX A K τ σ z) - (τ * σ)⁻¹ • z.ofLp.2)

/-- Definitional equality for `pdsaW`. -/
theorem pdsaW_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) (τ σ : ℝ)
    (z : WithLp 2 (H × G)) :
    pdsaW A B K τ σ z =
      MonotoneOperator.resolvent B σ⁻¹
        (K z.ofLp.1 + K (pdsaX A K τ σ z) - (τ * σ)⁻¹ • z.ofLp.2) := by
  rfl

/-- The fixed-point operator
$T_P(\mathbf{z}) := \mathbf{z} + P (x(\mathbf{z}) - v,\, w(\mathbf{z}) - K x(\mathbf{z}))^\top$
defined in Equation `def:T`. -/
noncomputable def pdsaOp (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) (τ σ : ℝ)
    (P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)) (z : WithLp 2 (H × G)) :
    WithLp 2 (H × G) :=
  z + P (WithLp.toLp 2 (pdsaX A K τ σ z - z.ofLp.1, pdsaW A B K τ σ z - K (pdsaX A K τ σ z)))

/-- Definitional equality for `pdsaOp`. -/
theorem pdsaOp_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G) (τ σ : ℝ)
    (P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)) (z : WithLp 2 (H × G)) :
    pdsaOp A B K τ σ P z =
      z + P (WithLp.toLp 2
        (pdsaX A K τ σ z - z.ofLp.1, pdsaW A B K τ σ z - K (pdsaX A K τ σ z))) := by
  rfl

/-- State tuple $(v_n, x_n, z_n, y_n)$ at iteration $n$ of Algorithm 3.1 (`alg-os`). -/
structure PDSAState (H G : Type*) where
  /-- Convex-combination iterate $v_n \in \mathcal{H}$. -/
  v : H
  /-- Primal iterate $x_n \in \mathcal{H}$. -/
  x : H
  /-- Extrapolated primal iterate $z_n \in \mathcal{H}$. -/
  z : H
  /-- Dual iterate $y_n \in \mathcal{G}$. -/
  y : G

/-- One step of Algorithm 3.1 (PDSA with convex combination, Equations `os-z`–`os-y`). -/
noncomputable def pdsaAlgStep (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (s : PDSAState H G) : PDSAState H G :=
  let vNext := θ • s.x + (1 - θ) • s.v
  let xNext := MonotoneOperator.resolvent A τ (vNext - τ • K.adjoint s.y)
  let zNext := xNext + (θ / η) • (xNext - vNext)
  let yNext :=
    s.y + (η * σ) • (K zNext - MonotoneOperator.resolvent B σ⁻¹ (σ⁻¹ • s.y + K xNext))
  ⟨vNext, xNext, zNext, yNext⟩

/-- Definitional equality for `pdsaAlgStep`. -/
theorem pdsaAlgStep_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (s : PDSAState H G) :
    pdsaAlgStep A B K θ η τ σ s =
      let vNext := θ • s.x + (1 - θ) • s.v
      let xNext := MonotoneOperator.resolvent A τ (vNext - τ • K.adjoint s.y)
      let zNext := xNext + (θ / η) • (xNext - vNext)
      ⟨vNext, xNext, zNext,
        s.y + (η * σ) • (K zNext - MonotoneOperator.resolvent B σ⁻¹ (σ⁻¹ • s.y + K xNext))⟩ := by
  rfl

/-- Sequence $\{(v_n, x_n, z_n, y_n)\}_{n \in \mathbb{N}}$ generated by Algorithm 3.1 initialized
with $x_0 = v_0$ and $y_0 \in \mathcal{G}$. -/
noncomputable def pdsaAlgIter (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) : ℕ → PDSAState H G
  | 0 => ⟨x₀, x₀, x₀, y₀⟩
  | n + 1 => pdsaAlgStep A B K θ η τ σ (pdsaAlgIter A B K θ η τ σ x₀ y₀ n)

/-- Initial iterate of `pdsaAlgIter`: $v_0 = x_0$ and $y_0$. -/
@[simp]
theorem pdsaAlgIter_zero (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) :
    pdsaAlgIter A B K θ η τ σ x₀ y₀ 0 = ⟨x₀, x₀, x₀, y₀⟩ := by
  rfl

/-- Successor step of `pdsaAlgIter`. -/
@[simp]
theorem pdsaAlgIter_succ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1) =
      pdsaAlgStep A B K θ η τ σ (pdsaAlgIter A B K θ η τ σ x₀ y₀ n) := by
  rfl

/-- Component update formula for $v_{n+1}$ (Equation `os-z`). -/
theorem pdsaAlgIter_v_succ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).v =
      θ • (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).x +
        (1 - θ) • (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v := by
  rfl

/-- Component update formula for $x_{n+1}$ (Equation `os-x`). -/
theorem pdsaAlgIter_x_succ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).x =
      MonotoneOperator.resolvent A τ
        ((pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).v -
          τ • K.adjoint (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).y) := by
  rfl

/-- Component update formula for $z_{n+1}$ (Equation `os-extra`). -/
theorem pdsaAlgIter_z_succ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).z =
      (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).x +
        (θ / η) • ((pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).x -
          (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).v) := by
  rfl

/-- Component update formula for $y_{n+1}$ (Equation `os-y`). -/
theorem pdsaAlgIter_y_succ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).y =
      (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).y +
        (η * σ) • (K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).z -
          MonotoneOperator.resolvent B σ⁻¹
            (σ⁻¹ • (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).y +
              K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).x)) := by
  rfl

/-- The lifted variable $u_n := \gamma K v_n - \tau y_{n-1}$ (for $n \ge 1$) associated to
Algorithm 3.1 (Section 3.2, before Lemma 3.1). -/
noncomputable def pdsaAlgU (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) : G :=
  (τ * σ) • K (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v -
    τ • (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n - 1)).y

/-- Definitional equality for `pdsaAlgU`. -/
theorem pdsaAlgU_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    pdsaAlgU A B K θ η τ σ x₀ y₀ n =
      (τ * σ) • K (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v -
        τ • (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n - 1)).y := by
  rfl

/-- The lifted iterate $\mathbf{z}_n := (v_n, u_n)^\top \in \mathcal{H} \times \mathcal{G}$
for Algorithm 3.1 (Section 3.2, before Lemma 3.1). -/
noncomputable def pdsaAlgZ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) : WithLp 2 (H × G) :=
  WithLp.toLp 2 ((pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v,
    pdsaAlgU A B K θ η τ σ x₀ y₀ n)

/-- Definitional equality for `pdsaAlgZ`. -/
theorem pdsaAlgZ_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    pdsaAlgZ A B K θ η τ σ x₀ y₀ n =
      WithLp.toLp 2 ((pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v,
        pdsaAlgU A B K θ η τ σ x₀ y₀ n) := by
  rfl

/-- First coordinate of `pdsaAlgZ`. -/
theorem pdsaAlgZ_fst (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    (pdsaAlgZ A B K θ η τ σ x₀ y₀ n).ofLp.1 = (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v := by
  rfl

/-- Second coordinate of `pdsaAlgZ`. -/
theorem pdsaAlgZ_snd (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    (pdsaAlgZ A B K θ η τ σ x₀ y₀ n).ofLp.2 = pdsaAlgU A B K θ η τ σ x₀ y₀ n := by
  rfl

/-- One step of Algorithm 5.1 (Modified PDSA with nondiagonal $P$, Section 5.2). -/
noncomputable def modPdsaStep (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (z : WithLp 2 (H × G)) : WithLp 2 (H × G) :=
  let v := z.ofLp.1
  let u := z.ofLp.2
  let γ := τ * σ
  let x := MonotoneOperator.resolvent A τ (v - τ • K.adjoint (σ • K v - τ⁻¹ • u))
  let w := MonotoneOperator.resolvent B σ⁻¹ (K v + K x - γ⁻¹ • u)
  WithLp.toLp 2
    (v + θ • (x - v) + γ • K.adjoint (w - K x),
     u + γ • K (x - v) + (η * γ) • (w - K x))

/-- Definitional equality for `modPdsaStep`. -/
theorem modPdsaStep_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (z : WithLp 2 (H × G)) :
    modPdsaStep A B K θ η τ σ z =
      WithLp.toLp 2
        (z.ofLp.1 + θ • (pdsaX A K τ σ z - z.ofLp.1) +
            (τ * σ) • K.adjoint (pdsaW A B K τ σ z - K (pdsaX A K τ σ z)),
         z.ofLp.2 + (τ * σ) • K (pdsaX A K τ σ z - z.ofLp.1) +
            (η * (τ * σ)) • (pdsaW A B K τ σ z - K (pdsaX A K τ σ z))) := by
  rfl

/-- Sequence $\{(v_n, u_n)\}_{n \in \mathbb{N}}$ generated by Algorithm 5.1 (`alg-os-imp`). -/
noncomputable def modPdsaIter (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (v₀ : H) (u₀ : G) : ℕ → WithLp 2 (H × G)
  | 0 => WithLp.toLp 2 (v₀, u₀)
  | n + 1 => modPdsaStep A B K θ η τ σ (modPdsaIter A B K θ η τ σ v₀ u₀ n)

/-- Initial iterate of `modPdsaIter`. -/
@[simp]
theorem modPdsaIter_zero (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (v₀ : H) (u₀ : G) :
    modPdsaIter A B K θ η τ σ v₀ u₀ 0 = WithLp.toLp 2 (v₀, u₀) := by
  rfl

/-- Successor step of `modPdsaIter`. -/
@[simp]
theorem modPdsaIter_succ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (v₀ : H) (u₀ : G) (n : ℕ) :
    modPdsaIter A B K θ η τ σ v₀ u₀ (n + 1) =
      modPdsaStep A B K θ η τ σ (modPdsaIter A B K θ η τ σ v₀ u₀ n) := by
  rfl

/-- General basic PDSA scheme (Section 3.1, Equation `bs`): given combination rules
`vRule : H → H → H` and `zRule, ωRule : H → H → H → H`, performs one step with a single
resolvent evaluation each of $J_{\tau A}$ and $J_{B/\sigma}$. -/
noncomputable def basicPdsaStep (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (η τ σ : ℝ) (vRule : H → H → H) (zRule ωRule : H → H → H → H)
    (s : PDSAState H G) : PDSAState H G :=
  let vNext := vRule s.x s.v
  let xNext := MonotoneOperator.resolvent A τ (vNext - τ • K.adjoint s.y)
  let zNext := zRule s.x vNext xNext
  let ωNext := ωRule s.x vNext xNext
  let yNext :=
    s.y + (η * σ) • (K zNext - MonotoneOperator.resolvent B σ⁻¹ (σ⁻¹ • s.y + K ωNext))
  ⟨vNext, xNext, zNext, yNext⟩

/-- Definitional equality for `basicPdsaStep`. -/
theorem basicPdsaStep_def (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (η τ σ : ℝ) (vRule : H → H → H) (zRule ωRule : H → H → H → H)
    (s : PDSAState H G) :
    basicPdsaStep A B K η τ σ vRule zRule ωRule s =
      let vNext := vRule s.x s.v
      let xNext := MonotoneOperator.resolvent A τ (vNext - τ • K.adjoint s.y)
      let zNext := zRule s.x vNext xNext
      let ωNext := ωRule s.x vNext xNext
      ⟨vNext, xNext, zNext,
        s.y + (η * σ) • (K zNext - MonotoneOperator.resolvent B σ⁻¹ (σ⁻¹ • s.y + K ωNext))⟩ := by
  rfl

end Algorithms

/-! ### Composite Convex Optimization Objects (Section 4.3) -/

section CompositeOptimization

/-- The separated objective function $\Phi(x, w) := g(x) + f(w)$ (Section 4.3). -/
noncomputable def compObj {H G : Type*} (g : H → EReal) (f : G → EReal) (x : H) (w : G) : EReal :=
  g x + f w

/-- Evaluation simp lemma for `compObj`. -/
@[simp]
theorem compObj_apply {H G : Type*} (g : H → EReal) (f : G → EReal) (x : H) (w : G) :
    compObj g f x w = g x + f w := by
  rfl

/-- The real-valued objective $\Phi(x, w) = g(x) + f(w)$ for finite-valued arguments. -/
noncomputable def compObjReal {H G : Type*} (g : H → EReal) (f : G → EReal)
    (x : H) (w : G) : ℝ :=
  (g x).toReal + (f w).toReal

/-- Evaluation simp lemma for `compObjReal`. -/
@[simp]
theorem compObjReal_apply {H G : Type*} (g : H → EReal) (f : G → EReal) (x : H) (w : G) :
    compObjReal g f x w = (g x).toReal + (f w).toReal := by
  rfl

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The Lagrangian $\mathcal{L}(x, w, y) := g(x) + f(w) + \langle y, K x - w \rangle$
associated to the constrained problem $\min \{g(x) + f(w) \mid K x - w = 0\}$ (Section 4.3). -/
noncomputable def compLagrangian (K : H →L[ℝ] G) (g : H → EReal) (f : G → EReal)
    (x : H) (w y : G) : EReal :=
  compObj g f x w + ((⟪y, K x - w⟫_ℝ : ℝ) : EReal)

/-- Evaluation simp lemma for `compLagrangian`. -/
@[simp]
theorem compLagrangian_apply (K : H →L[ℝ] G) (g : H → EReal) (f : G → EReal)
    (x : H) (w y : G) :
    compLagrangian K g f x w y = g x + f w + ((⟪y, K x - w⟫_ℝ : ℝ) : EReal) := by
  rfl

/-- Saddle point condition
$\mathcal{L}(x^\star, w^\star, y) \le \mathcal{L}(x^\star, w^\star, y^\star) \le
\mathcal{L}(x, w, y^\star)$ for all $(x, w, y)$ (Section 4.3). -/
def IsLagrangianSaddle (K : H →L[ℝ] G) (g : H → EReal) (f : G → EReal)
    (xStar : H) (wStar yStar : G) : Prop :=
  g xStar ≠ ⊥ ∧ g xStar ≠ ⊤ ∧ f wStar ≠ ⊥ ∧ f wStar ≠ ⊤ ∧
    ∀ x : H, ∀ w y : G,
      compLagrangian K g f xStar wStar y ≤ compLagrangian K g f xStar wStar yStar ∧
        compLagrangian K g f xStar wStar yStar ≤ compLagrangian K g f x w yStar

/-- Characterization simp lemma for `IsLagrangianSaddle`. -/
@[simp]
theorem isLagrangianSaddle_iff {K : H →L[ℝ] G} {g : H → EReal} {f : G → EReal}
    {xStar : H} {wStar yStar : G} :
    IsLagrangianSaddle K g f xStar wStar yStar ↔
      g xStar ≠ ⊥ ∧ g xStar ≠ ⊤ ∧ f wStar ≠ ⊥ ∧ f wStar ≠ ⊤ ∧
        ∀ x : H, ∀ w y : G,
          compLagrangian K g f xStar wStar y ≤ compLagrangian K g f xStar wStar yStar ∧
            compLagrangian K g f xStar wStar yStar ≤ compLagrangian K g f x w yStar := by
  rfl

/-- The primal-dual optimality set
$\widetilde{\Omega} := \{(x^\star, w^\star, y^\star) \mid -K^* y^\star \in \partial g(x^\star),\,
y^\star \in \partial f(w^\star),\, K x^\star = w^\star\}$ (Equation `def:Omega`). -/
noncomputable def saddleSet [CompleteSpace H] [CompleteSpace G]
    (K : H →L[ℝ] G) (g : H → EReal) (f : G → EReal) :
    Set (H × G × G) :=
  {t | -K.adjoint t.2.2 ∈ TauCeti.subdifferential (innerₗ H) g t.1 ∧
    t.2.2 ∈ TauCeti.subdifferential (innerₗ G) f t.2.1 ∧
    K t.1 = t.2.1}

/-- Membership characterization for `saddleSet`. -/
@[simp]
theorem mem_saddleSet_iff [CompleteSpace H] [CompleteSpace G]
    {K : H →L[ℝ] G} {g : H → EReal} {f : G → EReal}
    {xStar : H} {wStar yStar : G} :
    (xStar, wStar, yStar) ∈ saddleSet K g f ↔
      -K.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H) g xStar ∧
      yStar ∈ TauCeti.subdifferential (innerₗ G) f wStar ∧
      K xStar = wStar := by
  rfl

/-- The Lagrangian gap function
$J(x, w, y) := \Phi(x, w) + \langle y, K x - w \rangle - \Phi(x^\star, w^\star)$
(Equation `def:G`). -/
noncomputable def gapFunc (K : H →L[ℝ] G) (g : H → EReal) (f : G → EReal)
    (xStar : H) (wStar : G) (x : H) (w y : G) : ℝ :=
  compObjReal g f x w + ⟪y, K x - w⟫_ℝ - compObjReal g f xStar wStar

/-- Evaluation simp lemma for `gapFunc`. -/
@[simp]
theorem gapFunc_apply (K : H →L[ℝ] G) (g : H → EReal) (f : G → EReal)
    (xStar : H) (wStar : G) (x : H) (w y : G) :
    gapFunc K g f xStar wStar x w y =
      (g x).toReal + (f w).toReal + ⟪y, K x - w⟫_ℝ - ((g xStar).toReal + (f wStar).toReal) := by
  rfl

/-- Ergodic average $\frac{1}{N} \sum_{n=1}^{N} a_n$ of a sequence starting at index $1$
(Theorem 4.3, Equation `thm22`). -/
noncomputable def ergodicAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : ℕ → E) (N : ℕ) : E :=
  ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, a (k + 1)

/-- Definitional equality for `ergodicAvg`. -/
theorem ergodicAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (a : ℕ → E) (N : ℕ) :
    ergodicAvg a N = ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, a (k + 1) := by
  rfl

end CompositeOptimization

end Papers.arxiv_2510_00437
