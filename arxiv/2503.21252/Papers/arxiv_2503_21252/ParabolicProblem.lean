module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger,
   "Multi-fidelity Learning of Reduced Order Models for Parabolic PDE Constrained Optimization",
   arXiv:2503.21252, https://arxiv.org/abs/2503.21252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21252.BochnerTrajectory
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.Optimization.TrustRegion.PolyhedralFace

/-!
# Parameterized Parabolic PDE-Constrained Optimization, Adjoint System, and Galerkin Projection

Formalizes the time-discretized parameterized parabolic PDE-constrained optimization problem,
coercivity and continuity constants, affine parameter decompositions, backward-Euler primal and
adjoint trajectories via Lax–Milgram, the tracking cost functional, the discrete Lagrangian, and
Galerkin subspace projection onto finite-element ($V_h \subset V$) and reduced-basis
($V_{\mathrm{RB}} \subset V_h$) subspaces.

## Main declarations

- `Papers.arxiv_2503_21252.ParabolicProblem`
- `Papers.arxiv_2503_21252.AffineDecomposition`
- `Papers.arxiv_2503_21252.ParabolicProblem.primalTrajectory`,
  `Papers.arxiv_2503_21252.ParabolicProblem.existsUnique_isPrimalSolution`
- `Papers.arxiv_2503_21252.ParabolicProblem.adjointTrajectory`,
  `Papers.arxiv_2503_21252.ParabolicProblem.existsUnique_isAdjointSolution`
- `Papers.arxiv_2503_21252.ParabolicProblem.objectiveVal`,
  `Papers.arxiv_2503_21252.ParabolicProblem.reducedObjective`,
  `Papers.arxiv_2503_21252.ParabolicProblem.discreteLagrangian`
- `Papers.arxiv_2503_21252.ParabolicProblem.toSubspace`

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Section 2 (`sec:problem`):
  `\label{eq:primal_analytic_PDE}`, and the Lagrangian remark.

## Formalization notes

See `Papers/arxiv_2503_21252/README.md` (`## Formalization Notes`) for the $\Delta t$ weight on
the PDE constraint sum in `discreteLagrangian`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2503_21252

/-! ### 1. Parameterized Parabolic Optimal Control Problem -/

/-- A time-discretized parameterized parabolic PDE-constrained optimization problem over a Hilbert
state space `V`, pivot space `L` (modeling $L^2(\Omega)$ via `ι : V →L[ℝ] L`), output Hilbert space
`D`, and $P$-dimensional box parameter domain `Optimization.euclideanBox paramLow paramUp`. -/
structure ParabolicProblem (V L D : Type*) (P K : ℕ)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] where
  /-- Positive terminal time $T > 0$. -/
  T : ℝ
  /-- Positivity of the terminal time $T$. -/
  T_pos : 0 < T
  /-- Positivity of the number of uniform time steps $K > 0$. -/
  K_pos : 0 < K
  /-- Continuous linear Gelfand pivot embedding $\iota : V \to L$ into $L^2(\Omega)$. -/
  ι : V →L[ℝ] L
  /-- Coordinatewise lower parameter bounds $L_j$. -/
  paramLow : Fin P → ℝ
  /-- Coordinatewise upper parameter bounds $U_j$. -/
  paramUp : Fin P → ℝ
  /-- Box nonemptiness condition $L_j \le U_j$ for all $j \in \{1, \dots, P\}$. -/
  paramLow_le : ∀ i, paramLow i ≤ paramUp i
  /-- Parameterized spatial elliptic bilinear form
  $a(\cdot, \cdot; \mu) : V \times V \to \mathbb{R}$. -/
  a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ
  /-- Symmetry of $a(\cdot, \cdot; \mu)$ on $V \times V$. -/
  a_symm : ∀ μ w v, a μ w v = a μ v w
  /-- Parameter-dependent coercivity lower bound $\alpha_{\mathrm{LB}}(\mu) > 0$. -/
  alphaLB : EuclideanSpace ℝ (Fin P) → ℝ
  /-- Strict positivity of $\alpha_{\mathrm{LB}}(\mu)$. -/
  alphaLB_pos : ∀ μ, 0 < alphaLB μ
  /-- Coercivity $\alpha_{\mathrm{LB}}(\mu) \|v\|_V^2 \le a(v, v; \mu)$. -/
  a_coercive : ∀ μ v, alphaLB μ * ‖v‖ ^ 2 ≤ a μ v v
  /-- Parameterized spatial forcing functional $f(\cdot; \mu) \in V'$. -/
  f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V
  /-- Time-dependent scalar forcing modulation $b : \mathbb{R} \to \mathbb{R}$. -/
  b : ℝ → ℝ
  /-- Continuous linear quantity-of-interest operator $F : V \to \mathbb{D}$. -/
  F : V →L[ℝ] D
  /-- Reference target trajectory $(g^k_{\mathrm{ref}})_{k=1}^K$ in $\mathbb{D}$. -/
  gRef : Fin K → D
  /-- Parameter regularization functional $\mathcal{R} : \mathbb{R}^P \to \mathbb{R}$. -/
  reg : EuclideanSpace ℝ (Fin P) → ℝ
  /-- Regularization weight $\lambda \ge 0$. -/
  lam : ℝ
  /-- Nonnegativity of the regularization weight $\lambda$. -/
  lam_nonneg : 0 ≤ lam

namespace ParabolicProblem

variable {V L D : Type*} {P K : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- Uniform temporal step size $\Delta t = T / K > 0$. -/
def dt (prob : ParabolicProblem V L D P K) : ℝ := timeStep prob.T K

theorem dt_def (prob : ParabolicProblem V L D P K) : prob.dt = timeStep prob.T K := by rfl

theorem dt_pos (prob : ParabolicProblem V L D P K) : 0 < prob.dt := by
  rw [dt_def]
  exact timeStep_pos prob.T_pos prob.K_pos

/-- Admissible bounded box parameter domain $\mathcal{P} = \prod_{j=1}^P [L_j, U_j]$. -/
def paramDomain (prob : ParabolicProblem V L D P K) : Set (EuclideanSpace ℝ (Fin P)) :=
  Optimization.euclideanBox prob.paramLow prob.paramUp

theorem paramDomain_def (prob : ParabolicProblem V L D P K) :
    prob.paramDomain = Optimization.euclideanBox prob.paramLow prob.paramUp := by rfl

@[simp, grind =] theorem mem_paramDomain_iff (prob : ParabolicProblem V L D P K)
    {μ : EuclideanSpace ℝ (Fin P)} :
    μ ∈ prob.paramDomain ↔ ∀ i, prob.paramLow i ≤ μ i ∧ μ i ≤ prob.paramUp i := by
  rw [paramDomain_def]
  exact Optimization.mem_euclideanBox_iff

theorem paramDomain_nonempty (prob : ParabolicProblem V L D P K) : prob.paramDomain.Nonempty := by
  rw [paramDomain_def]
  exact Optimization.nonempty_euclideanBox_iff.mpr prob.paramLow_le

theorem isClosed_paramDomain (prob : ParabolicProblem V L D P K) : IsClosed prob.paramDomain := by
  rw [paramDomain_def]
  exact Optimization.isClosed_euclideanBox prob.paramLow prob.paramUp

theorem convex_paramDomain (prob : ParabolicProblem V L D P K) : Convex ℝ prob.paramDomain := by
  rw [paramDomain_def]
  exact Optimization.convex_euclideanBox prob.paramLow prob.paramUp

theorem isCompact_paramDomain (prob : ParabolicProblem V L D P K) : IsCompact prob.paramDomain := by
  rw [paramDomain_def]
  exact Optimization.isCompact_euclideanBox prob.paramLow prob.paramUp

/-! ### 2. Coercivity, Continuity Constants, and Reference Energy Inner Product -/

/-- Exact operator-norm continuity constant $\gamma_a(\mu) = \|a(\cdot, \cdot; \mu)\|$ of the
spatial bilinear form. -/
def continuityConst (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  ‖prob.a μ‖

theorem continuityConst_def (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) :
    prob.continuityConst μ = ‖prob.a μ‖ := by rfl

theorem abs_a_le_continuityConst (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (w v : V) :
    |prob.a μ w v| ≤ prob.continuityConst μ * ‖w‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs, continuityConst_def]
  exact (prob.a μ).le_opNorm₂ w v

/-- Exact Rayleigh coercivity constant $\alpha(\mu) := \inf_{v \neq 0} a(v, v; \mu) / \|v\|_V^2$. -/
def coercivityConst (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  sInf {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = prob.a μ v v / ‖v‖ ^ 2}

theorem coercivityConst_def (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) :
    prob.coercivityConst μ = sInf {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = prob.a μ v v / ‖v‖ ^ 2} := by rfl

/-- On any nontrivial state space $V$, the lower bound $\alpha_{\mathrm{LB}}(\mu)$ satisfies
$0 < \alpha_{\mathrm{LB}}(\mu) \le \alpha(\mu) \le \gamma_a(\mu)$. -/
theorem alphaLB_le_coercivityConst [Nontrivial V] (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.alphaLB μ ≤ prob.coercivityConst μ := by
  rw [coercivityConst_def]
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine le_csInf ⟨prob.a μ v₀ v₀ / ‖v₀‖ ^ 2, v₀, hv₀, rfl⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact (le_div_iff₀ hpos).mpr (prob.a_coercive μ v)

/-- Continuity constant $\gamma_d = \|F\|^2$ of the quadratic output bilinear form
$d(w, v) = \langle F w, F v \rangle_{\mathbb{D}}$. -/
def outputBilinBound (prob : ParabolicProblem V L D P K) : ℝ := ‖prob.F‖ ^ 2

theorem outputBilinBound_def (prob : ParabolicProblem V L D P K) :
    prob.outputBilinBound = ‖prob.F‖ ^ 2 := by rfl

theorem outputBilinBound_nonneg (prob : ParabolicProblem V L D P K) :
    0 ≤ prob.outputBilinBound := by
  rw [outputBilinBound_def]
  exact sq_nonneg _

/-- Output bilinear form $d(w, v) := \langle F w, F v \rangle_{\mathbb{D}}$. -/
def outputBilin (prob : ParabolicProblem V L D P K) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp prob.F prob.F

@[simp, grind =] theorem outputBilin_apply (prob : ParabolicProblem V L D P K) (w v : V) :
    prob.outputBilin w v = ⟪prob.F w, prob.F v⟫_ℝ := by rfl

theorem outputBilin_symm (prob : ParabolicProblem V L D P K) (w v : V) :
    prob.outputBilin w v = prob.outputBilin v w := by
  rw [outputBilin_apply, outputBilin_apply]
  exact real_inner_comm _ _

theorem abs_outputBilin_le (prob : ParabolicProblem V L D P K) (w v : V) :
    |prob.outputBilin w v| ≤ prob.outputBilinBound * ‖w‖ * ‖v‖ := by
  rw [outputBilin_apply, outputBilinBound_def]
  calc |⟪prob.F w, prob.F v⟫_ℝ|
      ≤ ‖prob.F w‖ * ‖prob.F v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖prob.F‖ * ‖w‖) * (‖prob.F‖ * ‖v‖) :=
        mul_le_mul (prob.F.le_opNorm w) (prob.F.le_opNorm v) (norm_nonneg _) (by positivity)
    _ = ‖prob.F‖ ^ 2 * ‖w‖ * ‖v‖ := by ring

/-- Output linear forcing functional
$l^k(v) := -2 \langle F v, g^k_{\mathrm{ref}} \rangle_{\mathbb{D}}$. -/
def outputLinear (prob : ParabolicProblem V L D P K) (k : Fin K) : StrongDual ℝ V :=
  (-2 : ℝ) • ((innerSL ℝ (prob.gRef k)).comp prob.F)

@[simp, grind =] theorem outputLinear_apply (prob : ParabolicProblem V L D P K) (k : Fin K)
    (v : V) : prob.outputLinear k v = -2 * ⟪prob.F v, prob.gRef k⟫_ℝ := by
  simp only [outputLinear, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_comm]

/-- For any fixed reference parameter $\bar{\mu}$, the symmetric coercive bilinear form
$a(\cdot, \cdot; \bar{\mu})$ defines a genuine real inner product core on $V$ equivalent to the
ambient Hilbert norm. -/
@[instance_reducible]
def energyInnerCore (prob : ParabolicProblem V L D P K) (μBar : EuclideanSpace ℝ (Fin P)) :
    InnerProductSpace.Core ℝ V where
  inner w v := prob.a μBar w v
  conj_inner_symm w v := by simp [prob.a_symm μBar v w]
  re_inner_nonneg v := by
    simp only [RCLike.re_to_real]
    exact (mul_nonneg (prob.alphaLB_pos μBar).le (sq_nonneg ‖v‖)).trans (prob.a_coercive μBar v)
  add_left u v w := by simp
  smul_left u v r := by simp
  definite v hv := by
    have hle := prob.a_coercive μBar v
    rw [hv] at hle
    have hsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (prob.alphaLB_pos μBar)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖v‖)))

/-! ### 3. Primal and Adjoint Time-Discretized Trajectories -/

/-- Single-step backward-Euler bilinear form
$B_\mu(u, v) := \frac{1}{\Delta t} \langle \iota u, \iota v \rangle_L + a(u, v; \mu)$. -/
def stepForm (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (prob.dt⁻¹) • (prob.ι.gelfandDual.comp prob.ι) + prob.a μ

theorem stepForm_def (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) :
    prob.stepForm μ = (prob.dt⁻¹) • (prob.ι.gelfandDual.comp prob.ι) + prob.a μ := by rfl

@[simp, grind =] theorem stepForm_apply (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u v : V) :
    prob.stepForm μ u v = prob.dt⁻¹ * ⟪prob.ι u, prob.ι v⟫_ℝ + prob.a μ u v := by
  simp only [stepForm, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply, smul_eq_mul]

theorem stepForm_symm (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (u v : V) : prob.stepForm μ u v = prob.stepForm μ v u := by
  simp only [stepForm_apply, real_inner_comm, prob.a_symm]

/-- Coercivity of the backward-Euler step form with constant $\alpha_{\mathrm{LB}}(\mu) > 0$. -/
theorem isCoercive_stepForm (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) : IsCoercive (prob.stepForm μ) := by
  refine ⟨prob.alphaLB μ, prob.alphaLB_pos μ, fun v ↦ ?_⟩
  rw [stepForm_apply, real_inner_self_eq_norm_sq]
  have h1 : 0 ≤ prob.dt⁻¹ * ‖prob.ι v‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr prob.dt_pos.le) (sq_nonneg _)
  calc prob.alphaLB μ * ‖v‖ * ‖v‖ = prob.alphaLB μ * ‖v‖ ^ 2 := by ring
    _ ≤ prob.a μ v v := prob.a_coercive μ v
    _ ≤ prob.dt⁻¹ * ‖prob.ι v‖ ^ 2 + prob.a μ v v := le_add_of_nonneg_left h1

/-- Pivot mass functional
$v \mapsto \frac{1}{\Delta t} \langle \iota u_{\mathrm{prev}}, \iota v \rangle_L$. -/
def massFunctional (prob : ParabolicProblem V L D P K) (uPrev : V) : StrongDual ℝ V :=
  (prob.dt⁻¹) • ((prob.ι.gelfandDual.comp prob.ι) uPrev)

theorem massFunctional_def (prob : ParabolicProblem V L D P K) (uPrev : V) :
    prob.massFunctional uPrev = (prob.dt⁻¹) • ((prob.ι.gelfandDual.comp prob.ι) uPrev) := by rfl

@[simp, grind =] theorem massFunctional_apply (prob : ParabolicProblem V L D P K)
    (uPrev v : V) :
    prob.massFunctional uPrev v = prob.dt⁻¹ * ⟪prob.ι uPrev, prob.ι v⟫_ℝ := by
  simp only [massFunctional, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.gelfandDual_apply, smul_eq_mul]

/-- Right-hand side functional at backward-Euler primal step $k$. -/
def primalStepRhs (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin K) (uPrev : V) : StrongDual ℝ V :=
  prob.b (gridTime prob.T K (k.val + 1)) • prob.f μ + prob.massFunctional uPrev

theorem primalStepRhs_def (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin K) (uPrev : V) :
    prob.primalStepRhs μ k uPrev =
      prob.b (gridTime prob.T K (k.val + 1)) • prob.f μ + prob.massFunctional uPrev := by rfl

@[simp, grind =] theorem primalStepRhs_apply (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (k : Fin K) (uPrev v : V) :
    prob.primalStepRhs μ k uPrev v =
      prob.b (gridTime prob.T K (k.val + 1)) * prob.f μ v +
        prob.dt⁻¹ * ⟪prob.ι uPrev, prob.ι v⟫_ℝ := by
  simp [primalStepRhs, smul_eq_mul]

/-- Unique solution of a single backward-Euler primal step via Lax–Milgram. -/
def solvePrimalStep (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin K) (uPrev : V) : V :=
  (prob.isCoercive_stepForm μ).solutionOfFunctional (prob.primalStepRhs μ k uPrev)

theorem solvePrimalStep_def (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin K) (uPrev : V) :
    prob.solvePrimalStep μ k uPrev =
      (prob.isCoercive_stepForm μ).solutionOfFunctional (prob.primalStepRhs μ k uPrev) := by rfl

theorem stepForm_solvePrimalStep (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (k : Fin K) (uPrev v : V) :
    prob.stepForm μ (prob.solvePrimalStep μ k uPrev) v = prob.primalStepRhs μ k uPrev v := by
  rw [solvePrimalStep_def]
  exact (prob.isCoercive_stepForm μ).apply_solutionOfFunctional_eq (prob.primalStepRhs μ k uPrev) v

/-- Inductive forward-in-time primal sequence on $\mathbb{N}$ (held constant after step $K$). -/
def primalSeq (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) : ℕ → V
  | 0 => 0
  | k + 1 =>
    if hk : k < K then
      prob.solvePrimalStep μ ⟨k, hk⟩ (prob.primalSeq μ k)
    else
      prob.primalSeq μ k

@[simp] theorem primalSeq_zero (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) : prob.primalSeq μ 0 = 0 := by rfl

theorem primalSeq_succ_of_lt (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) {k : ℕ} (hk : k < K) :
    prob.primalSeq μ (k + 1) = prob.solvePrimalStep μ ⟨k, hk⟩ (prob.primalSeq μ k) := by
  rw [primalSeq, dite_eq_left hk]

theorem primalSeq_succ_of_not_lt (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) {k : ℕ} (hk : ¬ k < K) :
    prob.primalSeq μ (k + 1) = prob.primalSeq μ k := by
  rw [primalSeq, dite_eq_right hk]

/-- Primal solution trajectory $u(\mu) \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ defining the
primal solution operator $A^{\mathrm{pr}}(\mu) = u(\mu)$. -/
def primalTrajectory (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P)) :
    BochnerPrimal V K where
  val i := prob.primalSeq μ i.val
  zero_at_start := rfl

@[simp] theorem primalTrajectory_val (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (i : Fin (K + 1)) :
    (prob.primalTrajectory μ).val i = prob.primalSeq μ i.val := by rfl

/-- Variational predicate characterizing a primal trajectory
$u \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ solving the time-discretized parabolic PDE. -/
def IsPrimalSolution (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (u : BochnerPrimal V K) : Prop :=
  ∀ (k : Fin K) (v : V),
    prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι v⟫_ℝ + prob.a μ (u.step k) v =
      prob.b (gridTime prob.T K (k.val + 1)) * prob.f μ v

@[simp, grind =] theorem isPrimalSolution_iff (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) :
    prob.IsPrimalSolution μ u ↔
      ∀ (k : Fin K) (v : V),
        prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι v⟫_ℝ + prob.a μ (u.step k) v =
          prob.b (gridTime prob.T K (k.val + 1)) * prob.f μ v := by rfl

theorem isPrimalSolution_iff_stepForm (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) :
    prob.IsPrimalSolution μ u ↔
      ∀ (k : Fin K) (v : V),
        prob.stepForm μ (u.step k) v = prob.primalStepRhs μ k (u.prevStep k) v := by
  rw [isPrimalSolution_iff]
  refine forall₂_congr fun k v ↦ ?_
  rw [stepForm_apply, primalStepRhs_apply, map_sub, inner_sub_left, mul_sub]
  constructor <;> intro h <;> linarith

/-- `prob.primalTrajectory μ` satisfies the time-discretized primal parabolic PDE. -/
theorem isPrimalSolution_primalTrajectory (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.IsPrimalSolution μ (prob.primalTrajectory μ) := by
  rw [isPrimalSolution_iff_stepForm]
  intro k v
  change prob.stepForm μ (prob.primalSeq μ (k.val + 1)) v =
    prob.primalStepRhs μ k (prob.primalSeq μ k.val) v
  rw [prob.primalSeq_succ_of_lt μ k.isLt]
  exact prob.stepForm_solvePrimalStep μ k (prob.primalSeq μ k.val) v

/-- Uniqueness of the primal trajectory solving the time-discretized parabolic PDE. -/
theorem eq_primalTrajectory_of_isPrimalSolution (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) {u : BochnerPrimal V K}
    (hu : prob.IsPrimalSolution μ u) : u = prob.primalTrajectory μ := by
  rw [isPrimalSolution_iff_stepForm] at hu
  ext ⟨i, hi⟩
  induction i with
  | zero =>
    change u.val 0 = prob.primalSeq μ 0
    rw [u.zero_at_start, primalSeq_zero]
  | succ i ih =>
    have hiK : i < K := Nat.lt_of_succ_lt_succ hi
    have hprev : u.val ⟨i, Nat.lt_of_lt_of_le hiK (Nat.le_succ K)⟩ = prob.primalSeq μ i :=
      ih (Nat.lt_of_lt_of_le hiK (Nat.le_succ K))
    have hstep := hu ⟨i, hiK⟩
    simp only [BochnerPrimal.step_def, BochnerPrimal.prevStep_def] at hstep
    have heq : u.val ⟨i + 1, hi⟩ =
        prob.solvePrimalStep μ ⟨i, hiK⟩
          (u.val ⟨i, Nat.lt_of_lt_of_le hiK (Nat.le_succ K)⟩) :=
      (prob.isCoercive_stepForm μ).eq_solutionOfFunctional hstep
    rw [primalTrajectory_val, prob.primalSeq_succ_of_lt μ hiK]
    change u.val ⟨i + 1, hi⟩ = _
    rw [heq, hprev]

/-- Well-posedness of the primal problem: for every $\mu$, there exists a unique primal trajectory
$u(\mu) \in Q^{\mathrm{pr}}_{\Delta t}(0,T;V)$ solving the time-discretized parabolic PDE. -/
theorem existsUnique_isPrimalSolution (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) :
    ∃! u : BochnerPrimal V K, prob.IsPrimalSolution μ u :=
  ⟨prob.primalTrajectory μ, prob.isPrimalSolution_primalTrajectory μ,
    fun _ hu ↦ prob.eq_primalTrajectory_of_isPrimalSolution μ hu⟩

/-- Adjoint right-hand side functional at step $k$. -/
def adjointStepRhs (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (k : Fin K) (pNext : V) : StrongDual ℝ V :=
  (2 : ℝ) • (prob.outputBilin (u.step k)) + prob.outputLinear k + prob.massFunctional pNext

@[simp, grind =] theorem adjointStepRhs_apply (prob : ParabolicProblem V L D P K)
    (u : BochnerPrimal V K) (k : Fin K) (pNext v : V) :
    prob.adjointStepRhs u k pNext v =
      2 * prob.outputBilin (u.step k) v + prob.outputLinear k v +
        prob.dt⁻¹ * ⟪prob.ι v, prob.ι pNext⟫_ℝ := by
  simp only [adjointStepRhs, add_apply, smul_apply,
    smul_eq_mul, massFunctional_apply, real_inner_comm]

/-- Single backward-in-time adjoint step via Lax–Milgram. -/
def solveAdjointStep (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (u : BochnerPrimal V K) (k : Fin K) (pNext : V) : V :=
  (prob.isCoercive_stepForm μ).flip.solutionOfFunctional (prob.adjointStepRhs u k pNext)

theorem stepForm_solveAdjointStep (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) (k : Fin K) (pNext v : V) :
    prob.stepForm μ v (prob.solveAdjointStep μ u k pNext) = prob.adjointStepRhs u k pNext v :=
  (prob.isCoercive_stepForm μ).flip.apply_solutionOfFunctional_eq (prob.adjointStepRhs u k pNext) v

/-- Backward-in-time adjoint sequence indexed by distance $m$ from terminal step $K$. -/
def adjointBackSeq (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (u : BochnerPrimal V K) : ℕ → V
  | 0 => 0
  | m + 1 =>
    if hm : m < K then
      prob.solveAdjointStep μ u ⟨K - 1 - m, by omega⟩ (prob.adjointBackSeq μ u m)
    else
      prob.adjointBackSeq μ u m

/-- Adjoint trajectory $p(u; \mu) \in Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$ associated to a primal
trajectory $u$. -/
def adjointTrajectory (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (u : BochnerPrimal V K) : BochnerAdjoint V K where
  val i := prob.adjointBackSeq μ u (K - i.val)
  zero_at_end := by simp [adjointBackSeq]

@[simp] theorem adjointTrajectory_val (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) (i : Fin (K + 1)) :
    (prob.adjointTrajectory μ u).val i = prob.adjointBackSeq μ u (K - i.val) := by rfl

/-- Variational predicate characterizing an adjoint trajectory
$p \in Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$ associated to $u$. -/
def IsAdjointSolution (prob : ParabolicProblem V L D P K) (μ : EuclideanSpace ℝ (Fin P))
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) : Prop :=
  ∀ (k : Fin K) (v : V),
    prob.dt⁻¹ * ⟪prob.ι v, prob.ι (p.step k - p.nextStep k)⟫_ℝ + prob.a μ v (p.step k) =
      2 * prob.outputBilin (u.step k) v + prob.outputLinear k v

@[simp, grind =] theorem isAdjointSolution_iff (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) (p : BochnerAdjoint V K) :
    prob.IsAdjointSolution μ u p ↔
      ∀ (k : Fin K) (v : V),
        prob.dt⁻¹ * ⟪prob.ι v, prob.ι (p.step k - p.nextStep k)⟫_ℝ + prob.a μ v (p.step k) =
          2 * prob.outputBilin (u.step k) v + prob.outputLinear k v := by rfl

theorem isAdjointSolution_iff_stepForm (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) (p : BochnerAdjoint V K) :
    prob.IsAdjointSolution μ u p ↔
      ∀ (k : Fin K) (v : V),
        prob.stepForm μ v (p.step k) = prob.adjointStepRhs u k (p.nextStep k) v := by
  rw [isAdjointSolution_iff]
  refine forall₂_congr fun k v ↦ ?_
  rw [stepForm_apply, adjointStepRhs_apply, map_sub, inner_sub_right, mul_sub]
  constructor <;> intro h <;> linarith

/-- `prob.adjointTrajectory μ u` satisfies the backward-in-time adjoint PDE associated to `u`. -/
theorem isAdjointSolution_adjointTrajectory (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) :
    prob.IsAdjointSolution μ u (prob.adjointTrajectory μ u) := by
  rw [isAdjointSolution_iff_stepForm]
  intro k v
  have hk_lt : K - k.val - 1 < K := by omega
  have heq : K - k.val = (K - k.val - 1) + 1 := by omega
  have heq_succ : K - (k.val + 1) = K - k.val - 1 := by omega
  change prob.stepForm μ v (prob.adjointBackSeq μ u (K - k.val)) =
    prob.adjointStepRhs u k (prob.adjointBackSeq μ u (K - (k.val + 1))) v
  rw [heq, adjointBackSeq, dite_eq_left hk_lt, heq_succ]
  have hidx : (⟨K - 1 - (K - k.val - 1), by omega⟩ : Fin K) = k := by
    apply Fin.ext
    change K - 1 - (K - k.val - 1) = k.val
    omega
  rw [hidx]
  exact prob.stepForm_solveAdjointStep μ u k _ v

/-- Uniqueness of the adjoint trajectory solving the backward-in-time adjoint PDE. -/
theorem eq_adjointTrajectory_of_isAdjointSolution (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) {p : BochnerAdjoint V K}
    (hp : prob.IsAdjointSolution μ u p) : p = prob.adjointTrajectory μ u := by
  rw [isAdjointSolution_iff_stepForm] at hp
  have hind : ∀ m (hm : m ≤ K),
      p.val ⟨K - m, by omega⟩ = prob.adjointBackSeq μ u m := by
    intro m
    induction m with
    | zero =>
      intro _
      have hlast : (⟨K - 0, by omega⟩ : Fin (K + 1)) = Fin.last K := by ext; simp
      rw [hlast, p.zero_at_end, adjointBackSeq]
    | succ m ih =>
      intro hm
      have hm_lt : m < K := hm
      have hprev := ih hm_lt.le
      let k : Fin K := ⟨K - 1 - m, by omega⟩
      have hk_cast : k.castSucc = (⟨K - (m + 1), by omega⟩ : Fin (K + 1)) := by
        apply Fin.ext; change K - 1 - m = K - (m + 1); omega
      have hk_succ : k.succ = (⟨K - m, by omega⟩ : Fin (K + 1)) := by
        apply Fin.ext; change (K - 1 - m) + 1 = K - m; omega
      have hstep := hp k
      simp only [BochnerAdjoint.step_def, BochnerAdjoint.nextStep_def] at hstep
      have hsol := (prob.isCoercive_stepForm μ).flip.eq_solutionOfFunctional fun v ↦ by
        simpa only [ContinuousLinearMap.flip_apply] using hstep v
      rw [adjointBackSeq, dite_eq_left hm_lt, ← hk_cast]
      change p.val k.castSucc = _
      rw [hsol]
      simp only [solveAdjointStep, k, hk_succ, hprev]
  ext ⟨i, hi⟩
  have h1 := hind (K - i) (by omega)
  have hidx : (⟨K - (K - i), by omega⟩ : Fin (K + 1)) = ⟨i, hi⟩ := by
    apply Fin.ext; change K - (K - i) = i; omega
  rw [hidx] at h1
  exact h1

/-- Well-posedness of the adjoint problem: for every $\mu$ and $u$, there exists a unique adjoint
trajectory $p(u; \mu) \in Q^{\mathrm{ad}}_{\Delta t}(0,T;V)$. -/
theorem existsUnique_isAdjointSolution (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) (u : BochnerPrimal V K) :
    ∃! p : BochnerAdjoint V K, prob.IsAdjointSolution μ u p :=
  ⟨prob.adjointTrajectory μ u, prob.isAdjointSolution_adjointTrajectory μ u,
    fun _ hp ↦ prob.eq_adjointTrajectory_of_isAdjointSolution μ u hp⟩

/-! ### 4. Objective Functional, Discrete Lagrangian, and Galerkin Subspace Projection -/

/-- Least-squares tracking objective functional
$J(u; \mu) = \Delta t \sum_{k=1}^K \|F(u^k) - g^k_{\mathrm{ref}}\|_{\mathbb{D}}^2
+ \lambda \mathcal{R}(\mu)$. -/
def objectiveVal (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  prob.dt * ∑ k : Fin K, ‖prob.F (u.step k) - prob.gRef k‖ ^ 2 + prob.lam * prob.reg μ

theorem objectiveVal_def (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.objectiveVal u μ =
      prob.dt * ∑ k : Fin K, ‖prob.F (u.step k) - prob.gRef k‖ ^ 2 + prob.lam * prob.reg μ := by rfl

/-- Expanded quadratic representation of $J(u; \mu)$ in terms of $d$ and $l^k$. -/
theorem objectiveVal_eq_expanded (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.objectiveVal u μ =
      prob.dt * ∑ k : Fin K,
        (prob.outputBilin (u.step k) (u.step k) + prob.outputLinear k (u.step k) +
          ⟪prob.gRef k, prob.gRef k⟫_ℝ) + prob.lam * prob.reg μ := by
  rw [objectiveVal_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_sub_sq_real, outputBilin_apply, outputLinear_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Reduced parameter-to-objective functional $\mathcal{J}(\mu) := J(u(\mu); \mu)$. -/
def reducedObjective (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  prob.objectiveVal (prob.primalTrajectory μ) μ

theorem reducedObjective_def (prob : ParabolicProblem V L D P K)
    (μ : EuclideanSpace ℝ (Fin P)) :
    prob.reducedObjective μ = prob.objectiveVal (prob.primalTrajectory μ) μ := by rfl

/-- Discrete Lagrangian $\mathcal{L}(u, \mu, p)$ including the $\Delta t$ weight on the PDE
constraint sum:
$\mathcal{L}(u, \mu, p) = J(u; \mu) + \Delta t \sum_{k=1}^K \bigl(b(t^k) f(p^k; \mu)
- a(u^k, p^k; \mu) - \frac{1}{\Delta t} \langle \iota(u^k - u^{k-1}), \iota p^k \rangle_L\bigr)$.
-/
def discreteLagrangian (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) (p : BochnerAdjoint V K) : ℝ :=
  prob.objectiveVal u μ +
    prob.dt * ∑ k : Fin K,
      (prob.b (gridTime prob.T K (k.val + 1)) * prob.f μ (p.step k) -
        prob.a μ (u.step k) (p.step k) -
        prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι (p.step k)⟫_ℝ)

theorem discreteLagrangian_def (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) (p : BochnerAdjoint V K) :
    prob.discreteLagrangian u μ p =
      prob.objectiveVal u μ +
        prob.dt * ∑ k : Fin K,
          (prob.b (gridTime prob.T K (k.val + 1)) * prob.f μ (p.step k) -
            prob.a μ (u.step k) (p.step k) -
            prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι (p.step k)⟫_ℝ) := by rfl

/-- Along any primal solution $u$, the discrete Lagrangian equals $J(u; \mu)$ for all $p$. -/
theorem discreteLagrangian_eq_objectiveVal_of_isPrimalSolution
    (prob : ParabolicProblem V L D P K) {μ : EuclideanSpace ℝ (Fin P)}
    {u : BochnerPrimal V K} (hu : prob.IsPrimalSolution μ u) (p : BochnerAdjoint V K) :
    prob.discreteLagrangian u μ p = prob.objectiveVal u μ := by
  rw [isPrimalSolution_iff] at hu
  rw [discreteLagrangian_def]
  have hzero : ∑ k : Fin K,
      (prob.b (gridTime prob.T K (k.val + 1)) * prob.f μ (p.step k) -
        prob.a μ (u.step k) (p.step k) -
        prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι (p.step k)⟫_ℝ) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    linarith [hu k (p.step k)]
  rw [hzero, mul_zero, add_zero]

/-- Discrete summation-by-parts identity between primal differences $u^k - u^{k-1}$ ($u^0 = 0$)
and adjoint differences $p^k - p^{k+1}$ ($p^{K+1} = 0$). -/
theorem sum_inner_primalDiff_eq_sum_inner_adjointDiff (prob : ParabolicProblem V L D P K)
    (u : BochnerPrimal V K) (p : BochnerAdjoint V K) :
    ∑ k : Fin K, ⟪prob.ι (u.step k - u.prevStep k), prob.ι (p.step k)⟫_ℝ =
      ∑ k : Fin K, ⟪prob.ι (u.step k), prob.ι (p.step k - p.nextStep k)⟫_ℝ := by
  simp_rw [map_sub, inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  have hshift :
      ∑ k : Fin K, ⟪prob.ι (u.prevStep k), prob.ι (p.step k)⟫_ℝ =
        ∑ k : Fin K, ⟪prob.ι (u.step k), prob.ι (p.nextStep k)⟫_ℝ := by
    let g : Fin (K + 1) → ℝ := fun j ↦ ⟪prob.ι (u.val j), prob.ι (p.val j)⟫_ℝ
    have hg0 : g 0 = 0 := by simp [g, u.zero_at_start]
    have hglast : g (Fin.last K) = 0 := by simp [g, p.zero_at_end]
    have hL : ∑ k : Fin K, ⟪prob.ι (u.prevStep k), prob.ι (p.step k)⟫_ℝ =
        ∑ k : Fin K, g k.castSucc := rfl
    have hR : ∑ k : Fin K, ⟪prob.ι (u.step k), prob.ι (p.nextStep k)⟫_ℝ =
        ∑ k : Fin K, g k.succ := rfl
    have hsum1 : (∑ j : Fin (K + 1), g j) = (∑ k : Fin K, g k.castSucc) + g (Fin.last K) :=
      Fin.sum_univ_castSucc g
    have hsum2 : (∑ j : Fin (K + 1), g j) = g 0 + ∑ k : Fin K, g k.succ :=
      Fin.sum_univ_succ g
    rw [hL, hR]
    linarith
  linarith

/-- Galerkin projection of `ParabolicProblem` onto a closed subspace `W : Submodule ℝ V`
(modeling both the finite-element FOM subspace $V_h \subset V$ and the reduced-basis ROM subspace
$V_{\mathrm{RB}} \subset V_h$). -/
def toSubspace (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V) [CompleteSpace W] :
    ParabolicProblem W L D P K where
  T := prob.T
  T_pos := prob.T_pos
  K_pos := prob.K_pos
  ι := prob.ι.comp W.subtypeL
  paramLow := prob.paramLow
  paramUp := prob.paramUp
  paramLow_le := prob.paramLow_le
  a μ := (prob.a μ).bilinearComp W.subtypeL W.subtypeL
  a_symm μ w v := prob.a_symm μ w.1 v.1
  alphaLB := prob.alphaLB
  alphaLB_pos := prob.alphaLB_pos
  a_coercive μ v := prob.a_coercive μ v.1
  f μ := (prob.f μ).comp W.subtypeL
  b := prob.b
  F := prob.F.comp W.subtypeL
  gRef := prob.gRef
  reg := prob.reg
  lam := prob.lam
  lam_nonneg := prob.lam_nonneg

@[simp] theorem toSubspace_T (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] : (prob.toSubspace W).T = prob.T := by rfl

@[simp] theorem toSubspace_dt (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] : (prob.toSubspace W).dt = prob.dt := by rfl

@[simp] theorem toSubspace_a (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] (μ : EuclideanSpace ℝ (Fin P)) (w v : W) :
    (prob.toSubspace W).a μ w v = prob.a μ w.1 v.1 := by rfl

@[simp] theorem toSubspace_f (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] (μ : EuclideanSpace ℝ (Fin P)) (v : W) :
    (prob.toSubspace W).f μ v = prob.f μ v.1 := by rfl

@[simp] theorem toSubspace_b (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] : (prob.toSubspace W).b = prob.b := by rfl

@[simp] theorem toSubspace_F (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] (v : W) :
    (prob.toSubspace W).F v = prob.F v.1 := by rfl

@[simp] theorem toSubspace_gRef (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] : (prob.toSubspace W).gRef = prob.gRef := by rfl

@[simp] theorem toSubspace_reg (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] : (prob.toSubspace W).reg = prob.reg := by rfl

@[simp] theorem toSubspace_lam (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] : (prob.toSubspace W).lam = prob.lam := by rfl

@[simp] theorem toSubspace_alphaLB (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] : (prob.toSubspace W).alphaLB = prob.alphaLB := by rfl

@[simp] theorem toSubspace_ι (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] (v : W) :
    (prob.toSubspace W).ι v = prob.ι v.1 := by rfl

theorem toSubspace_outputBilin (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] (w v : W) :
    (prob.toSubspace W).outputBilin w v = prob.outputBilin w.1 v.1 := by rfl

theorem toSubspace_outputLinear (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] (k : Fin K) (v : W) :
    (prob.toSubspace W).outputLinear k v = prob.outputLinear k v.1 := by rfl

@[simp] theorem toSubspace_objectiveVal (prob : ParabolicProblem V L D P K) (W : Submodule ℝ V)
    [CompleteSpace W] (u : BochnerPrimal W K) (μ : EuclideanSpace ℝ (Fin P)) :
    (prob.toSubspace W).objectiveVal u μ = prob.objectiveVal (liftPrimal u) μ := by
  simp [objectiveVal_def, liftPrimal_step]

end ParabolicProblem

/-! ### 5. Affine Parameter Decomposition (`a = ∑ Θ_a^q a^q`, `f = ∑ Θ_f^q f^q`) -/

/-- Parameter-separable affine expansion of the spatial bilinear form
$a(w, v; \mu) = \sum_{q=1}^{Q_a} \Theta_a^q(\mu) a^q(w, v)$ and forcing functional
$f(v; \mu) = \sum_{\tilde{q}=1}^{Q_f} \Theta_f^{\tilde{q}}(\mu) f^{\tilde{q}}(v)$ enabling
offline/online decomposition. -/
structure AffineDecomposition (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P Qa Qf : ℕ) where
  /-- Parameter-dependent scalar weights $\Theta_a^q : \mathbb{R}^P \to \mathbb{R}$. -/
  thetaA : Fin Qa → EuclideanSpace ℝ (Fin P) → ℝ
  /-- Parameter-independent continuous bilinear forms $a^q : V \times V \to \mathbb{R}$. -/
  bilinComp : Fin Qa → V →L[ℝ] V →L[ℝ] ℝ
  /-- Parameter-dependent scalar weights $\Theta_f^{\tilde{q}} : \mathbb{R}^P \to \mathbb{R}$. -/
  thetaF : Fin Qf → EuclideanSpace ℝ (Fin P) → ℝ
  /-- Parameter-independent continuous linear functionals $f^{\tilde{q}} \in V'$. -/
  linearComp : Fin Qf → StrongDual ℝ V

namespace AffineDecomposition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P Qa Qf : ℕ}

/-- Assembled parameterized bilinear form $\sum_{q=1}^{Q_a} \Theta_a^q(\mu) a^q$. -/
def evalBilin (decomp : AffineDecomposition V P Qa Qf)
    (μ : EuclideanSpace ℝ (Fin P)) : V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ q : Fin Qa, decomp.thetaA q μ • decomp.bilinComp q

@[simp, grind =] theorem evalBilin_apply (decomp : AffineDecomposition V P Qa Qf)
    (μ : EuclideanSpace ℝ (Fin P)) (w v : V) :
    decomp.evalBilin μ w v = ∑ q : Fin Qa, decomp.thetaA q μ * decomp.bilinComp q w v := by
  simp [evalBilin, smul_eq_mul]

/-- Assembled parameterized forcing functional $\sum_{\tilde{q}=1}^{Q_f} \Theta_f^{\tilde{q}}(\mu)
f^{\tilde{q}}$. -/
def evalLinear (decomp : AffineDecomposition V P Qa Qf)
    (μ : EuclideanSpace ℝ (Fin P)) : StrongDual ℝ V :=
  ∑ q : Fin Qf, decomp.thetaF q μ • decomp.linearComp q

@[simp, grind =] theorem evalLinear_apply (decomp : AffineDecomposition V P Qa Qf)
    (μ : EuclideanSpace ℝ (Fin P)) (v : V) :
    decomp.evalLinear μ v = ∑ q : Fin Qf, decomp.thetaF q μ * decomp.linearComp q v := by
  simp [evalLinear, smul_eq_mul]

/-- Symmetry of `decomp.evalBilin` when every component $a^q$ is symmetric. -/
theorem evalBilin_symm (decomp : AffineDecomposition V P Qa Qf)
    (hsym : ∀ q w v, decomp.bilinComp q w v = decomp.bilinComp q v w)
    (μ : EuclideanSpace ℝ (Fin P)) (w v : V) :
    decomp.evalBilin μ w v = decomp.evalBilin μ v w := by
  simp only [evalBilin_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hsym q w v]

end AffineDecomposition

end Papers.arxiv_2503_21252
