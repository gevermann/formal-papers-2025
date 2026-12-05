module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İrfan Işik, Ibrahim Karahan, Okan Erkaymaz,
   "A Double Inertial Forward-Backward Splitting Algorithm With Applications to Regression and
   Classification Problems", arXiv:2505.03794 (v1), https://arxiv.org/abs/2505.03794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting

/-!
# Preliminaries, Algorithm 1*, and Standing Assumptions

Core definitions, preliminary inner-product identities, operator characterizations, Algorithm 1*
sequences, parameter hypotheses (`AssumptionA` and `AssumptionB`), and Lyapunov functionals for
*A Double Inertial Forward-Backward Splitting Algorithm With Applications to Regression and
Classification Problems* (`arXiv:2505.03794v1`).

## Main declarations

- Section 2 preliminaries: `norm_add_sq_le_add_two_inner`, `norm_add_sq_eq_inner`,
  `norm_affine_sq_eq`, `isFirmlyNonexpansive_iff_norm_sq_le_inner`,
  `isAveraged_iff_norm_sq_le`, `fbOperator`, `fbOperator_def`, `fbOperator_apply`,
  `fixedPoints_fbOperator_eq_zeroSet`, `isAveraged_fbOperator`.
- Algorithm 1*: `alg1StarW`, `alg1StarW_def`, `alg1StarSeq`, `alg1StarSeq_zero`,
  `alg1StarSeq_one`, `alg1StarW_one`, `alg1StarW_succ_succ`, `alg1StarSeq_succ_of_one_le`.
- Standing hypotheses & Lyapunov functionals: `AssumptionA`, `kappaParam`, `kappaParam_def`,
  `AssumptionB`, `coeffC1`, `coeffC1_def`, `coeffC2`, `coeffC2_def`, `lyapunovGamma`,
  `lyapunovGamma_one`, `lyapunovGamma_succ_succ`, `modifiedLyapunovGamma`,
  `modifiedLyapunovGamma_one`, `modifiedLyapunovGamma_succ_succ`.

## Source correspondence

- `manuscript_220325.tex` (`arXiv:2505.03794v1`):
  - Section 2 displays (i)–(iii), `\label{def:avg_ineq}`.
  - Section 3 Algorithm 1*, Assumption A, Assumption B, equation `\label{3.1}`,
    Lyapunov functional $\Gamma_k$, coefficients $c_1, c_2$, and $\overline{\Gamma}_k$.

## Formalization Notes

- In Assumption B(i) (`manuscript_220325.tex`, line 310), the relaxation-parameter bounds are
  printed as $0 < \mathcal{E}_1 < \mathcal{E}_k < \mathcal{E}_2 < 1$ for $1 \le k \le 2$; the
  proof requires uniform bounds $0 < \varepsilon_{\min} < \mathcal{E}_k < \varepsilon_{\max} < 1$
  for all $k \ge 1$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2505_03794

/-! ### Section 2: Hilbert-Space Identities and Operator Characterizations -/

section Preliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Section 2 inequality (i): $\|p + y\|^2 \le \|p\|^2 + 2\langle y, p + y \rangle$ for all
$p, y \in H$. -/
theorem norm_add_sq_le_add_two_inner (p y : H) :
    ‖p + y‖ ^ 2 ≤ ‖p‖ ^ 2 + 2 * ⟪y, p + y⟫_ℝ := by
  have hexp : ‖(p + y) - y‖ ^ 2 = ‖p + y‖ ^ 2 - 2 * ⟪p + y, y⟫_ℝ + ‖y‖ ^ 2 :=
    norm_sub_sq_real (p + y) y
  rw [add_sub_cancel_right] at hexp
  rw [← real_inner_comm (p + y) y] at hexp
  have hsq : 0 ≤ ‖y‖ ^ 2 := sq_nonneg ‖y‖
  linarith

/-- Section 2 identity (ii): $\|p + y\|^2 = \|p\|^2 + 2\langle p, y \rangle + \|y\|^2$ for all
$p, y \in H$. -/
theorem norm_add_sq_eq_inner (p y : H) :
    ‖p + y‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, y⟫_ℝ + ‖y‖ ^ 2 :=
  norm_add_sq_real p y

/-- Section 2 identity (iii):
$\|\alpha p + (1 - \alpha) y\|^2 = \alpha \|p\|^2 + (1 - \alpha) \|y\|^2 -
\alpha(1 - \alpha) \|p - y\|^2$ for all $p, y \in H$ and $\alpha \in \mathbb{R}$. -/
theorem norm_affine_sq_eq (α : ℝ) (p y : H) :
    ‖α • p + (1 - α) • y‖ ^ 2 =
      α * ‖p‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖p - y‖ ^ 2 := by
  rw [add_comm, norm_one_sub_smul_add_smul_sq α y p, norm_sub_rev y p]
  ring

/-- Equivalence between the two characterizations of firm nonexpansiveness:
$\|T p - T y\|^2 \le \|p - y\|^2 - \|(p - T p) - (y - T y)\|^2$ holds for all $p, y \in H$ if
and only if $\|T p - T y\|^2 \le \langle p - y, T p - T y \rangle$ holds for all $p, y \in H$. -/
theorem isFirmlyNonexpansive_iff_norm_sq_le_inner {T : H → H} :
    IsFirmlyNonexpansive T ↔ ∀ p y : H, ‖T p - T y‖ ^ 2 ≤ ⟪p - y, T p - T y⟫_ℝ := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  refine forall₂_congr fun p y ↦ ?_
  rw [one_mul, real_inner_comm]

/-- Equivalence between the two characterizations of $\kappa$-averaged operators for
$\kappa \in (0, 1)$: $T$ is $\kappa$-averaged if and only if
$\|T p - T y\|^2 \le \|p - y\|^2 - \frac{1 - \kappa}{\kappa} \|(p - T p) - (y - T y)\|^2$
for all $p, y \in H$. -/
theorem isAveraged_iff_norm_sq_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {T : H → H} :
    IsAveraged κ T ↔
      ∀ p y : H, ‖T p - T y‖ ^ 2 ≤ ‖p - y‖ ^ 2 - (1 - κ) / κ * ‖(p - T p) - (y - T y)‖ ^ 2 := by
  rw [← MonotoneOperator.isAveragedIoc_iff_isAveraged_of_lt_one hκ1,
    MonotoneOperator.isAveragedIoc_iff_isCocoercive_id_sub hκ0 hκ1.le, isCocoercive_iff]
  refine forall₂_congr fun p y ↦ ?_
  set u : H := (p - T p) - (y - T y)
  have hsub : T p - T y = (p - y) - u := by
    dsimp only [u]
    abel
  have hexp : ‖(p - y) - u‖ ^ 2 = ‖p - y‖ ^ 2 - 2 * ⟪u, p - y⟫_ℝ + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real (p - y) u, real_inner_comm (p - y) u]
  have hdiv : 1 / (2 * κ) = (1 + (1 - κ) / κ) / 2 := by
    field_simp [hκ0.ne']
    ring
  rw [hsub, hexp, hdiv]
  constructor <;> intro h <;> linarith

end Preliminaries

/-! ### Section 3: Forward-Backward Operator, Algorithm 1*, and Assumptions -/

section ForwardBackwardModule

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The forward-backward splitting operator $\mathcal{T} = J_\lambda^B (I - \lambda A)$
associated with a single-valued operator $A : H \to H$, a set-valued operator $B : H \to 2^H$,
and step size $\lambda \in \mathbb{R}$. -/
noncomputable def fbOperator (A : H → H) (B : H → Set H) (lam : ℝ) (x : H) : H :=
  MonotoneOperator.forwardBackwardOp B A lam x

/-- Definitional unfolding of `fbOperator`. -/
theorem fbOperator_def (A : H → H) (B : H → Set H) (lam : ℝ) :
    fbOperator A B lam = fun x ↦ MonotoneOperator.resolvent B lam (x - lam • A x) :=
  rfl

/-- Pointwise evaluation of `fbOperator`. -/
@[simp] theorem fbOperator_apply (A : H → H) (B : H → Set H) (lam : ℝ) (x : H) :
    fbOperator A B lam x = MonotoneOperator.resolvent B lam (x - lam • A x) :=
  rfl

end ForwardBackwardModule

section ForwardBackwardHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fixed-point characterization: for maximally monotone $B$ and $\lambda > 0$, the fixed-point
set of $\mathcal{T} = J_\lambda^B (I - \lambda A)$ coincides with $(A + B)^{-1}(0)$. -/
theorem fixedPoints_fbOperator_eq_zeroSet {A : H → H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {lam : ℝ} (hlam : 0 < lam) :
    Function.fixedPoints (fbOperator A B lam) =
      MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B) := by
  rw [MonotoneOperator.opAdd_comm]
  exact (MonotoneOperator.zeroSet_opAdd_eq_fixedPoints_forwardBackwardOp hB A hlam).symm

/-- Averagedness of the forward-backward operator: if $A$ is $\alpha$-cocoercive ($\alpha > 0$),
$B$ is maximally monotone, and $0 < \lambda < 2\alpha$, then
$\mathcal{T} = J_\lambda^B(I - \lambda A)$ is $\frac{2\alpha}{4\alpha - \lambda}$-averaged. -/
theorem isAveraged_fbOperator {A : H → H} {B : H → Set H} {α lam : ℝ}
    (hA : IsCocoercive α A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hα : 0 < α) (hlam0 : 0 < lam) (hlam2 : lam < 2 * α) :
    IsAveraged (2 * α / (4 * α - lam)) (fbOperator A B lam) :=
  MonotoneOperator.isAveraged_forwardBackwardOp_of_lt hB hA hα hlam0 hlam2

end ForwardBackwardHilbert

section AlgorithmDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Auxiliary state sequence $(p_k)_{k \ge 0}$ generated by Algorithm 1* from
initial points $p_{-1}, p_0, p_1 \in H$, inertial parameters $\vartheta, \delta \in \mathbb{R}$,
step size $\lambda \in \mathbb{R}$, and relaxation schedule $(\mathcal{E}_k)_{k \ge 1}$. Here
`alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ k` represents $p_k$ for $k \in \mathbb{N}$. -/
noncomputable def alg1StarSeq (A : H → H) (B : H → Set H) (lam ϑ δ : ℝ) (ε : ℕ → ℝ)
    (pNegOne p₀ p₁ : H) : ℕ → H
  | 0 => p₀
  | 1 => p₁
  | k + 2 =>
      let pk := alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (k + 1)
      let pkPrev := alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ k
      let pkPrev2 := match k with
        | 0 => pNegOne
        | m + 1 => alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ m
      let wk := ϑ • (pk - pkPrev) + δ • (pkPrev - pkPrev2) + pk
      (1 - ε (k + 1)) • wk + ε (k + 1) • fbOperator A B lam wk

/-- Double-inertial extrapolated point $w_k$ at iteration $k \ge 1$ of Algorithm 1*,
defined by $w_1 = \vartheta (p_1 - p_0) + \delta (p_0 - p_{-1}) + p_1$ and
$w_k = \vartheta (p_k - p_{k-1}) + \delta (p_{k-1} - p_{k-2}) + p_k$ for $k \ge 2$ (and `0` at
index `0`). -/
noncomputable def alg1StarW (A : H → H) (B : H → Set H) (lam ϑ δ : ℝ) (ε : ℕ → ℝ)
    (pNegOne p₀ p₁ : H) : ℕ → H
  | 0 => 0
  | 1 => ϑ • (p₁ - p₀) + δ • (p₀ - pNegOne) + p₁
  | k + 2 =>
      let p := alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁
      ϑ • (p (k + 2) - p (k + 1)) + δ • (p (k + 1) - p k) + p (k + 2)

/-- Definitional unfolding of `alg1StarW`. -/
theorem alg1StarW_def (A : H → H) (B : H → Set H) (lam ϑ δ : ℝ) (ε : ℕ → ℝ)
    (pNegOne p₀ p₁ : H) (k : ℕ) :
    alg1StarW A B lam ϑ δ ε pNegOne p₀ p₁ k =
      match k with
      | 0 => 0
      | 1 => ϑ • (p₁ - p₀) + δ • (p₀ - pNegOne) + p₁
      | m + 2 =>
          let p := alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁
          ϑ • (p (m + 2) - p (m + 1)) + δ • (p (m + 1) - p m) + p (m + 2) := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Initial value $p_0$ of `alg1StarSeq`. -/
@[simp] theorem alg1StarSeq_zero (A : H → H) (B : H → Set H) (lam ϑ δ : ℝ) (ε : ℕ → ℝ)
    (pNegOne p₀ p₁ : H) :
    alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ 0 = p₀ :=
  rfl

/-- First iterate $p_1$ of `alg1StarSeq`. -/
@[simp] theorem alg1StarSeq_one (A : H → H) (B : H → Set H) (lam ϑ δ : ℝ) (ε : ℕ → ℝ)
    (pNegOne p₀ p₁ : H) :
    alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ 1 = p₁ :=
  rfl

/-- First extrapolated point $w_1 = \vartheta(p_1 - p_0) + \delta(p_0 - p_{-1}) + p_1$. -/
@[simp] theorem alg1StarW_one (A : H → H) (B : H → Set H) (lam ϑ δ : ℝ) (ε : ℕ → ℝ)
    (pNegOne p₀ p₁ : H) :
    alg1StarW A B lam ϑ δ ε pNegOne p₀ p₁ 1 =
      ϑ • (p₁ - p₀) + δ • (p₀ - pNegOne) + p₁ :=
  rfl

/-- Extrapolated point $w_{k+2} = \vartheta(p_{k+2} - p_{k+1}) + \delta(p_{k+1} - p_k) + p_{k+2}$.
-/
@[simp] theorem alg1StarW_succ_succ (A : H → H) (B : H → Set H) (lam ϑ δ : ℝ) (ε : ℕ → ℝ)
    (pNegOne p₀ p₁ : H) (k : ℕ) :
    alg1StarW A B lam ϑ δ ε pNegOne p₀ p₁ (k + 2) =
      ϑ • (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (k + 2) -
          alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (k + 1)) +
        δ • (alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (k + 1) -
          alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ k) +
        alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (k + 2) :=
  rfl

/-- Update rule $p_{k+1} = (1 - \mathcal{E}_k) w_k + \mathcal{E}_k \mathcal{T}(w_k)$ for all
$k \ge 1$ in Algorithm 1*. -/
theorem alg1StarSeq_succ_of_one_le (A : H → H) (B : H → Set H) (lam ϑ δ : ℝ) (ε : ℕ → ℝ)
    (pNegOne p₀ p₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    alg1StarSeq A B lam ϑ δ ε pNegOne p₀ p₁ (k + 1) =
      (1 - ε k) • alg1StarW A B lam ϑ δ ε pNegOne p₀ p₁ k +
        ε k • fbOperator A B lam (alg1StarW A B lam ϑ δ ε pNegOne p₀ p₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m]
  cases m with
  | zero => rfl
  | succ m => rfl

end AlgorithmDefs

section StandingAssumptions

/-- **Assumption A** of `arXiv:2505.03794v1`:
(i) $A : H \to H$ is $\alpha$-cocoercive with $\alpha > 0$, and $B : H \to 2^H$ is maximally
monotone;
(ii) the zero set $(A + B)^{-1}(0)$ of Problem (1.1) is nonempty. -/
structure AssumptionA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → H) (B : H → Set H) (α : ℝ) : Prop where
  /-- Positivity of the cocoercivity parameter $\alpha > 0$. -/
  alpha_pos : 0 < α
  /-- $\alpha$-cocoercivity of $A$. -/
  cocoercive_A : IsCocoercive α A
  /-- Maximal monotonicity of $B$. -/
  maximalMonotone_B : MonotoneOperator.IsMaximalMonotone B
  /-- Nonemptiness of $(A + B)^{-1}(0)$. -/
  zeroSet_nonempty :
    (MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun A) B)).Nonempty

/-- Averaging parameter $\kappa := \frac{2\alpha}{4\alpha - \lambda}$ of the forward-backward
operator $\mathcal{T} = J_\lambda^B (I - \lambda A)$. -/
noncomputable def kappaParam (α lam : ℝ) : ℝ :=
  2 * α / (4 * α - lam)

/-- Definitional unfolding of `kappaParam`. -/
theorem kappaParam_def (α lam : ℝ) : kappaParam α lam = 2 * α / (4 * α - lam) := rfl

/-- **Assumption B** of `arXiv:2505.03794v1` (with the uniform relaxation bounds for all
$k \ge 1$):
- Step size $\lambda \in (0, 2\alpha)$;
- (i) There exist constants $0 < \varepsilon_{\min} < \varepsilon_{\max} < 1$ such that
  $\varepsilon_{\min} < \mathcal{E}_k < \varepsilon_{\max}$ for all $k \ge 1$;
- (ii) $0 \le \vartheta < \min\bigl\{\frac{1}{3},
  \frac{\varepsilon_{\min}(1 - \kappa)}{\varepsilon_{\min}(1 - \kappa) + 2\kappa}\bigr\}$ where
  $\kappa = \frac{2\alpha}{4\alpha - \lambda}$;
- (iii) $\delta \le 0$ satisfies both lower bounds in Assumption B(iii) of `arXiv:2505.03794v1`. -/
structure AssumptionB (α lam ϑ δ εMin εMax : ℝ) (ε : ℕ → ℝ) : Prop where
  /-- Step size positivity $\lambda > 0$. -/
  lam_pos : 0 < lam
  /-- Step size upper bound $\lambda < 2\alpha$. -/
  lam_lt_two_mul_alpha : lam < 2 * α
  /-- Positivity of the lower relaxation bound $\varepsilon_{\min} > 0$. -/
  epsMin_pos : 0 < εMin
  /-- Strict ordering $\varepsilon_{\min} < \varepsilon_{\max}$. -/
  epsMin_lt_epsMax : εMin < εMax
  /-- Upper relaxation bound $\varepsilon_{\max} < 1$. -/
  epsMax_lt_one : εMax < 1
  /-- Uniform relaxation bounds $\varepsilon_{\min} < \mathcal{E}_k < \varepsilon_{\max}$ for
  all $k \ge 1$. -/
  eps_mem : ∀ k : ℕ, 1 ≤ k → εMin < ε k ∧ ε k < εMax
  /-- Nonnegativity $\vartheta \ge 0$. -/
  theta_nonneg : 0 ≤ ϑ
  /-- Upper bound $\vartheta < 1/3$. -/
  theta_lt_one_third : ϑ < 1 / 3
  /-- Averagedness-coupled upper bound on $\vartheta$. -/
  theta_lt_ratio :
    ϑ < εMin * (1 - kappaParam α lam) / (εMin * (1 - kappaParam α lam) + 2 * kappaParam α lam)
  /-- Nonpositivity $\delta \le 0$. -/
  delta_nonpos : δ ≤ 0
  /-- First lower bound on $\delta$ ensuring $\Gamma_k \ge 0$. -/
  delta_gt_first :
    -(εMin * (1 - kappaParam α lam) * (1 - ϑ) - 2 * kappaParam α lam * ϑ) /
      (εMin * (1 - kappaParam α lam)) < δ
  /-- Second lower bound on $\delta$ ensuring $c_1 > 0$. -/
  delta_gt_second :
    (ϑ * (1 + ϑ) - εMin * ((1 - kappaParam α lam) / kappaParam α lam) * (1 - ϑ) ^ 2) /
      ((1 + ϑ) * (1 + εMin * ((1 - kappaParam α lam) / kappaParam α lam))) < δ
  /-- Quadratic inequality on $\delta$ ensuring $c_2 > 0$. -/
  delta_quad_ineq :
    kappaParam α lam * ϑ * (1 + ϑ) - εMin * (1 - ϑ) ^ 2 * (1 - kappaParam α lam) <
      kappaParam α lam * δ * (1 + 2 * ϑ - δ) +
        2 * εMin * (1 - kappaParam α lam) * (1 + ϑ) * δ +
        εMin * (1 - kappaParam α lam) * δ ^ 2

/-- Coefficient $c_1$ in inequality (3.10) of `arXiv:2505.03794v1`. -/
noncomputable def coeffC1 (α lam ϑ δ εMin : ℝ) : ℝ :=
  -((1 + ϑ) * (ϑ - δ) -
    εMin * ((1 - kappaParam α lam) / kappaParam α lam) *
      (ϑ ^ 2 - 2 * ϑ - |δ| * ϑ - |δ| + 1))

/-- Definitional unfolding of `coeffC1`. -/
theorem coeffC1_def (α lam ϑ δ εMin : ℝ) :
    coeffC1 α lam ϑ δ εMin =
      -((1 + ϑ) * (ϑ - δ) -
        εMin * ((1 - kappaParam α lam) / kappaParam α lam) *
          (ϑ ^ 2 - 2 * ϑ - |δ| * ϑ - |δ| + 1)) :=
  rfl

/-- Coefficient $c_2$ in inequality (3.10) of `arXiv:2505.03794v1`. -/
noncomputable def coeffC2 (α lam ϑ δ εMin : ℝ) : ℝ :=
  -((1 + ϑ) * (ϑ - δ) -
    εMin * ((1 - kappaParam α lam) / kappaParam α lam) *
      (ϑ ^ 2 - 2 * ϑ - |δ| * ϑ - |δ| + 1) -
    δ * (ϑ - δ) -
    εMin * ((1 - kappaParam α lam) / kappaParam α lam) * (δ ^ 2 - |δ| - |δ| * ϑ))

/-- Definitional unfolding of `coeffC2`. -/
theorem coeffC2_def (α lam ϑ δ εMin : ℝ) :
    coeffC2 α lam ϑ δ εMin =
      -((1 + ϑ) * (ϑ - δ) -
        εMin * ((1 - kappaParam α lam) / kappaParam α lam) *
          (ϑ ^ 2 - 2 * ϑ - |δ| * ϑ - |δ| + 1) -
        δ * (ϑ - δ) -
        εMin * ((1 - kappaParam α lam) / kappaParam α lam) * (δ ^ 2 - |δ| - |δ| * ϑ)) :=
  rfl

/-- Lyapunov sequence $\Gamma_k$ ($k \ge 1$) defined in Section 3 of `arXiv:2505.03794v1`
relative to an anchor solution $p^* \in (A + B)^{-1}(0)$:
$\Gamma_k := \|p_k - p^*\|^2 - \vartheta \|p_{k-1} - p^*\|^2 - \delta \|p_{k-2} - p^*\|^2 +
\varepsilon_{\min} \frac{1 - \kappa}{\kappa} (1 - |\delta| - \vartheta) \|p_k - p_{k-1}\|^2$.
Here `p` is the sequence $(p_k)_{k \ge 0}$ and `pNegOne` is $p_{-1}$. -/
noncomputable def lyapunovGamma {H : Type*} [NormedAddCommGroup H]
    (α lam ϑ δ εMin : ℝ) (p : ℕ → H) (pNegOne pStar : H) (k : ℕ) : ℝ :=
  let pPrev2 := match k with
    | 0 => pNegOne
    | 1 => pNegOne
    | m + 2 => p m
  let pPrev := match k with
    | 0 => pNegOne
    | m + 1 => p m
  ‖p k - pStar‖ ^ 2 - ϑ * ‖pPrev - pStar‖ ^ 2 - δ * ‖pPrev2 - pStar‖ ^ 2 +
    εMin * ((1 - kappaParam α lam) / kappaParam α lam) * (1 - |δ| - ϑ) * ‖p k - pPrev‖ ^ 2

/-- Definitional evaluation of `lyapunovGamma` at $k = 1$. -/
theorem lyapunovGamma_one {H : Type*} [NormedAddCommGroup H]
    (α lam ϑ δ εMin : ℝ) (p : ℕ → H) (pNegOne pStar : H) :
    lyapunovGamma α lam ϑ δ εMin p pNegOne pStar 1 =
      ‖p 1 - pStar‖ ^ 2 - ϑ * ‖p 0 - pStar‖ ^ 2 - δ * ‖pNegOne - pStar‖ ^ 2 +
        εMin * ((1 - kappaParam α lam) / kappaParam α lam) * (1 - |δ| - ϑ) *
          ‖p 1 - p 0‖ ^ 2 :=
  rfl

/-- Definitional evaluation of `lyapunovGamma` at $k + 2$ ($k \ge 0$). -/
theorem lyapunovGamma_succ_succ {H : Type*} [NormedAddCommGroup H]
    (α lam ϑ δ εMin : ℝ) (p : ℕ → H) (pNegOne pStar : H) (k : ℕ) :
    lyapunovGamma α lam ϑ δ εMin p pNegOne pStar (k + 2) =
      ‖p (k + 2) - pStar‖ ^ 2 - ϑ * ‖p (k + 1) - pStar‖ ^ 2 - δ * ‖p k - pStar‖ ^ 2 +
        εMin * ((1 - kappaParam α lam) / kappaParam α lam) * (1 - |δ| - ϑ) *
          ‖p (k + 2) - p (k + 1)‖ ^ 2 :=
  rfl

/-- Modified monotone Lyapunov sequence
$\overline{\Gamma}_k := \Gamma_k + c_1 \|p_{k-1} - p_{k-2}\|^2$ ($k \ge 1$) defined in
equation (3.14) of `arXiv:2505.03794v1`. -/
noncomputable def modifiedLyapunovGamma {H : Type*} [NormedAddCommGroup H]
    (α lam ϑ δ εMin : ℝ) (p : ℕ → H) (pNegOne pStar : H) (k : ℕ) : ℝ :=
  let pPrev := match k with
    | 0 => pNegOne
    | m + 1 => p m
  let pPrev2 := match k with
    | 0 => pNegOne
    | 1 => pNegOne
    | m + 2 => p m
  lyapunovGamma α lam ϑ δ εMin p pNegOne pStar k +
    coeffC1 α lam ϑ δ εMin * ‖pPrev - pPrev2‖ ^ 2

/-- Definitional evaluation of `modifiedLyapunovGamma` at $k = 1$. -/
theorem modifiedLyapunovGamma_one {H : Type*} [NormedAddCommGroup H]
    (α lam ϑ δ εMin : ℝ) (p : ℕ → H) (pNegOne pStar : H) :
    modifiedLyapunovGamma α lam ϑ δ εMin p pNegOne pStar 1 =
      lyapunovGamma α lam ϑ δ εMin p pNegOne pStar 1 +
        coeffC1 α lam ϑ δ εMin * ‖p 0 - pNegOne‖ ^ 2 :=
  rfl

/-- Definitional evaluation of `modifiedLyapunovGamma` at $k + 2$ ($k \ge 0$). -/
theorem modifiedLyapunovGamma_succ_succ {H : Type*} [NormedAddCommGroup H]
    (α lam ϑ δ εMin : ℝ) (p : ℕ → H) (pNegOne pStar : H) (k : ℕ) :
    modifiedLyapunovGamma α lam ϑ δ εMin p pNegOne pStar (k + 2) =
      lyapunovGamma α lam ϑ δ εMin p pNegOne pStar (k + 2) +
        coeffC1 α lam ϑ δ εMin * ‖p (k + 1) - p k‖ ^ 2 :=
  rfl

end StandingAssumptions

end Papers.arxiv_2505_03794
