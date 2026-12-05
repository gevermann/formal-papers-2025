module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Marques Alves, J. E. Navarro Caballero, R. T. Marcavillaca, "An inexact inertial projective
splitting algorithm with strong convergence", arXiv:2507.05382 (v1),
https://arxiv.org/abs/2507.05382. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2507_05382/README.md.
-/

public import Papers.arxiv_2507_05382.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Strong Convergence and Iteration-Complexity of Inertial Projective Splitting

Asymptotic strong convergence and pointwise nonasymptotic iteration-complexity analysis of the
relative-error inexact double-inertial projective splitting algorithm from M. Marques Alves,
J. E. Navarro Caballero, and R. T. Marcavillaca, *"An inexact inertial projective splitting
algorithm with strong convergence"* (`arXiv:2507.05382v1`, Section 3):
- **Outer-approximation invariants**: anchor-distance monotonicity, uniform distance bound to
  $\mathcal{S}_e$, and square-summability of consecutive displacements $\|p^{k+1} - p^k\|_\gamma^2$.
- **Separator gradient and displacement bounds**: `maxOpNormSq`, `psGradConst`, quadratic lower
  bounds on $\varphi_k(\tilde{p}^k)$, and upper bounds on $\|\nabla \varphi_k\|_\gamma$,
  $\varphi_k(\tilde{p}^k)$, and $\sum_{i=1}^n \varepsilon_i^k$ via $\|p^{k+1} - \tilde{p}^k\|$.
- **Asymptotic regularity and weak cluster optimality**: $\ell^2$ summability of
  $\|p^{k+1} - \tilde{p}^k\|_\gamma^2$, vanishing primal-dual residuals along $\tilde{p}^k$,
  $\hat{p}^k$, and $p^k$, and membership of sequential weak cluster points in $\mathcal{S}_e$.
- **Strong convergence and complexity**: strong convergence of $(p^k)$ to $P_{\mathcal{S}_e}(p^0)$
  and all primal-dual subproblem sequences, `IsApproxCompositeSol`, and $\mathcal{O}(1/\sqrt{k+1})$
  residual / $\mathcal{O}(1/(k+1))$ enlargement-sum iteration-complexity rates.

## Main declarations

`inertialPSRun_norm_sub_init_sq_ge`, `inertialPSRun_norm_sub_init_le`,
`inertialPSRun_summable_norm_succ_sub_sq`, `maxOpNormSq`, `maxOpNormSq_def`,
`norm_sq_le_maxOpNormSq`, `norm_id_sq_le_maxOpNormSq`, `maxOpNormSq_nonneg`,
`one_le_maxOpNormSq`, `maxOpNormSq_pos`, `psGradConst`, `psGradConst_def`, `psGradConst_pos`,
`inertialPSRun_affineSeparator_ge_sum`, `inertialPSRun_affineSeparator_ge_grad_sq`,
`inertialPSRun_grad_norm_le`, `inertialPSRun_affineSeparator_le`, `inertialPSRun_sum_eps_le`,
`inertialPSRun_summable_sub_inertialTilde_sq`, `inertialPSRun_tendsto_residuals_zero`,
`inertialPSRun_tendsto_eps_zero`, `inertialPSRun_tendsto_inertialTilde_diff_zero`,
`inertialPSRun_tendsto_inertialHat_diff_zero`, `inertialPSRun_tendsto_iter_diff_zero`,
`inertialPSRun_weakClusterPt_mem_extendedSolSet`, `inertialPSRun_strong_convergence`,
`IsApproxCompositeSol`, `isApproxCompositeSol_def`, `isApproxCompositeSol_iff`,
`mem_compositeSolSet_of_isApproxCompositeSol_zero`, `inertialPSRun_iteration_complexity`.

## Source correspondence

Anchored to `ACM25_PS.tex` (`arXiv:2507.05382v1`):
- `\label{subsec:conv}`,
  `\label{pro:inva.c}`: `inertialPSRun_norm_sub_init_sq_ge`, `inertialPSRun_norm_sub_init_le`,
  `inertialPSRun_summable_norm_succ_sub_sq`.
- `\label{assu:lambda}`,
  `\label{eq:constantc}`: `maxOpNormSq`, `psGradConst`, `psGradConst_pos`,
  `inertialPSRun_affineSeparator_ge_sum`, `inertialPSRun_affineSeparator_ge_grad_sq`.
- `\label{lem:kyoto}`, `\label{lem:kyoto.ter}`:
  `inertialPSRun_grad_norm_le`, `inertialPSRun_affineSeparator_le`, `inertialPSRun_sum_eps_le`.
- `\label{assu:ab}`, `\label{eq:def.omega}`:
  `inertialPSRun_summable_sub_inertialTilde_sq`.
- `\label{pro:lim}`, `\label{pro:lim.sex}`: `inertialPSRun_tendsto_residuals_zero`,
  `inertialPSRun_tendsto_eps_zero`, `inertialPSRun_tendsto_inertialTilde_diff_zero`,
  `inertialPSRun_tendsto_inertialHat_diff_zero`, `inertialPSRun_tendsto_iter_diff_zero`.
- `\label{lem:wcp}`, `\label{th:sconv}`: `inertialPSRun_weakClusterPt_mem_extendedSolSet`,
  `inertialPSRun_strong_convergence`.
- `\label{subsec:itec}`, `\label{theo:ite-com}`:
  `IsApproxCompositeSol`, `mem_compositeSolSet_of_isApproxCompositeSol_zero`,
  `inertialPSRun_iteration_complexity`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2507_05382

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Operator Norm Constants -/

section OperatorConstants
variable {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
/-- Maximum squared operator norm $\max\bigl(\|I_{\mathcal{H}_0}\|^2, \max_i \|G_i\|^2\bigr)$ across
the auxiliary bounded linear operators $G_i$ and the terminal identity map $G_n = I$. -/
noncomputable def maxOpNormSq (G : ∀ i, H₀ →L[ℝ] H i) : ℝ :=
  (Finset.univ : Finset (Option (Fin (n - 1)))).sup' Finset.univ_nonempty
    (Option.elim · (‖ContinuousLinearMap.id ℝ H₀‖ ^ 2) (fun i ↦ ‖G i‖ ^ 2))
theorem maxOpNormSq_def (G : ∀ i, H₀ →L[ℝ] H i) :
    maxOpNormSq G = (Finset.univ : Finset (Option (Fin (n - 1)))).sup' Finset.univ_nonempty
      (Option.elim · (‖ContinuousLinearMap.id ℝ H₀‖ ^ 2) (fun i ↦ ‖G i‖ ^ 2)) := rfl
/-- Each block squared operator norm $\|G_i\|^2$ is bounded above by `maxOpNormSq G`. -/
theorem norm_sq_le_maxOpNormSq (G : ∀ i, H₀ →L[ℝ] H i) (i : Fin (n - 1)) :
    ‖G i‖ ^ 2 ≤ maxOpNormSq G := by
  rw [maxOpNormSq_def]; exact Finset.le_sup' (f := fun o : Option (Fin (n - 1)) ↦
    o.elim (‖ContinuousLinearMap.id ℝ H₀‖ ^ 2) (fun j ↦ ‖G j‖ ^ 2)) (Finset.mem_univ (some i))
/-- The squared operator norm $\|I_{\mathcal{H}_0}\|^2$ is bounded above by `maxOpNormSq G`. -/
theorem norm_id_sq_le_maxOpNormSq (G : ∀ i, H₀ →L[ℝ] H i) :
    ‖ContinuousLinearMap.id ℝ H₀‖ ^ 2 ≤ maxOpNormSq G := by
  rw [maxOpNormSq_def]; exact Finset.le_sup' (f := fun o : Option (Fin (n - 1)) ↦
    o.elim (‖ContinuousLinearMap.id ℝ H₀‖ ^ 2) (fun j ↦ ‖G j‖ ^ 2)) (Finset.mem_univ none)
/-- `maxOpNormSq G` is nonnegative. -/
theorem maxOpNormSq_nonneg (G : ∀ i, H₀ →L[ℝ] H i) : 0 ≤ maxOpNormSq G :=
  (sq_nonneg _).trans (norm_id_sq_le_maxOpNormSq G)
/-- On a nontrivial primal space `H₀`, `1 ≤ maxOpNormSq G`. -/
theorem one_le_maxOpNormSq [Nontrivial H₀] (G : ∀ i, H₀ →L[ℝ] H i) : 1 ≤ maxOpNormSq G := by
  have hid := norm_id_sq_le_maxOpNormSq G; rwa [ContinuousLinearMap.norm_id, one_pow] at hid
/-- On a nontrivial primal space `H₀`, `maxOpNormSq G` is strictly positive. -/
theorem maxOpNormSq_pos [Nontrivial H₀] (G : ∀ i, H₀ →L[ℝ] H i) : 0 < maxOpNormSq G :=
  lt_of_lt_of_le zero_lt_one (one_le_maxOpNormSq G)
end OperatorConstants

section GradConstant
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
/-- Separator-gradient constant $c = n \max_i \|G_i\|^2 \cdot \frac{4 \max\{1, 1/\gamma\}}{(1 -
\sigma^2) \min\{\underline{\lambda}, 1/\overline{\lambda}\}}$. -/
noncomputable def psGradConst (n : ℕ) {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] (γ σ lamLow lamHigh : ℝ) (G : ∀ i, H₀ →L[ℝ] H i) : ℝ :=
  (n : ℝ) * maxOpNormSq G * ((4 * max 1 (1 / γ)) / ((1 - σ ^ 2) * min lamLow (1 / lamHigh)))
theorem psGradConst_def (n : ℕ) {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] (γ σ lamLow lamHigh : ℝ) (G : ∀ i, H₀ →L[ℝ] H i) :
    psGradConst n γ σ lamLow lamHigh G = (n : ℝ) * maxOpNormSq G *
      ((4 * max 1 (1 / γ)) / ((1 - σ ^ 2) * min lamLow (1 / lamHigh))) := rfl
/-- Strict positivity of `psGradConst` for $n \ge 1$, nontrivial `H₀`, $\sigma \in [0, 1)$, and
$0 < \underline{\lambda} \le \overline{\lambda}$. -/
theorem psGradConst_pos {n : ℕ} (hn : 1 ≤ n) [Nontrivial H₀] {H : Fin (n - 1) → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] (γ : ℝ)
    {σ lamLow lamHigh : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (G : ∀ i, H₀ →L[ℝ] H i) :
    0 < psGradConst n γ σ lamLow lamHigh G := by
  rw [psGradConst_def]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmaxG : 0 < maxOpNormSq G := maxOpNormSq_pos G
  have hmaxγ : 0 < max 1 (1 / γ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / γ))
  have hσ_pos : 0 < 1 - σ ^ 2 := by nlinarith
  have hmin_pos := lt_min hlamLow (one_div_pos.mpr (hlamLow.trans_le hlamLH)); positivity
private noncomputable def psGradConstSafe (n : ℕ) {H : Fin (n - 1) → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (γ σ lamLow lamHigh : ℝ) (G : ∀ i, H₀ →L[ℝ] H i) : ℝ :=
  max 1 (n : ℝ) * max 1 (maxOpNormSq G) *
    ((4 * max 1 (1 / γ)) / ((1 - σ ^ 2) * min lamLow (1 / lamHigh)))
private lemma psGradConstSafe_pos (n : ℕ) {H : Fin (n - 1) → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] (γ : ℝ)
    {σ lamLow lamHigh : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (G : ∀ i, H₀ →L[ℝ] H i) :
    0 < psGradConstSafe n γ σ lamLow lamHigh G := by
  dsimp only [psGradConstSafe]
  have hN : 0 < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (n : ℝ))
  have hM : 0 < max 1 (maxOpNormSq G) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (maxOpNormSq G))
  have hmaxγ : 0 < max 1 (1 / γ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / γ))
  have hσ_pos : 0 < 1 - σ ^ 2 := by nlinarith
  have hmin_pos := lt_min hlamLow (one_div_pos.mpr (hlamLow.trans_le hlamLH)); positivity
private lemma psGradConstSafe_eq_psGradConst {n : ℕ} (hn : 1 ≤ n) [Nontrivial H₀]
    {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (γ σ lamLow lamHigh : ℝ) (G : ∀ i, H₀ →L[ℝ] H i) :
    psGradConstSafe n γ σ lamLow lamHigh G = psGradConst n γ σ lamLow lamHigh G := by
  dsimp only [psGradConstSafe]
  rw [psGradConst_def, max_eq_right (Nat.one_le_cast.mpr hn), max_eq_right (one_le_maxOpNormSq G)]
end GradConstant

private lemma min_lam_mul_le {lamLow lamHigh μ a b : ℝ} (hlamLow : 0 < lamLow)
    (hμ : μ ∈ Set.Icc lamLow lamHigh) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min lamLow (1 / lamHigh) * (a + b) ≤ μ⁻¹ * a + μ * b := by
  have h1 : min lamLow (1 / lamHigh) ≤ μ⁻¹ := (min_le_right _ _).trans
    ((one_div_le_one_div_of_le (hlamLow.trans_le hμ.1) hμ.2).trans_eq (one_div μ))
  rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right h1 ha)
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hμ.1) hb)

private lemma norm_sum_add_last_sq_le_max {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (v : Fin (n - 1) → E) (vₙ : E) :
    ‖(∑ i : Fin (n - 1), v i) + vₙ‖ ^ 2 ≤
      max 1 (n : ℝ) * ((∑ i : Fin (n - 1), ‖v i‖ ^ 2) + ‖vₙ‖ ^ 2) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [max_eq_right (Nat.one_le_cast.mpr (Nat.succ_pos m))]
    exact norm_sum_add_last_sq_le (Nat.succ_pos m) v vₙ
private lemma inexactProxStep_eps_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} {T_op : E → Set E} {r wT x' y' : E} {μ e : ℝ}
    (hst : IsInexactProxStep σ T_op r wT μ x' y' e) :
    e ≤ σ ^ 2 / 2 * (μ⁻¹ * ‖r - x'‖ ^ 2 + μ * ‖wT - y'‖ ^ 2) := by
  obtain ⟨hμ, -, -, herr⟩ := isInexactProxStep_iff.mp hst
  have hnn : 0 ≤ ‖proxErrorVec μ r wT x' y'‖ ^ 2 := sq_nonneg _
  rw [norm_smul, Real.norm_of_nonneg hμ.le, mul_pow] at herr
  exact ((le_div_iff₀ (by positivity : 0 < 2 * μ)).mpr
    (show e * (2 * μ) ≤ σ ^ 2 * (‖r - x'‖ ^ 2 + μ ^ 2 * ‖wT - y'‖ ^ 2) by linarith)).trans_eq
    (by field_simp [hμ.ne'])
private lemma tendsto_zero_of_norm_sq {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    (h : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h
private lemma grad_component_sq_le {γ : ℝ} [hγ : Fact (0 < γ)] {n : ℕ}
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] (G : ∀ i, H₀ →L[ℝ] H i) (x y : ∀ i, H i) (xₙ yₙ : H₀) :
    ‖(∑ i, (G i).adjoint (y i)) + yₙ‖ ^ 2 ≤ γ * ‖affineSeparatorGrad γ G x y xₙ yₙ‖ ^ 2 ∧
      ∀ i, ‖x i - G i xₙ‖ ^ 2 ≤ ‖affineSeparatorGrad γ G x y xₙ yₙ‖ ^ 2 := by
  have hnorm := affineSeparatorGrad_norm_sq (γ := γ) G x y xₙ yₙ; refine ⟨?_, fun i ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ i, ‖x i - G i xₙ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : γ⁻¹ * ‖(∑ i, (G i).adjoint (y i)) + yₙ‖ ^ 2 ≤
        ‖affineSeparatorGrad γ G x y xₙ yₙ‖ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hγ.out.le
    rwa [← mul_assoc, mul_inv_cancel₀ hγ.out.ne', one_mul] at h2
  · have hpart : ‖x i - G i xₙ‖ ^ 2 ≤ ∑ j, ‖x j - G j xₙ‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ‖x j - G j xₙ‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have hfirst_nn : 0 ≤ γ⁻¹ * ‖(∑ j, (G j).adjoint (y j)) + yₙ‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hγ.out.le) (sq_nonneg _)
    linarith

/-! ### 2. Distance Invariants, Separator Bounds, Asymptotic Regularity, and Strong Convergence -/

section ConvergenceAnalysis
variable {γ : ℝ} [Fact (0 < γ)] {n : ℕ}
  {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] {σ : ℝ} {G : ∀ i, H₀ →L[ℝ] H i} {T : ∀ i, H i → Set (H i)}
  {Tₙ : H₀ → Set H₀} {p : ℕ → EnlargedSpace γ H₀ H} {α β : ℕ → ℝ}
  {lam : ℕ → Fin (n - 1) → ℝ} {lamₙ : ℕ → ℝ} {x y : ℕ → ∀ i, H i} {xₙ yₙ : ℕ → H₀}
  {ε : ℕ → Fin (n - 1) → ℝ} {εₙ : ℕ → ℝ}

private lemma inertialPSRun_haugazeau_setup
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) :
    (extendedSolSet γ G T Tₙ).Nonempty ∧
      (∀ j, IsClosed (psCutHalfspace (γ := γ) G (x j) (y j) (xₙ j) (yₙ j) (ε j) (εₙ j))) ∧
      (∀ j, Convex ℝ (psCutHalfspace (γ := γ) G (x j) (y j) (xₙ j) (yₙ j) (ε j) (εₙ j))) ∧
      (∀ j, extendedSolSet γ G T Tₙ ⊆
        psCutHalfspace (γ := γ) G (x j) (y j) (xₙ j) (yₙ j) (ε j) (εₙ j)) ∧
      (∀ j, p (j + 1) = Metric.nearestPointProj (psCutHalfspace G (x j) (y j) (xₙ j) (yₙ j) (ε j)
        (εₙ j) ∩ haugazeauHalfspace (p 0) (p j)) (p 0)) := by
  obtain ⟨-, -, -, -, hprox, hproxₙ, hstep⟩ := isInertialPSRun_iff.mp hrun
  exact ⟨(extendedSolSet_nonempty_iff γ G T Tₙ).mpr hsol,
    fun j ↦ isClosed_psCutHalfspace G (x j) (y j) (xₙ j) (yₙ j) (ε j) (εₙ j),
    fun j ↦ convex_psCutHalfspace G (x j) (y j) (xₙ j) (yₙ j) (ε j) (εₙ j),
    fun j ↦ extendedSolSet_subset_psCutHalfspace G
      (fun i ↦ (isInexactProxStep_iff.mp (hprox j i)).2.2.1)
      (isInexactProxStep_iff.mp (hproxₙ j)).2.2.1, hstep⟩
/-- Superadditive anchor-distance growth $\|p^k - p^0\|_\gamma^2 + \|p^{k+1} - p^k\|_\gamma^2 \le
\|p^{k+1} - p^0\|_\gamma^2$ along an inertial projective splitting run. -/
theorem inertialPSRun_norm_sub_init_sq_ge
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) (k : ℕ) :
    ‖p k - p 0‖ ^ 2 + ‖p (k + 1) - p k‖ ^ 2 ≤ ‖p (k + 1) - p 0‖ ^ 2 := by
  obtain ⟨hS_ne, hH_cl, hH_cv, hS_sub, hstep⟩ := inertialPSRun_haugazeau_setup hrun hsol
  exact haugazeau_norm_sub_init_sq_ge hS_ne hH_cl hH_cv hS_sub hstep k
/-- Uniform anchor-distance bound $\|p^k - p^0\|_\gamma \le d_\gamma(p^0, \mathcal{S}_e)$ along an
inertial projective splitting run. -/
theorem inertialPSRun_norm_sub_init_le
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) (k : ℕ) :
    ‖p k - p 0‖ ≤ Metric.infDist (p 0) (extendedSolSet γ G T Tₙ) := by
  obtain ⟨hS_ne, hH_cl, hH_cv, hS_sub, hstep⟩ := inertialPSRun_haugazeau_setup hrun hsol
  exact haugazeau_norm_sub_init_le_infDist hS_ne hH_cl hH_cv hS_sub hstep k
/-- Square-summability and total series bound $\sum_{k=0}^\infty \|p^{k+1} - p^k\|_\gamma^2 \le
d_\gamma(p^0, \mathcal{S}_e)^2$ along an inertial projective splitting run. -/
theorem inertialPSRun_summable_norm_succ_sub_sq
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) :
    Summable (fun k ↦ ‖p (k + 1) - p k‖ ^ 2) ∧
      ∑' k, ‖p (k + 1) - p k‖ ^ 2 ≤ Metric.infDist (p 0) (extendedSolSet γ G T Tₙ) ^ 2 := by
  obtain ⟨hS_ne, hH_cl, hH_cv, hS_sub, hstep⟩ := inertialPSRun_haugazeau_setup hrun hsol
  exact haugazeau_summable_norm_succ_sub_sq hS_ne hH_cl hH_cv hS_sub hstep
/-- Uniform quadratic lower bound on $\varphi_k(\tilde{p}^k)$ under proximal parameter bounds
$\lambda_i^k \in [\underline{\lambda}, \overline{\lambda}]$ with $\underline{\lambda} > 0$. -/
theorem inertialPSRun_affineSeparator_ge_sum {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    ((1 - σ ^ 2) * min lamLow (1 / lamHigh) / 2) *
        ((∑ i, (‖G i (primal (inertialTilde α β p k)) - x k i‖ ^ 2 +
            ‖dual (inertialTilde α β p k) i - y k i‖ ^ 2)) +
          (‖primal (inertialTilde α β p k) - xₙ k‖ ^ 2 +
            ‖dualLast G (dual (inertialTilde α β p k)) - yₙ k‖ ^ 2)) ≤
      affineSeparator G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) (inertialTilde α β p k) := by
  obtain ⟨hσ₀, hσ₁, -, -, hprox, hproxₙ, -⟩ := isInertialPSRun_iff.mp hrun
  have hbase := (affineSeparator_inertialTilde_ge hσ₀ hσ₁ G α β p k
    (fun i ↦ hprox k i) (hproxₙ k)).1
  have hsum_le : min lamLow (1 / lamHigh) *
      ((∑ i, (‖G i (primal (inertialTilde α β p k)) - x k i‖ ^ 2 +
          ‖dual (inertialTilde α β p k) i - y k i‖ ^ 2)) +
        (‖primal (inertialTilde α β p k) - xₙ k‖ ^ 2 +
          ‖dualLast G (dual (inertialTilde α β p k)) - yₙ k‖ ^ 2)) ≤
      (∑ i, ((lam k i)⁻¹ * ‖G i (primal (inertialTilde α β p k)) - x k i‖ ^ 2 +
          lam k i * ‖dual (inertialTilde α β p k) i - y k i‖ ^ 2)) +
        ((lamₙ k)⁻¹ * ‖primal (inertialTilde α β p k) - xₙ k‖ ^ 2 +
          lamₙ k * ‖dualLast G (dual (inertialTilde α β p k)) - yₙ k‖ ^ 2) := by
    rw [mul_add, Finset.mul_sum]; exact add_le_add (Finset.sum_le_sum fun i _ ↦
        min_lam_mul_le hlamLow (hlam k i) (sq_nonneg _) (sq_nonneg _))
      (min_lam_mul_le hlamLow (hlamₙ k) (sq_nonneg _) (sq_nonneg _))
  exact ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hsum_le (by nlinarith : 0 ≤ (1 - σ ^ 2) / 2))).trans hbase
private lemma safe_affineSeparator_ge_grad_sq {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh)
    (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    (psGradConstSafe n γ σ lamLow lamHigh G)⁻¹ *
        ‖affineSeparatorGrad γ G (x k) (y k) (xₙ k) (yₙ k)‖ ^ 2 ≤
      affineSeparator G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) (inertialTilde α β p k) := by
  obtain ⟨hσ₀, hσ₁, -, -, -, -, -⟩ := isInertialPSRun_iff.mp hrun
  set pTilde := inertialTilde α β p k; set zT := primal pTilde; set wT := dual pTilde
  set N : ℝ := max 1 (n : ℝ); set M : ℝ := max 1 (maxOpNormSq G)
  have hNM1 : 1 ≤ N * M :=
    one_le_mul_of_one_le_of_one_le (le_max_left 1 (n : ℝ)) (le_max_left 1 (maxOpNormSq G))
  have hMG : ∀ i, ‖G i‖ ^ 2 ≤ M := fun i ↦
    (norm_sq_le_maxOpNormSq G i).trans (le_max_right 1 (maxOpNormSq G))
  have hdual_eq : (∑ i, (G i).adjoint (y k i)) + yₙ k =
      -((∑ i, (G i).adjoint (wT i - y k i)) + (dualLast G wT - yₙ k)) := by
    have hcancel := sum_adjoint_add_dualLast G wT; simp only [map_sub, Finset.sum_sub_distrib]
    calc (∑ i, (G i).adjoint (y k i)) + yₙ k
        = ((∑ i, (G i).adjoint (y k i)) + yₙ k) - ((∑ i, (G i).adjoint (wT i)) + dualLast G wT) :=
          by rw [hcancel, sub_zero]
      _ = -((∑ i, (G i).adjoint (wT i) - ∑ i, (G i).adjoint (y k i)) + (dualLast G wT - yₙ k)) :=
          by abel
  have hdual_sq : ‖(∑ i, (G i).adjoint (y k i)) + yₙ k‖ ^ 2 ≤
      N * M * ((∑ i, ‖wT i - y k i‖ ^ 2) + ‖dualLast G wT - yₙ k‖ ^ 2) := by
    rw [hdual_eq, norm_neg]; refine (norm_sum_add_last_sq_le_max _ _).trans ?_
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ N)
    rw [mul_add, Finset.mul_sum]; refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
      (le_mul_of_one_le_left (sq_nonneg _) (le_max_left 1 (maxOpNormSq G)))
    have hle := (G i).adjoint.le_opNorm (wT i - y k i)
    rw [ContinuousLinearMap.adjoint.norm_map (G i)] at hle
    exact ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_right (hMG i) (sq_nonneg _))
  have hprimal_sq : (∑ i, ‖x k i - G i (xₙ k)‖ ^ 2) ≤
      2 * N * M * ((∑ i, ‖G i zT - x k i‖ ^ 2) + ‖zT - xₙ k‖ ^ 2) := by
    have hpt : ∀ i, ‖x k i - G i (xₙ k)‖ ^ 2 ≤
        2 * (‖G i zT - x k i‖ ^ 2 + ‖G i (zT - xₙ k)‖ ^ 2) := fun i ↦ by
      have hsplit : x k i - G i (xₙ k) = -(G i zT - x k i) + G i (zT - xₙ k) := by
        rw [map_sub]; abel
      rw [hsplit]; have hdiff : 0 ≤ ‖-(G i zT - x k i) - G i (zT - xₙ k)‖ ^ 2 := sq_nonneg _
      have hexp1 := norm_add_sq_real (-(G i zT - x k i)) (G i (zT - xₙ k))
      have hexp2 := norm_sub_sq_real (-(G i zT - x k i)) (G i (zT - xₙ k))
      rw [norm_neg] at hexp1 hexp2; linarith
    have hsum1 : (∑ i, ‖x k i - G i (xₙ k)‖ ^ 2) ≤
        2 * ((∑ i, ‖G i zT - x k i‖ ^ 2) + ∑ i, ‖G i (zT - xₙ k)‖ ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq <| by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hcard : ((n - 1 : ℕ) : ℝ) ≤ N :=
      (Nat.cast_le.mpr (Nat.sub_le n 1)).trans (le_max_right 1 (n : ℝ))
    have hsumG : (∑ i, ‖G i (zT - xₙ k)‖ ^ 2) ≤ N * M * ‖zT - xₙ k‖ ^ 2 :=
      calc (∑ i, ‖G i (zT - xₙ k)‖ ^ 2)
          ≤ ∑ _i : Fin (n - 1), (M * ‖zT - xₙ k‖ ^ 2) := Finset.sum_le_sum fun i _ ↦
            ((pow_le_pow_left₀ (norm_nonneg _) ((G i).le_opNorm (zT - xₙ k)) 2).trans_eq
              (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_right (hMG i) (sq_nonneg _))
        _ = ((n - 1 : ℕ) : ℝ) * (M * ‖zT - xₙ k‖ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N * (M * ‖zT - xₙ k‖ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = N * M * ‖zT - xₙ k‖ ^ 2 := (mul_assoc N M _).symm
    have hsumA := le_mul_of_one_le_left
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖G i zT - x k i‖) hNM1
    linarith
  have hmaxγ_nn : 0 ≤ max 1 (1 / γ) := le_trans zero_le_one (le_max_left 1 (1 / γ))
  have hγ_inv : γ⁻¹ ≤ max 1 (1 / γ) := (one_div γ).symm.trans_le (le_max_right 1 (1 / γ))
  have hgrad_le : ‖affineSeparatorGrad γ G (x k) (y k) (xₙ k) (yₙ k)‖ ^ 2 ≤
      2 * N * M * max 1 (1 / γ) * ((∑ i, (‖G i zT - x k i‖ ^ 2 + ‖wT i - y k i‖ ^ 2)) +
        (‖zT - xₙ k‖ ^ 2 + ‖dualLast G wT - yₙ k‖ ^ 2)) := by
    rw [affineSeparatorGrad_norm_sq, Finset.sum_add_distrib]
    have h1 : γ⁻¹ * ‖(∑ i, (G i).adjoint (y k i)) + yₙ k‖ ^ 2 ≤
        max 1 (1 / γ) * (2 * N * M * ((∑ i, ‖wT i - y k i‖ ^ 2) + ‖dualLast G wT - yₙ k‖ ^ 2)) :=
      (mul_le_mul hγ_inv hdual_sq (sq_nonneg _) hmaxγ_nn).trans <| mul_le_mul_of_nonneg_left
        (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖wT i - y k i‖,
          sq_nonneg ‖dualLast G wT - yₙ k‖]) hmaxγ_nn
    have h2 := hprimal_sq.trans (le_mul_of_one_le_left
      (mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sq_nonneg _))) (le_max_left 1 (1 / γ)))
    linarith
  have hc_pos := psGradConstSafe_pos n γ hσ₀ hσ₁ hlamLow hlamLH G
  have hsep_ge := inertialPSRun_affineSeparator_ge_sum hlamLow hlam hlamₙ hrun k
  have hσ_pos : 0 < 1 - σ ^ 2 := by nlinarith
  have hmin_pos := lt_min hlamLow (one_div_pos.mpr (hlamLow.trans_le hlamLH))
  rw [inv_mul_le_iff₀ hc_pos]; refine hgrad_le.trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left hsep_ge hc_pos.le))
  dsimp only [psGradConstSafe, N, M, zT, wT, pTilde]; field_simp [hσ_pos.ne', hmin_pos.ne']; ring
/-- Lower bound $\frac{1}{c} \|\nabla \varphi_k\|_\gamma^2 \le \varphi_k(\tilde{p}^k)$ for $n \ge 2$
and nontrivial `H₀` under bounded proximal parameters. -/
theorem inertialPSRun_affineSeparator_ge_grad_sq (hn : 2 ≤ n) [Nontrivial H₀]
    {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow) (hlamLH : lamLow ≤ lamHigh)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    (psGradConst n γ σ lamLow lamHigh G)⁻¹ *
        ‖affineSeparatorGrad γ G (x k) (y k) (xₙ k) (yₙ k)‖ ^ 2 ≤
      affineSeparator G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) (inertialTilde α β p k) := by
  rw [← psGradConstSafe_eq_psGradConst (Nat.one_le_of_lt hn) γ σ lamLow lamHigh G]
  exact safe_affineSeparator_ge_grad_sq hlamLow hlamLH hlam hlamₙ hrun k
private lemma safe_grad_and_sep_le (hsol : (compositeSolSet G T Tₙ).Nonempty)
    {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow) (hlamLH : lamLow ≤ lamHigh)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    ‖affineSeparatorGrad γ G (x k) (y k) (xₙ k) (yₙ k)‖ ≤
        psGradConstSafe n γ σ lamLow lamHigh G * ‖p (k + 1) - inertialTilde α β p k‖ ∧
      affineSeparator G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) (inertialTilde α β p k) ≤
        psGradConstSafe n γ σ lamLow lamHigh G * ‖p (k + 1) - inertialTilde α β p k‖ ^ 2 := by
  obtain ⟨hσ₀, hσ₁, -, -, hprox, hproxₙ, -⟩ := isInertialPSRun_iff.mp hrun
  set g := affineSeparatorGrad γ G (x k) (y k) (xₙ k) (yₙ k)
  set c := psGradConstSafe n γ σ lamLow lamHigh G; set pTilde := inertialTilde α β p k
  set sep := affineSeparator G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) pTilde
  have hc_pos : 0 < c := psGradConstSafe_pos n γ hσ₀ hσ₁ hlamLow hlamLH G
  by_cases hg : g = 0
  · refine ⟨by rw [hg, norm_zero]; positivity, ?_⟩
    obtain ⟨pStar, hpStar⟩ := (extendedSolSet_nonempty_iff γ G T Tₙ).mpr hsol
    have hpStar_le := affineSeparator_nonpos_of_mem_extendedSolSet G
      (fun i ↦ (isInexactProxStep_iff.mp (hprox k i)).2.2.1)
      (isInexactProxStep_iff.mp (hproxₙ k)).2.2.1 hpStar
    have hconst : sep = affineSeparator G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) pStar := by
      dsimp only [sep]
      rw [affineSeparator_eq_inner_grad (γ := γ), affineSeparator_eq_inner_grad (γ := γ)]
      change ⟪pTilde, g⟫_ℝ - _ = ⟪pStar, g⟫_ℝ - _; rw [hg, inner_zero_right, inner_zero_right]
    exact (hconst.trans_le hpStar_le).trans (by positivity)
  · have hmem_cut := (inertialPSRun_mem_inter hrun hsol k).1
    rw [psCutHalfspace_eq_affineSublevel] at hmem_cut
    have hdiv := div_norm_le_norm_sub_of_mem_affineSublevel hg hmem_cut (p := pTilde)
    have hsep_eq : ⟪pTilde, g⟫_ℝ +
        (-((∑ i, ⟪x k i, y k i⟫_ℝ) + ⟪xₙ k, yₙ k⟫_ℝ + (∑ i, ε k i) + εₙ k)) = sep := by
      dsimp only [sep, g]; rw [affineSeparator_eq_inner_grad (γ := γ), sub_eq_add_neg]
    rw [hsep_eq] at hdiv; have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hgrad_sq := safe_affineSeparator_ge_grad_sq hlamLow hlamLH hlam hlamₙ hrun k
    have h1 : ‖g‖ ≤ c * ‖p (k + 1) - pTilde‖ := (inv_mul_le_iff₀ hc_pos).mp
      (((le_div_iff₀ hg_pos).mpr (by rwa [mul_assoc, ← sq])).trans hdiv)
    exact ⟨h1, ((div_le_iff₀ hg_pos).mp hdiv).trans
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring))⟩
private lemma safe_sum_eps_le (hsol : (compositeSolSet G T Tₙ).Nonempty)
    {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow) (hlamLH : lamLow ≤ lamHigh)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    (∑ i, ε k i) + εₙ k ≤ (σ ^ 2 / (1 - σ ^ 2)) * psGradConstSafe n γ σ lamLow lamHigh G *
      ‖p (k + 1) - inertialTilde α β p k‖ ^ 2 := by
  obtain ⟨hσ₀, hσ₁, -, -, hprox, hproxₙ, -⟩ := isInertialPSRun_iff.mp hrun
  have hsum_w : (∑ i, ε k i) + εₙ k ≤ σ ^ 2 / 2 *
      ((∑ i, ((lam k i)⁻¹ * ‖G i (primal (inertialTilde α β p k)) - x k i‖ ^ 2 +
          lam k i * ‖dual (inertialTilde α β p k) i - y k i‖ ^ 2)) +
        ((lamₙ k)⁻¹ * ‖primal (inertialTilde α β p k) - xₙ k‖ ^ 2 +
          lamₙ k * ‖dualLast G (dual (inertialTilde α β p k)) - yₙ k‖ ^ 2)) := by
    rw [mul_add, Finset.mul_sum]; exact add_le_add
      (Finset.sum_le_sum fun i _ ↦ inexactProxStep_eps_le (hprox k i))
      (inexactProxStep_eps_le (hproxₙ k))
  have hsep_w := (affineSeparator_inertialTilde_ge hσ₀ hσ₁ G α β p k
    (fun i ↦ hprox k i) (hproxₙ k)).1
  have hσ_pos : 0 < 1 - σ ^ 2 := by nlinarith
  have heps_sep := hsum_w.trans <| (le_of_eq (by field_simp [hσ_pos.ne'])).trans
    (mul_le_mul_of_nonneg_left hsep_w (div_nonneg (sq_nonneg σ) hσ_pos.le))
  exact (heps_sep.trans (mul_le_mul_of_nonneg_left
    (safe_grad_and_sep_le hsol hlamLow hlamLH hlam hlamₙ hrun k).2
    (div_nonneg (sq_nonneg σ) hσ_pos.le))).trans_eq (mul_assoc _ _ _).symm
/-- Upper bound $\|\nabla \varphi_k\|_\gamma \le c \|p^{k+1} - \tilde{p}^k\|_\gamma$ along an
inertial projective splitting run for $n \ge 2$ and nontrivial `H₀`. -/
theorem inertialPSRun_grad_norm_le (hn : 2 ≤ n) [Nontrivial H₀]
    (hsol : (compositeSolSet G T Tₙ).Nonempty) {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh)
    (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    ‖affineSeparatorGrad γ G (x k) (y k) (xₙ k) (yₙ k)‖ ≤
      psGradConst n γ σ lamLow lamHigh G * ‖p (k + 1) - inertialTilde α β p k‖ := by
  rw [← psGradConstSafe_eq_psGradConst (Nat.one_le_of_lt hn) γ σ lamLow lamHigh G]
  exact (safe_grad_and_sep_le hsol hlamLow hlamLH hlam hlamₙ hrun k).1
/-- Upper bound $\varphi_k(\tilde{p}^k) \le c \|p^{k+1} - \tilde{p}^k\|_\gamma^2$ along an inertial
projective splitting run for $n \ge 2$ and nontrivial `H₀`. -/
theorem inertialPSRun_affineSeparator_le (hn : 2 ≤ n) [Nontrivial H₀]
    (hsol : (compositeSolSet G T Tₙ).Nonempty) {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh)
    (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    affineSeparator G (x k) (y k) (xₙ k) (yₙ k) (ε k) (εₙ k) (inertialTilde α β p k) ≤
      psGradConst n γ σ lamLow lamHigh G * ‖p (k + 1) - inertialTilde α β p k‖ ^ 2 := by
  rw [← psGradConstSafe_eq_psGradConst (Nat.one_le_of_lt hn) γ σ lamLow lamHigh G]
  exact (safe_grad_and_sep_le hsol hlamLow hlamLH hlam hlamₙ hrun k).2
/-- Upper bound $\sum_{i=1}^n \varepsilon_i^k \le \frac{\sigma^2}{1 - \sigma^2} c
\|p^{k+1} - \tilde{p}^k\|_\gamma^2$ on total subproblem enlargement tolerances for $n \ge 2$ and
nontrivial `H₀`. -/
theorem inertialPSRun_sum_eps_le (hn : 2 ≤ n) [Nontrivial H₀]
    (hsol : (compositeSolSet G T Tₙ).Nonempty) {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh)
    (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    (∑ i, ε k i) + εₙ k ≤ (σ ^ 2 / (1 - σ ^ 2)) * psGradConst n γ σ lamLow lamHigh G *
      ‖p (k + 1) - inertialTilde α β p k‖ ^ 2 := by
  rw [← psGradConstSafe_eq_psGradConst (Nat.one_le_of_lt hn) γ σ lamLow lamHigh G]
  exact safe_sum_eps_le hsol hlamLow hlamLH hlam hlamₙ hrun k
/-- Square-summability and series/partial-sum upper bound
$\sum_{k=0}^\infty \|p^{k+1} - \tilde{p}^k\|_\gamma^2 \le \Omega_{(\alpha, \beta)}
d_\gamma(p^0, \mathcal{S}_e)^2$ under bounded $(\alpha_k)$ and $\ell^2$-summable $(\beta_k)$. -/
theorem inertialPSRun_summable_sub_inertialTilde_sq (hsol : (compositeSolSet G T Tₙ).Nonempty)
    (hα_bdd : BddAbove (Set.range α)) (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) :
    Summable (fun k ↦ ‖p (k + 1) - inertialTilde α β p k‖ ^ 2) ∧
      ∑' k, ‖p (k + 1) - inertialTilde α β p k‖ ^ 2 ≤
        inertialOmega α β * Metric.infDist (p 0) (extendedSolSet γ G T Tₙ) ^ 2 ∧
      ∀ k, ∑ j ∈ Finset.range (k + 1), ‖p (j + 1) - inertialTilde α β p j‖ ^ 2 ≤
        inertialOmega α β * Metric.infDist (p 0) (extendedSolSet γ G T Tₙ) ^ 2 := by
  obtain ⟨hS_ne, hH_cl, hH_cv, hS_sub, hstep⟩ := inertialPSRun_haugazeau_setup hrun hsol
  obtain ⟨-, -, hα_nn, hβ_nn, -, -, -⟩ := isInertialPSRun_iff.mp hrun
  exact haugazeau_summable_and_tsum_inertialTilde_le hS_ne hH_cl hH_cv hS_sub hstep
    hα_nn hα_bdd hβ_nn hβ_sum
private lemma tendsto_dualLast_of_tendsto {α_idx : Type*} {l : Filter α_idx}
    {w : α_idx → ∀ i, H i} {wStar : ∀ i, H i} (hw : ∀ i, Tendsto (fun k ↦ w k i) l (𝓝 (wStar i))) :
    Tendsto (fun k ↦ dualLast G (w k)) l (𝓝 (dualLast G wStar)) := by
  simp_rw [dualLast_def]; exact (tendsto_finsetSum Finset.univ fun i _ ↦
    ((G i).adjoint.continuous.tendsto (wStar i)).comp (hw i)).neg
private lemma tendsto_diff_zero_of_enlarged_sub {q r : ℕ → EnlargedSpace γ H₀ H}
    (hsub : Tendsto (fun k ↦ q k - r k) atTop (𝓝 0))
    (hq : (∀ i, Tendsto (fun k ↦ G i (primal (q k)) - x k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ primal (q k) - xₙ k) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k ↦ dual (q k) i - y k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ dualLast G (dual (q k)) - yₙ k) atTop (𝓝 0)) :
    (∀ i, Tendsto (fun k ↦ G i (primal (r k)) - x k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ primal (r k) - xₙ k) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k ↦ dual (r k) i - y k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ dualLast G (dual (r k)) - yₙ k) atTop (𝓝 0) := by
  obtain ⟨hz_sub, hw_sub⟩ := tendsto_enlarged_iff.mp hsub
  simp only [primal_sub, primal_zero] at hz_sub; simp only [dual_sub, dual_zero] at hw_sub
  have hwn_sub : Tendsto (fun k ↦ dualLast G (dual (q k)) - dualLast G (dual (r k))) atTop (𝓝 0) :=
    by have hd := tendsto_dualLast_of_tendsto (G := G) (wStar := 0) hw_sub; rw [dualLast_zero] at hd
       exact hd.congr fun k ↦ dualLast_sub G (dual (q k)) (dual (r k))
  obtain ⟨hqGx, hqz, hqw, hqwn⟩ := hq; refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · have hG := ((G i).continuous.tendsto 0).comp hz_sub; rw [map_zero] at hG
    have hG' : Tendsto (fun k ↦ G i (primal (q k)) - G i (primal (r k))) atTop (𝓝 0) :=
      hG.congr fun k ↦ map_sub (G i) (primal (q k)) (primal (r k))
    simpa only [sub_zero] using ((hqGx i).sub hG').congr fun k ↦ by abel
  · simpa only [sub_zero] using (hqz.sub hz_sub).congr fun k ↦ by abel
  · simpa only [sub_zero] using ((hqw i).sub (hw_sub i)).congr fun k ↦ by abel
  · simpa only [sub_zero] using (hqwn.sub hwn_sub).congr fun k ↦ by abel
/-- Asymptotic vanishing of dual optimality residuals $y_n^k + \sum_i G_i^* y_i^k \to 0$ and
primal consensus residuals $x_i^k - G_i x_n^k \to 0$ along `IsInertialPSRun`. -/
theorem inertialPSRun_tendsto_residuals_zero (hsol : (compositeSolSet G T Tₙ).Nonempty)
    {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow) (hlamLH : lamLow ≤ lamHigh)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hα_bdd : BddAbove (Set.range α)) (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) :
    Tendsto (fun k ↦ yₙ k + ∑ i, (G i).adjoint (y k i)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ x k i - G i (xₙ k)) atTop (𝓝 0) := by
  have hdisp_sq :=
    (inertialPSRun_summable_sub_inertialTilde_sq hsol hα_bdd hβ_sum hrun).1.tendsto_atTop_zero
  have hgrad_sq : Tendsto
      (fun k ↦ ‖affineSeparatorGrad γ G (x k) (y k) (xₙ k) (yₙ k)‖ ^ 2) atTop (𝓝 0) := by
    have hub := hdisp_sq.const_mul (psGradConstSafe n γ σ lamLow lamHigh G ^ 2)
    rw [mul_zero] at hub; refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hub
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (safe_grad_and_sep_le hsol hlamLow hlamLH hlam hlamₙ hrun k).1 2).trans_eq (mul_pow _ _ 2)
  refine ⟨tendsto_zero_of_norm_sq ?_, fun i ↦ tendsto_zero_of_norm_sq
    (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (grad_component_sq_le G (x k) (y k) (xₙ k) (yₙ k)).2 i) hgrad_sq)⟩
  have hub := hgrad_sq.const_mul γ; rw [mul_zero] at hub
  exact squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by
    rw [add_comm (yₙ k)]; exact (grad_component_sq_le G (x k) (y k) (xₙ k) (yₙ k)).1) hub
/-- Asymptotic vanishing $\varepsilon_i^k \to 0$ and $\varepsilon_n^k \to 0$ of all subproblem
enlargement tolerances along `IsInertialPSRun`. -/
theorem inertialPSRun_tendsto_eps_zero (hsol : (compositeSolSet G T Tₙ).Nonempty)
    {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow) (hlamLH : lamLow ≤ lamHigh)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hα_bdd : BddAbove (Set.range α)) (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) :
    (∀ i, Tendsto (fun k ↦ ε k i) atTop (𝓝 0)) ∧ Tendsto εₙ atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, hprox, hproxₙ, -⟩ := isInertialPSRun_iff.mp hrun
  have hdisp_sq :=
    (inertialPSRun_summable_sub_inertialTilde_sq hsol hα_bdd hβ_sum hrun).1.tendsto_atTop_zero
  have hub := hdisp_sq.const_mul ((σ ^ 2 / (1 - σ ^ 2)) * psGradConstSafe n γ σ lamLow lamHigh G)
  rw [mul_zero] at hub; have hsum_zero : Tendsto (fun k ↦ (∑ i, ε k i) + εₙ k) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ add_nonneg
        (Finset.sum_nonneg fun i _ ↦ (isInexactProxStep_iff.mp (hprox k i)).2.1)
        (isInexactProxStep_iff.mp (hproxₙ k)).2.1)
      (safe_sum_eps_le hsol hlamLow hlamLH hlam hlamₙ hrun) hub
  refine ⟨fun i ↦ squeeze_zero (fun k ↦ (isInexactProxStep_iff.mp (hprox k i)).2.1) (fun k ↦
      (Finset.single_le_sum (f := fun j ↦ ε k j)
        (fun j _ ↦ (isInexactProxStep_iff.mp (hprox k j)).2.1) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (isInexactProxStep_iff.mp (hproxₙ k)).2.1)) hsum_zero,
    squeeze_zero (fun k ↦ (isInexactProxStep_iff.mp (hproxₙ k)).2.1)
      (fun k ↦ le_add_of_nonneg_left
        (Finset.sum_nonneg fun j _ ↦ (isInexactProxStep_iff.mp (hprox k j)).2.1)) hsum_zero⟩
/-- Asymptotic vanishing of proximal displacements around anchored extrapolations $\tilde{p}^k$:
$G_i \tilde{z}^k - x_i^k \to 0$, $\tilde{z}^k - x_n^k \to 0$, $\tilde{w}_i^k - y_i^k \to 0$, and
$\tilde{w}_n^k - y_n^k \to 0$. -/
theorem inertialPSRun_tendsto_inertialTilde_diff_zero (hsol : (compositeSolSet G T Tₙ).Nonempty)
    {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow) (hlamLH : lamLow ≤ lamHigh)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hα_bdd : BddAbove (Set.range α)) (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) :
    (∀ i, Tendsto (fun k ↦ G i (primal (inertialTilde α β p k)) - x k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ primal (inertialTilde α β p k) - xₙ k) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k ↦ dual (inertialTilde α β p k) i - y k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ dualLast G (dual (inertialTilde α β p k)) - yₙ k) atTop (𝓝 0) := by
  obtain ⟨hσ₀, hσ₁, -, -, -, -, -⟩ := isInertialPSRun_iff.mp hrun
  have hdisp_sq :=
    (inertialPSRun_summable_sub_inertialTilde_sq hsol hα_bdd hβ_sum hrun).1.tendsto_atTop_zero
  set μ : ℝ := (1 - σ ^ 2) * min lamLow (1 / lamHigh) / 2
  have hμ_pos : 0 < μ := div_pos (mul_pos (by nlinarith)
    (lt_min hlamLow (one_div_pos.mpr (hlamLow.trans_le hlamLH)))) two_pos
  let S : ℕ → ℝ := fun k ↦ (∑ i, (‖G i (primal (inertialTilde α β p k)) - x k i‖ ^ 2 +
      ‖dual (inertialTilde α β p k) i - y k i‖ ^ 2)) +
    (‖primal (inertialTilde α β p k) - xₙ k‖ ^ 2 +
      ‖dualLast G (dual (inertialTilde α β p k)) - yₙ k‖ ^ 2)
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hub := hdisp_sq.const_mul (psGradConstSafe n γ σ lamLow lamHigh G / μ); rw [mul_zero] at hub
  have hS_zero : Tendsto S atTop (𝓝 0) := squeeze_zero hS_nn (fun k ↦ by
    have h1 := inertialPSRun_affineSeparator_ge_sum hlamLow hlam hlamₙ hrun k
    have h2 := (safe_grad_and_sep_le hsol hlamLow hlamLH hlam hlamₙ hrun k).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ_pos, mul_comm]; exact h1.trans h2) hub
  have hblock_le : ∀ k i, ‖G i (primal (inertialTilde α β p k)) - x k i‖ ^ 2 +
      ‖dual (inertialTilde α β p k) i - y k i‖ ^ 2 ≤ S k := fun k i ↦
    (Finset.single_le_sum (f := fun j ↦ ‖G j (primal (inertialTilde α β p k)) - x k j‖ ^ 2 +
        ‖dual (inertialTilde α β p k) j - y k j‖ ^ 2)
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hlast_le : ∀ k, ‖primal (inertialTilde α β p k) - xₙ k‖ ^ 2 +
      ‖dualLast G (dual (inertialTilde α β p k)) - yₙ k‖ ^ 2 ≤ S k := fun k ↦
    le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact ⟨fun i ↦ tendsto_zero_of_norm_sq (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (le_add_of_nonneg_right (sq_nonneg _)).trans (hblock_le k i)) hS_zero),
    tendsto_zero_of_norm_sq (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (le_add_of_nonneg_right (sq_nonneg _)).trans (hlast_le k)) hS_zero),
    fun i ↦ tendsto_zero_of_norm_sq (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (le_add_of_nonneg_left (sq_nonneg _)).trans (hblock_le k i)) hS_zero),
    tendsto_zero_of_norm_sq (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (le_add_of_nonneg_left (sq_nonneg _)).trans (hlast_le k)) hS_zero)⟩
/-- Asymptotic vanishing of proximal displacements around Polyak extrapolations $\hat{p}^k$:
$G_i \hat{z}^k - x_i^k \to 0$, $\hat{z}^k - x_n^k \to 0$, $\hat{w}_i^k - y_i^k \to 0$, and
$\hat{w}_n^k - y_n^k \to 0$. -/
theorem inertialPSRun_tendsto_inertialHat_diff_zero (hsol : (compositeSolSet G T Tₙ).Nonempty)
    {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow) (hlamLH : lamLow ≤ lamHigh)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hα_bdd : BddAbove (Set.range α)) (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) :
    (∀ i, Tendsto (fun k ↦ G i (primal (inertialHat α p k)) - x k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ primal (inertialHat α p k) - xₙ k) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k ↦ dual (inertialHat α p k) i - y k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ dualLast G (dual (inertialHat α p k)) - yₙ k) atTop (𝓝 0) := by
  obtain ⟨-, -, hα_nn, hβ_nn, -, -, -⟩ := isInertialPSRun_iff.mp hrun
  set αBar : ℝ := ⨆ k, α k; set d₀ : ℝ := Metric.infDist (p 0) (extendedSolSet γ G T Tₙ)
  have hαBar_nn : 0 ≤ αBar := iSup_nonneg_of_nonneg hα_nn hα_bdd
  have hub := (tendsto_zero_of_nonneg_of_summable_sq hβ_nn hβ_sum).mul_const ((1 + 2 * αBar) * d₀)
  rw [zero_mul] at hub
  have hsub : Tendsto (fun k ↦ inertialTilde α β p k - inertialHat α p k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      ?_) hub
    rw [inertialTilde_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hβ_nn k)]
    refine mul_le_mul_of_nonneg_left ?_ (hβ_nn k)
    have hhat : inertialHat α p k - p 0 =
        (p k - p 0) + α k • ((p k - p 0) - (p (k - 1) - p 0)) := by
      rw [inertialHat_def, sub_sub_sub_cancel_right]; abel
    rw [hhat]; have hbd_k := inertialPSRun_norm_sub_init_le hrun hsol k
    have hbd_prev := inertialPSRun_norm_sub_init_le hrun hsol (k - 1)
    calc ‖(p k - p 0) + α k • ((p k - p 0) - (p (k - 1) - p 0))‖
        ≤ ‖p k - p 0‖ + ‖α k • ((p k - p 0) - (p (k - 1) - p 0))‖ := norm_add_le _ _
      _ = ‖p k - p 0‖ + α k * ‖(p k - p 0) - (p (k - 1) - p 0)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hα_nn k)]
      _ ≤ d₀ + αBar * (d₀ + d₀) := add_le_add hbd_k (mul_le_mul (le_ciSup hα_bdd k)
          ((norm_sub_le _ _).trans (add_le_add hbd_k hbd_prev)) (norm_nonneg _) hαBar_nn)
      _ = (1 + 2 * αBar) * d₀ := by ring
  exact tendsto_diff_zero_of_enlarged_sub hsub
    (inertialPSRun_tendsto_inertialTilde_diff_zero hsol hlamLow hlamLH hlam hlamₙ hα_bdd hβ_sum
      hrun)
/-- Asymptotic vanishing of proximal displacements around iterates $p^k$:
$G_i z^k - x_i^k \to 0$, $z^k - x_n^k \to 0$, $w_i^k - y_i^k \to 0$, and $w_n^k - y_n^k \to 0$. -/
theorem inertialPSRun_tendsto_iter_diff_zero (hsol : (compositeSolSet G T Tₙ).Nonempty)
    {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow) (hlamLH : lamLow ≤ lamHigh)
    (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh) (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh)
    (hα_bdd : BddAbove (Set.range α)) (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) :
    (∀ i, Tendsto (fun k ↦ G i (primal (p k)) - x k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ primal (p k) - xₙ k) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k ↦ dual (p k) i - y k i) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ dualLast G (dual (p k)) - yₙ k) atTop (𝓝 0) := by
  obtain ⟨-, -, hα_nn, -, -, -, -⟩ := isInertialPSRun_iff.mp hrun
  have hstep_zero : Tendsto (fun j ↦ ‖p (j + 1) - p j‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_of_norm_sq
      (inertialPSRun_summable_norm_succ_sub_sq hrun hsol).1.tendsto_atTop_zero)
  have hprev_zero : Tendsto (fun k ↦ ‖p k - p (k - 1)‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (hstep_zero.congr fun _ ↦ rfl)
  have hub := hprev_zero.const_mul (⨆ k, α k); rw [mul_zero] at hub
  have hsub : Tendsto (fun k ↦ inertialHat α p k - p k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hub
    rw [inertialHat_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hα_nn k)]
    exact mul_le_mul_of_nonneg_right (le_ciSup hα_bdd k) (norm_nonneg _)
  exact tendsto_diff_zero_of_enlarged_sub hsub
    (inertialPSRun_tendsto_inertialHat_diff_zero hsol hlamLow hlamLH hlam hlamₙ hα_bdd hβ_sum hrun)
/-- Every sequential weak cluster point of $(p^k)$ along `IsInertialPSRun` belongs to the
extended-solution set $\mathcal{S}_e$. -/
theorem inertialPSRun_weakClusterPt_mem_extendedSolSet
    (hT : ∀ i, IsMaximalMonotone (T i)) (hTₙ : IsMaximalMonotone Tₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh)
    (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh) (hα_bdd : BddAbove (Set.range α))
    (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {pBar : EnlargedSpace γ H₀ H}
    (hweak : Tendsto (fun j ↦ toWeakSpace ℝ (EnlargedSpace γ H₀ H) (p (φ j))) atTop
      (𝓝 (toWeakSpace ℝ (EnlargedSpace γ H₀ H) pBar))) : pBar ∈ extendedSolSet γ G T Tₙ := by
  obtain ⟨-, -, -, -, hprox, hproxₙ, -⟩ := isInertialPSRun_iff.mp hrun
  obtain ⟨hz_w, hw_w⟩ := tendsto_toWeakSpace_enlarged_iff.mp hweak
  obtain ⟨hres_dual, hres_prim⟩ :=
    inertialPSRun_tendsto_residuals_zero hsol hlamLow hlamLH hlam hlamₙ hα_bdd hβ_sum hrun
  obtain ⟨hε_lim, hεₙ_lim⟩ :=
    inertialPSRun_tendsto_eps_zero hsol hlamLow hlamLH hlam hlamₙ hα_bdd hβ_sum hrun
  obtain ⟨-, hzxₙ, hwy, -⟩ :=
    inertialPSRun_tendsto_iter_diff_zero hsol hlamLow hlamLH hlam hlamₙ hα_bdd hβ_sum hrun
  have hxₙ_w : Tendsto (fun j ↦ toWeakSpace ℝ H₀ (xₙ (φ j))) atTop
      (𝓝 (toWeakSpace ℝ H₀ (primal pBar))) := by
    have hd := ((toWeakSpaceCLM ℝ H₀).continuous.tendsto 0).comp (hzxₙ.comp hφ.tendsto_atTop)
    rw [map_zero] at hd; simpa only [sub_zero] using (hz_w.sub hd).congr fun j ↦ by
      change toWeakSpace ℝ H₀ (primal (p (φ j))) -
        toWeakSpace ℝ H₀ (primal (p (φ j)) - xₙ (φ j)) = toWeakSpace ℝ H₀ (xₙ (φ j))
      rw [← map_sub]; congr 1; abel
  have hy_w : ∀ i, Tendsto (fun j ↦ toWeakSpace ℝ (H i) (y (φ j) i)) atTop
      (𝓝 (toWeakSpace ℝ (H i) (dual pBar i))) := fun i ↦ by
    have hd := ((toWeakSpaceCLM ℝ (H i)).continuous.tendsto 0).comp ((hwy i).comp hφ.tendsto_atTop)
    rw [map_zero] at hd; simpa only [sub_zero] using ((hw_w i).sub hd).congr fun j ↦ by
      change toWeakSpace ℝ (H i) (dual (p (φ j)) i) -
        toWeakSpace ℝ (H i) (dual (p (φ j)) i - y (φ j) i) = toWeakSpace ℝ (H i) (y (φ j) i)
      rw [← map_sub]; congr 1; abel
  have hprimal_sub : ∀ i, Tendsto (fun j ↦ G i (xₙ (φ j)) - x (φ j) i) atTop (𝓝 0) := fun i ↦ by
    have hn := ((hres_prim i).comp hφ.tendsto_atTop).neg; rw [neg_zero] at hn
    exact hn.congr fun j ↦ by dsimp only [Function.comp_def]; abel
  rw [mem_extendedSolSet_iff, dualLast_def]; exact mem_graph_family_of_tendsto_sum_adjoint hTₙ hT G
    (fun j ↦ (isInexactProxStep_iff.mp (hproxₙ (φ j))).2.2.1)
    (fun j i ↦ (isInexactProxStep_iff.mp (hprox (φ j) i)).2.2.1)
    hxₙ_w hy_w (hεₙ_lim.comp hφ.tendsto_atTop) (fun i ↦ (hε_lim i).comp hφ.tendsto_atTop)
    hprimal_sub (hres_dual.comp hφ.tendsto_atTop)
/-- **Strong convergence of inertial inexact projective splitting**: along any `IsInertialPSRun`
with maximally monotone operators, nonempty composite solution set, bounded proximal parameters
$\lambda_i^k \in [\underline{\lambda}, \overline{\lambda}]$, bounded $(\alpha_k)$, and
$\ell^2$-summable $(\beta_k)$, $(p^k)$ converges strongly to $p^* = P_{\mathcal{S}_e}(p^0) \in
\mathcal{S}_e$, its primal component $z^*$ solves the composite monotone inclusion, and all primal,
dual, and subproblem sequences converge strongly to their corresponding limit coordinates. -/
theorem inertialPSRun_strong_convergence
    (hT : ∀ i, IsMaximalMonotone (T i)) (hTₙ : IsMaximalMonotone Tₙ)
    (hsol : (compositeSolSet G T Tₙ).Nonempty) {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh)
    (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh) (hα_bdd : BddAbove (Set.range α))
    (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) :
    let pStar := Metric.nearestPointProj (extendedSolSet γ G T Tₙ) (p 0)
    pStar ∈ extendedSolSet γ G T Tₙ ∧ primal pStar ∈ compositeSolSet G T Tₙ ∧
      Tendsto p atTop (𝓝 pStar) ∧ Tendsto (fun k ↦ primal (p k)) atTop (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ dual (p k) i) atTop (𝓝 (dual pStar i))) ∧
      Tendsto (fun k ↦ dualLast G (dual (p k))) atTop (𝓝 (dualLast G (dual pStar))) ∧
      (∀ i, Tendsto (fun k ↦ x k i) atTop (𝓝 (G i (primal pStar)))) ∧
      Tendsto xₙ atTop (𝓝 (primal pStar)) ∧
      (∀ i, Tendsto (fun k ↦ y k i) atTop (𝓝 (dual pStar i))) ∧
      Tendsto yₙ atTop (𝓝 (dualLast G (dual pStar))) := by
  let S := extendedSolSet γ G T Tₙ; let pStar := Metric.nearestPointProj S (p 0)
  have hS_ne : S.Nonempty := (extendedSolSet_nonempty_iff γ G T Tₙ).mpr hsol
  have hS_cl : IsClosed S := isClosed_extendedSolSet G hT hTₙ
  have hS_cv : Convex ℝ S := convex_extendedSolSet G hT hTₙ
  have hunp : p 0 ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_cl hS_cv]; trivial
  have hpStar_mem : pStar ∈ S := Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hp_conv : Tendsto p atTop (𝓝 pStar) := (haugazeau_tendsto_nearestPointProj hS_ne hS_cl hS_cv
    (inertialPSRun_norm_sub_init_le hrun hsol) fun _ hφ _ hw ↦
      inertialPSRun_weakClusterPt_mem_extendedSolSet hT hTₙ hsol hlamLow hlamLH hlam hlamₙ hα_bdd
        hβ_sum hrun hφ hw).1
  obtain ⟨hz_conv, hw_conv⟩ := tendsto_enlarged_iff.mp hp_conv
  have hwn_conv := tendsto_dualLast_of_tendsto (G := G) hw_conv
  obtain ⟨hGx, hzxₙ, hwy, hwnyₙ⟩ :=
    inertialPSRun_tendsto_iter_diff_zero hsol hlamLow hlamLH hlam hlamₙ hα_bdd hβ_sum hrun
  refine ⟨hpStar_mem, primal_mem_compositeSolSet_of_mem_extendedSolSet hpStar_mem, hp_conv,
    hz_conv, hw_conv, hwn_conv, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · simpa only [sub_zero] using ((((G i).continuous.tendsto (primal pStar)).comp hz_conv).sub
      (hGx i)).congr fun k ↦ by dsimp only [Function.comp_def]; abel
  · simpa only [sub_zero] using (hz_conv.sub hzxₙ).congr fun k ↦ by abel
  · simpa only [sub_zero] using ((hw_conv i).sub (hwy i)).congr fun k ↦ by abel
  · simpa only [sub_zero] using (hwn_conv.sub hwnyₙ).congr fun k ↦ by abel
end ConvergenceAnalysis

/-! ### 3. Approximate Solutions and Pointwise Iteration-Complexity -/

section IterationComplexity
variable {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]
/-- Primal-dual enlargement approximate solution of tolerance $\rho$ for the composite monotone
inclusion problem: nonnegative tolerances $\varepsilon_i \ge 0$, enlargement inclusions
$y_i \in T_i^{[\varepsilon_i]}(x_i)$, total enlargement sum $\sum_{i=1}^n \varepsilon_i \le \rho$,
dual residual $\|\sum_{i=1}^{n-1} G_i^* y_i + y_n\| \le \rho$, and primal consensus residuals
$\|x_i - G_i x_n\| \le \rho$. -/
def IsApproxCompositeSol (G : ∀ i, H₀ →L[ℝ] H i) (T : ∀ i, H i → Set (H i)) (Tₙ : H₀ → Set H₀)
    (ρ : ℝ) (x y : ∀ i, H i) (xₙ yₙ : H₀) (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) : Prop :=
  (∀ i, 0 ≤ ε i) ∧ 0 ≤ εₙ ∧ (∀ i, y i ∈ enlargement (ε i) (T i) (x i)) ∧
    yₙ ∈ enlargement εₙ Tₙ xₙ ∧ (∑ i, ε i) + εₙ ≤ ρ ∧
    ‖(∑ i, (G i).adjoint (y i)) + yₙ‖ ≤ ρ ∧ ∀ i, ‖x i - G i xₙ‖ ≤ ρ
theorem isApproxCompositeSol_def (G : ∀ i, H₀ →L[ℝ] H i) (T : ∀ i, H i → Set (H i))
    (Tₙ : H₀ → Set H₀) (ρ : ℝ) (x y : ∀ i, H i) (xₙ yₙ : H₀) (ε : Fin (n - 1) → ℝ) (εₙ : ℝ) :
    IsApproxCompositeSol G T Tₙ ρ x y xₙ yₙ ε εₙ ↔
      (∀ i, 0 ≤ ε i) ∧ 0 ≤ εₙ ∧ (∀ i, y i ∈ enlargement (ε i) (T i) (x i)) ∧
        yₙ ∈ enlargement εₙ Tₙ xₙ ∧ (∑ i, ε i) + εₙ ≤ ρ ∧
        ‖(∑ i, (G i).adjoint (y i)) + yₙ‖ ≤ ρ ∧ ∀ i, ‖x i - G i xₙ‖ ≤ ρ := Iff.rfl
@[simp, grind =] theorem isApproxCompositeSol_iff {G : ∀ i, H₀ →L[ℝ] H i}
    {T : ∀ i, H i → Set (H i)} {Tₙ : H₀ → Set H₀} {ρ : ℝ} {x y : ∀ i, H i} {xₙ yₙ : H₀}
    {ε : Fin (n - 1) → ℝ} {εₙ : ℝ} :
    IsApproxCompositeSol G T Tₙ ρ x y xₙ yₙ ε εₙ ↔
      (∀ i, 0 ≤ ε i) ∧ 0 ≤ εₙ ∧ (∀ i, y i ∈ enlargement (ε i) (T i) (x i)) ∧
        yₙ ∈ enlargement εₙ Tₙ xₙ ∧ (∑ i, ε i) + εₙ ≤ ρ ∧
        ‖(∑ i, (G i).adjoint (y i)) + yₙ‖ ≤ ρ ∧ ∀ i, ‖x i - G i xₙ‖ ≤ ρ := Iff.rfl
/-- At zero tolerance $\rho = 0$, any approximate solution of maximally monotone operators yields an
exact composite solution $x_n \in \mathcal{S}$. -/
theorem mem_compositeSolSet_of_isApproxCompositeSol_zero {G : ∀ i, H₀ →L[ℝ] H i}
    {T : ∀ i, H i → Set (H i)} (hT : ∀ i, IsMaximalMonotone (T i))
    {Tₙ : H₀ → Set H₀} (hTₙ : IsMaximalMonotone Tₙ)
    {x y : ∀ i, H i} {xₙ yₙ : H₀} {ε : Fin (n - 1) → ℝ} {εₙ : ℝ}
    (happrox : IsApproxCompositeSol G T Tₙ 0 x y xₙ yₙ ε εₙ) : xₙ ∈ compositeSolSet G T Tₙ := by
  obtain ⟨hε_nn, hεₙ_nn, hy_mem, hyₙ_mem, hsum_le, hdual_le, hprim_le⟩ :=
    isApproxCompositeSol_iff.mp happrox
  have hsum_nn : 0 ≤ ∑ i, ε i := Finset.sum_nonneg fun i _ ↦ hε_nn i
  have hsum_zero : ∑ i, ε i = 0 := by linarith
  have hε_zero : ∀ i, ε i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hε_nn j).mp hsum_zero i (Finset.mem_univ i)
  have hεₙ_zero : εₙ = 0 := by linarith
  have hyₙ_eq : yₙ = dualLast G y := by
    rw [dualLast_def]; exact eq_neg_of_add_eq_zero_right (norm_le_zero_iff.mp hdual_le)
  have hx_eq : ∀ i, x i = G i xₙ := fun i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hprim_le i))
  rw [mem_compositeSolSet_iff]; refine ⟨y, fun i ↦ ?_, ?_⟩
  · have hm := hy_mem i
    rwa [hε_zero i, hx_eq i, enlargement_zero_eq_of_isMaximalMonotone (hT i)] at hm
  · rwa [hεₙ_zero, hyₙ_eq, enlargement_zero_eq_of_isMaximalMonotone hTₙ] at hyₙ_mem
section ComplexityRun
variable {γ : ℝ} [hγ : Fact (0 < γ)] {σ : ℝ} {G : ∀ i, H₀ →L[ℝ] H i}
  {T : ∀ i, H i → Set (H i)} {Tₙ : H₀ → Set H₀} {p : ℕ → EnlargedSpace γ H₀ H} {α β : ℕ → ℝ}
  {lam : ℕ → Fin (n - 1) → ℝ} {lamₙ : ℕ → ℝ} {x y : ℕ → ∀ i, H i} {xₙ yₙ : ℕ → H₀}
  {ε : ℕ → Fin (n - 1) → ℝ} {εₙ : ℕ → ℝ}
/-- **Pointwise iteration-complexity of inertial inexact projective splitting**: for $n \ge 2$ and
nontrivial `H₀`, at every horizon $k \ge 0$ there exists an iterate $\ell \in \{0, \dots, k\}$
achieving $\mathcal{O}(1/\sqrt{k+1})$ primal-dual consensus and optimality residuals and
$\mathcal{O}(1/(k+1))$ total subproblem enlargement sum. -/
theorem inertialPSRun_iteration_complexity (hn : 2 ≤ n) [Nontrivial H₀]
    (hsol : (compositeSolSet G T Tₙ).Nonempty) {lamLow lamHigh : ℝ} (hlamLow : 0 < lamLow)
    (hlamLH : lamLow ≤ lamHigh) (hlam : ∀ k i, lam k i ∈ Set.Icc lamLow lamHigh)
    (hlamₙ : ∀ k, lamₙ k ∈ Set.Icc lamLow lamHigh) (hα_bdd : BddAbove (Set.range α))
    (hβ_sum : Summable (fun k ↦ (β k) ^ 2))
    (hrun : IsInertialPSRun σ G T Tₙ p α β lam lamₙ x y xₙ yₙ ε εₙ) (k : ℕ) :
    ∃ ℓ ≤ k, (∀ i, y ℓ i ∈ enlargement (ε ℓ i) (T i) (x ℓ i)) ∧
      yₙ ℓ ∈ enlargement (εₙ ℓ) Tₙ (xₙ ℓ) ∧
      ‖(∑ i, (G i).adjoint (y ℓ i)) + yₙ ℓ‖ ≤
        ((n : ℝ) * maxOpNormSq G * Metric.infDist (p 0) (extendedSolSet γ G T Tₙ) /
            Real.sqrt ((k : ℝ) + 1)) *
          ((4 * Real.sqrt γ * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) /
            ((1 - σ ^ 2) * min lamLow (1 / lamHigh))) ∧
      (∀ i, ‖x ℓ i - G i (xₙ ℓ)‖ ≤
        ((n : ℝ) * maxOpNormSq G * Metric.infDist (p 0) (extendedSolSet γ G T Tₙ) /
            Real.sqrt ((k : ℝ) + 1)) *
          ((4 * max 1 (1 / γ) * Real.sqrt (inertialOmega α β)) /
            ((1 - σ ^ 2) * min lamLow (1 / lamHigh)))) ∧
      (∑ i, ε ℓ i) + εₙ ℓ ≤
        ((n : ℝ) * maxOpNormSq G * Metric.infDist (p 0) (extendedSolSet γ G T Tₙ) ^ 2 /
            ((k : ℝ) + 1)) *
          ((4 * σ ^ 2 * max 1 (1 / γ) * inertialOmega α β) /
            ((1 - σ ^ 2) ^ 2 * min lamLow (1 / lamHigh))) := by
  obtain ⟨hσ₀, hσ₁, hα_nn, hβ_nn, hprox, hproxₙ, -⟩ := isInertialPSRun_iff.mp hrun
  let u : ℕ → ℝ := fun j ↦ ‖p (j + 1) - inertialTilde α β p j‖ ^ 2
  obtain ⟨ℓ, hℓ_mem, hℓ_min⟩ := Finset.exists_min_image (Finset.range (k + 1)) u
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hℓ_le : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_mem)
  set d₀ : ℝ := Metric.infDist (p 0) (extendedSolSet γ G T Tₙ)
  set Ω : ℝ := inertialOmega α β; set c : ℝ := psGradConst n γ σ lamLow lamHigh G
  have hd₀_nn : 0 ≤ d₀ := Metric.infDist_nonneg
  have hΩ_nn : 0 ≤ Ω := (inertialOmega_pos hα_nn hα_bdd hβ_nn hβ_sum).le
  have hc_nn : 0 ≤ c := (psGradConst_pos (Nat.one_le_of_lt hn) γ hσ₀ hσ₁ hlamLow hlamLH G).le
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  have hu_le : u ℓ ≤ Ω * d₀ ^ 2 / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ hk_pos, mul_comm, show ((k : ℝ) + 1) * u ℓ =
      ∑ _j ∈ Finset.range (k + 1), u ℓ by simp [Finset.sum_const, nsmul_eq_mul]]
    exact (Finset.sum_le_sum fun j hj ↦ hℓ_min j hj).trans
      ((inertialPSRun_summable_sub_inertialTilde_sq hsol hα_bdd hβ_sum hrun).2.2 k)
  have hdisp_le : ‖p (ℓ + 1) - inertialTilde α β p ℓ‖ ≤
      Real.sqrt Ω * d₀ / Real.sqrt ((k : ℝ) + 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_le_sqrt hu_le).trans_eq <| by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hΩ_nn, Real.sqrt_sq hd₀_nn]
  have hgrad_le : ‖affineSeparatorGrad γ G (x ℓ) (y ℓ) (xₙ ℓ) (yₙ ℓ)‖ ≤
      c * (Real.sqrt Ω * d₀ / Real.sqrt ((k : ℝ) + 1)) :=
    (inertialPSRun_grad_norm_le hn hsol hlamLow hlamLH hlam hlamₙ hrun ℓ).trans
      (mul_le_mul_of_nonneg_left hdisp_le hc_nn)
  obtain ⟨hdual_comp, hprim_comp⟩ := grad_component_sq_le (γ := γ) G (x ℓ) (y ℓ) (xₙ ℓ) (yₙ ℓ)
  refine ⟨ℓ, hℓ_le, fun i ↦ (isInexactProxStep_iff.mp (hprox ℓ i)).2.2.1,
    (isInexactProxStep_iff.mp (hproxₙ ℓ)).2.2.1, ?_, fun i ↦ ?_, ?_⟩
  · have hnorm_le : ‖(∑ i, (G i).adjoint (y ℓ i)) + yₙ ℓ‖ ≤
        Real.sqrt γ * (c * (Real.sqrt Ω * d₀ / Real.sqrt ((k : ℝ) + 1))) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; refine (Real.sqrt_le_sqrt hdual_comp).trans ?_
      rw [Real.sqrt_mul hγ.out.le, Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left hgrad_le (Real.sqrt_nonneg γ)
    refine hnorm_le.trans_eq ?_; dsimp only [c, d₀, Ω]; rw [psGradConst_def]; ring
  · have hnorm_le : ‖x ℓ i - G i (xₙ ℓ)‖ ≤ c * (Real.sqrt Ω * d₀ / Real.sqrt ((k : ℝ) + 1)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact ((Real.sqrt_le_sqrt (hprim_comp i)).trans_eq (Real.sqrt_sq (norm_nonneg _))).trans
        hgrad_le
    refine hnorm_le.trans_eq ?_; dsimp only [c, d₀, Ω]; rw [psGradConst_def]; ring
  · have hσ_pos : 0 < 1 - σ ^ 2 := by nlinarith
    have hmin_pos := lt_min hlamLow (one_div_pos.mpr (hlamLow.trans_le hlamLH))
    have heps := (inertialPSRun_sum_eps_le hn hsol hlamLow hlamLH hlam hlamₙ hrun ℓ).trans
      (mul_le_mul_of_nonneg_left hu_le (mul_nonneg (div_nonneg (sq_nonneg σ) hσ_pos.le) hc_nn))
    refine heps.trans_eq ?_; dsimp only [c, d₀, Ω]; rw [psGradConst_def]
    field_simp [hσ_pos.ne', hmin_pos.ne', hk_pos.ne']
end ComplexityRun
end IterationComplexity
end Papers.arxiv_2507_05382
