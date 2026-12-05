module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06379.ErrorFlowBridge

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Coupling Operator-Norm Bound, Rate Thresholds, and Clamped Coefficients

Formalizes the repaired Step 4 coupling operator-norm bound, quantitative communication-rate
thresholds, and `[t_init, ∞)` coefficient clamping used in
`thm:practical-exponential-stability-ms` of Weber, Strachan, and Ebenbauer (`arXiv:2511.06379v1`):

## Main declarations

- `Papers.arxiv_2511_06379.norm_M21VarMatrix_le`, `uniformABound`, `uniformABound_def`,
  `uniformABound_nonneg`, `le_uniformABound`, `abs_le_uniformABound`: repaired Euclidean
  operator-norm estimate $\|M_{21,v}(t)\|_2 \le \sqrt{|\iota| - 1}\, a_{\max}$ (Step 4 of
  `thm:pes-ms`) and uniform edge drift bound.
- `Papers.arxiv_2511_06379.minEigenvalue_two_smul`, `uniformRho`, `uniformRho_def`,
  `uniformRho_pos`, `le_gamma_of_uniformRho`, `rateThresholdOfWeights`, `stabilizingRateBound`,
  `desiredRateBound`: uniform Young weight $\rho_0$ and explicit rate thresholds $\lambda_s$ and
  $\lambda_d$.
- `Papers.arxiv_2511_06379.clampCoeffs`, `clampCoeffs_def`, `clampCoeffs_apply`,
  `continuous_clampCoeffs`, `abs_clampCoeffs_le`, `clampCoeffs_eq_of_le`: `[t_init, ∞)` clamped
  channel drift coefficients extending continuous bounded coefficients to $\mathbb{R}$.

## Source correspondence

`thm.pes-ms.tex` and `thm.pes-ms.proof.tex` in `src/`
(`arXiv:2511.06379v1`). All results hold under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); see `Papers/arxiv_2511_06379/README.md`
(`## Formalization Notes`, Note 2) for $\sqrt{|\iota| - 1}$.
-/

public section

noncomputable section

open Filter Finset
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2511_06379

/-! ### Operator-Norm Bound for `M21VarMatrix` -/

section CouplingNormBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_commEdge_fst (f : ι → ℝ) :
    ∑ e : CommEdge ι, f e.1.1 = ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ j : ι, f j := by
  let eSwap : CommEdge ι ≃ (j : ι) × {i : ι // j ≠ i} :=
    { toFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, e.2⟩⟩, invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine (Fintype.sum_equiv eSwap _ (fun p : (j : ι) × {i : ι // j ≠ i} ↦ f p.1)
    fun _ ↦ rfl).trans ?_
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_subtype_compl (fun i ↦ j = i), Fintype.card_subtype_eq']

/-- Euclidean operator-norm bound for $\mat{M}_{21,v}(t)$: when $|a_e(t)| \le a_{\max}$, each
sender $j \in \iota$ has $|\iota| - 1$ outgoing edges, yielding
$\|\mat{M}_{21,v}(t)\|_2 \le \sqrt{|\iota| - 1}\, a_{\max}$ (repaired Step 4 of `thm:pes-ms`). -/
theorem norm_M21VarMatrix_le {d : ι → ℕ} (a : CommEdge ι → ℝ → ℝ) (t : ℝ) {aMax : ℝ}
    (haMax : 0 ≤ aMax) (ha : ∀ e, |a e t| ≤ aMax) :
    ‖M21VarMatrix (d := d) a t‖ ≤ Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) * aMax := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let w : EuclideanSpace ℝ (CopyCoord ι d) :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ).trans LinearMap.toContinuousLinearMap)
      (M21VarMatrix (d := d) a t)) v
  have hw_entry (e : CommEdge ι) (k : Fin (d e.1.1)) :
      w.ofLp ⟨e, k⟩ = a e t * v.ofLp ⟨e.1.1, k⟩ := by
    change (M21VarMatrix (d := d) a t *ᵥ v.ofLp) ⟨e, k⟩ = a e t * v.ofLp ⟨e.1.1, k⟩
    simp only [Matrix.mulVec, dotProduct, M21VarMatrix_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single (⟨e.1.1, k⟩ : AgentCoord ι d)]
    · simp
    · exact fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    · exact fun hp ↦ absurd (Finset.mem_univ _) hp
  have hnorm_w : ‖w‖ ^ 2 =
      ∑ e : CommEdge ι, (a e t) ^ 2 * ∑ k : Fin (d e.1.1), (v.ofLp ⟨e.1.1, k⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, hw_entry e k, mul_pow]
  have hle_sum : ‖w‖ ^ 2 ≤
      aMax ^ 2 * ∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (v.ofLp ⟨e.1.1, k⟩) ^ 2 := by
    rw [hnorm_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [← sq_abs (a e t)]
    exact (sq_le_sq₀ (abs_nonneg _) haMax).mpr (ha e)
  have hsum_v : (∑ e : CommEdge ι, ∑ k : Fin (d e.1.1), (v.ofLp ⟨e.1.1, k⟩) ^ 2) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * ‖v‖ ^ 2 := by
    rw [sum_commEdge_fst (fun j ↦ ∑ k : Fin (d j), (v.ofLp ⟨j, k⟩) ^ 2),
      EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    simp [Real.norm_eq_abs, sq_abs]
  refine (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp ?_
  rw [hsum_v] at hle_sum
  refine hle_sum.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Uniform channel drift bound $a_{\max} := \max_{e \in \mathcal{E}} a_e^+$ across edges. -/
def uniformABound (aBound : CommEdge ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun e : CommEdge ι ↦ Real.toNNReal (aBound e) : ℝ≥0) : ℝ)

theorem uniformABound_def (aBound : CommEdge ι → ℝ) : uniformABound aBound =
    ((Finset.univ.sup fun e : CommEdge ι ↦ Real.toNNReal (aBound e) : ℝ≥0) : ℝ) := by
  unfold uniformABound; rfl

theorem uniformABound_nonneg (aBound : CommEdge ι → ℝ) : 0 ≤ uniformABound aBound := by
  rw [uniformABound_def]; exact NNReal.coe_nonneg _

theorem le_uniformABound (aBound : CommEdge ι → ℝ) (e : CommEdge ι) :
    aBound e ≤ uniformABound aBound := by
  rw [uniformABound_def]
  exact (Real.le_coe_toNNReal (aBound e)).trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun e' : CommEdge ι ↦ Real.toNNReal (aBound e')) (Finset.mem_univ e)))

theorem abs_le_uniformABound {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ} {e : CommEdge ι}
    {t : ℝ} (ha : |a e t| ≤ aBound e) : |a e t| ≤ uniformABound aBound :=
  ha.trans (le_uniformABound aBound e)

end CouplingNormBound

/-! ### Quantitative Weight Selection and Rate Thresholds -/

section RateThresholds

private lemma exists_unit_minEigenvector {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    ∃ v : m → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = hA.minEigenvalue • v := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, by simpa [hi] using hA.mulVec_eigenvectorBasis i⟩
  have h1 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.norm_eq_one i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [dotProduct, Real.norm_eq_abs, sq] using h1

/-- Minimum eigenvalue identity $\lambda_{\min}(2Q) = 2 \lambda_{\min}(Q)$ for symmetric $Q$. -/
theorem minEigenvalue_two_smul {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Q : Matrix m m ℝ} (hQ : Q.IsHermitian) (h2Q : ((2 : ℝ) • Q).IsHermitian) :
    h2Q.minEigenvalue = 2 * hQ.minEigenvalue := by
  apply le_antisymm
  · obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_minEigenvector hQ
    have hlow := h2Q.minEigenvalue_mul_dotProduct_le v
    rwa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hv_eig, dotProduct_smul,
      smul_eq_mul, hv_norm, mul_one, mul_one] at hlow
  · obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_minEigenvector h2Q
    have hquad : 2 * (v ⬝ᵥ Q *ᵥ v) = h2Q.minEigenvalue := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hv_eig, dotProduct_smul,
        smul_eq_mul, hv_norm, mul_one]
    have hlow := hQ.minEigenvalue_mul_dotProduct_le v
    rw [hv_norm, mul_one] at hlow; linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- Uniform Young weight $\rho_0 := \frac{(2|\iota| + 2)(|\iota| - 1)\|y^*\|^2}{\beta \gamma} + 1$
ensuring $(2|\iota| + 2) (\gamma' / \beta) \le \gamma$ even when $y^* = 0$ or $|\iota| \le 1$. -/
def uniformRho (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (β γ : ℝ) : ℝ :=
  ((2 * (Fintype.card ι : ℝ) + 2) * ((Fintype.card ι - 1 : ℕ) : ℝ) *
    (quadraticMinimizer Q q ⬝ᵥ quadraticMinimizer Q q)) / (β * γ) + 1

theorem uniformRho_def (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (β γ : ℝ) : uniformRho Q q β γ =
    ((2 * (Fintype.card ι : ℝ) + 2) * ((Fintype.card ι - 1 : ℕ) : ℝ) *
      (quadraticMinimizer Q q ⬝ᵥ quadraticMinimizer Q q)) / (β * γ) + 1 := by
  unfold uniformRho; rfl

theorem uniformRho_pos (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) : 0 < uniformRho Q q β γ := by
  rw [uniformRho_def]
  have : 0 ≤ quadraticMinimizer Q q ⬝ᵥ quadraticMinimizer Q q :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  positivity

/-- Verification that `uniformRho Q q β γ` satisfies
$(2|\iota| + 2) (\gamma' / \beta) \le \gamma$. -/
theorem le_gamma_of_uniformRho (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (q : AgentCoord ι d → ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (2 * (Fintype.card ι : ℝ) + 2) * (gammaPrime Q q (fun _ ↦ uniformRho Q q β γ) / β) ≤ γ := by
  rw [gammaPrime_const_eq]
  set ρ₀ := uniformRho Q q β γ
  have hρ₀ : 0 < ρ₀ := uniformRho_pos Q q hβ hγ
  set num := (2 * (Fintype.card ι : ℝ) + 2) * ((Fintype.card ι - 1 : ℕ) : ℝ) *
    (quadraticMinimizer Q q ⬝ᵥ quadraticMinimizer Q q)
  have hbg : 0 < β * γ := mul_pos hβ hγ
  have hnum_le : num ≤ (β * γ) * ρ₀ := by
    rw [show ρ₀ = num / (β * γ) + 1 from uniformRho_def Q q β γ]
    nlinarith [show (β * γ) * (num / (β * γ)) = num by field_simp [hbg.ne']]
  have hdiv : num * ρ₀⁻¹ / β ≤ γ := calc
    num * ρ₀⁻¹ / β ≤ ((β * γ) * ρ₀) * ρ₀⁻¹ / β := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr hρ₀.le)) hβ.le
    _ = γ := by field_simp [hρ₀.ne', hβ.ne']
  exact (le_of_eq (by dsimp [num]; ring)).trans hdiv

/-- Quantitative uniform communication-rate threshold ensuring $\mat{M}(t) \succeq \mu \mat{I}$
uniformly in $t$ for uniform Young weight $\rho$ and edgewise bounds `aBound`. -/
def rateThresholdOfWeights (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (hQ : Q.PosDef)
    [Nonempty (AgentCoord ι d)] (aBound : CommEdge ι → ℝ) (ρ μ : ℝ) : ℝ := by
  classical
  exact if hp : Nonempty (CopyCoord ι d) then
    let _ : Nonempty (CopyCoord ι d) := hp
    μ - (isHermitian_RBoundMatrix (fun _ ↦ ρ) aBound hQ.isHermitian).minEigenvalue +
      (‖M21ConstMatrix Q‖ + Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) *
        uniformABound aBound) ^ 2 * (2 * hQ.isHermitian.minEigenvalue - μ)⁻¹
  else 0

theorem rateThresholdOfWeights_def (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (hQ : Q.PosDef) [Nonempty (AgentCoord ι d)] (aBound : CommEdge ι → ℝ) (ρ μ : ℝ) :
    rateThresholdOfWeights Q hQ aBound ρ μ =
      @dite ℝ (Nonempty (CopyCoord ι d)) (Classical.propDecidable _)
        (fun hp ↦ let _ : Nonempty (CopyCoord ι d) := hp
          μ - (isHermitian_RBoundMatrix (fun _ ↦ ρ) aBound hQ.isHermitian).minEigenvalue +
            (‖M21ConstMatrix Q‖ + Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) *
              uniformABound aBound) ^ 2 * (2 * hQ.isHermitian.minEigenvalue - μ)⁻¹)
        (fun _ ↦ 0) := by
  classical
  unfold rateThresholdOfWeights; rfl

theorem rateThresholdOfWeights_of_nonempty (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (hQ : Q.PosDef) [Nonempty (AgentCoord ι d)] (aBound : CommEdge ι → ℝ) (ρ μ : ℝ)
    (hp : Nonempty (CopyCoord ι d)) : rateThresholdOfWeights Q hQ aBound ρ μ =
    μ - (isHermitian_RBoundMatrix (fun _ ↦ ρ) aBound hQ.isHermitian).minEigenvalue +
      (‖M21ConstMatrix Q‖ + Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) *
        uniformABound aBound) ^ 2 * (2 * hQ.isHermitian.minEigenvalue - μ)⁻¹ := by
  rw [rateThresholdOfWeights_def, dite_eq_left hp]

theorem rateThresholdOfWeights_of_isEmpty (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (hQ : Q.PosDef) [Nonempty (AgentCoord ι d)] (aBound : CommEdge ι → ℝ) (ρ μ : ℝ)
    (hp : ¬ Nonempty (CopyCoord ι d)) : rateThresholdOfWeights Q hQ aBound ρ μ = 0 := by
  rw [rateThresholdOfWeights_def, dite_eq_right hp]

/-- Nonnegative stabilizing rate threshold $\lambda_{\mathrm{s}}$ for part `(a)` of
`thm:practical-exponential-stability-ms` at $\mu = \lambda_{\min}(Q)$. -/
def stabilizingRateBound (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (q : AgentCoord ι d → ℝ) (hQ : Q.PosDef) [Nonempty (AgentCoord ι d)]
    (aBound : CommEdge ι → ℝ) (γ : ℝ) : ℝ :=
  max 0 (rateThresholdOfWeights Q hQ aBound
    (uniformRho Q q hQ.isHermitian.minEigenvalue γ) hQ.isHermitian.minEigenvalue)

theorem stabilizingRateBound_def (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (q : AgentCoord ι d → ℝ) (hQ : Q.PosDef) [Nonempty (AgentCoord ι d)]
    (aBound : CommEdge ι → ℝ) (γ : ℝ) : stabilizingRateBound Q q hQ aBound γ =
    max 0 (rateThresholdOfWeights Q hQ aBound
      (uniformRho Q q hQ.isHermitian.minEigenvalue γ) hQ.isHermitian.minEigenvalue) := by
  unfold stabilizingRateBound; rfl

theorem stabilizingRateBound_nonneg (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (q : AgentCoord ι d → ℝ) (hQ : Q.PosDef) [Nonempty (AgentCoord ι d)]
    (aBound : CommEdge ι → ℝ) (γ : ℝ) : 0 ≤ stabilizingRateBound Q q hQ aBound γ := by
  rw [stabilizingRateBound_def]; exact le_max_left _ _

/-- Desired decay-rate threshold $\lambda_{\mathrm{d}} \ge \lambda_{\mathrm{s}}$ for part
`(b)` of `thm:practical-exponential-stability-ms`. -/
def desiredRateBound (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (hQ : Q.PosDef) [Nonempty (AgentCoord ι d)] (aBound : CommEdge ι → ℝ) (β γ : ℝ) : ℝ :=
  max (stabilizingRateBound Q q hQ aBound γ)
    (rateThresholdOfWeights Q hQ aBound (uniformRho Q q β γ) β)

theorem desiredRateBound_def (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (q : AgentCoord ι d → ℝ) (hQ : Q.PosDef) [Nonempty (AgentCoord ι d)]
    (aBound : CommEdge ι → ℝ) (β γ : ℝ) : desiredRateBound Q q hQ aBound β γ =
    max (stabilizingRateBound Q q hQ aBound γ)
      (rateThresholdOfWeights Q hQ aBound (uniformRho Q q β γ) β) := by
  unfold desiredRateBound; rfl

theorem stabilizingRateBound_le_desiredRateBound
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ) (hQ : Q.PosDef)
    [Nonempty (AgentCoord ι d)] (aBound : CommEdge ι → ℝ) (β γ : ℝ) :
    stabilizingRateBound Q q hQ aBound γ ≤ desiredRateBound Q q hQ aBound β γ := by
  rw [desiredRateBound_def]; exact le_max_left _ _

theorem rateThresholdOfWeights_le_desiredRateBound
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ) (hQ : Q.PosDef)
    [Nonempty (AgentCoord ι d)] (aBound : CommEdge ι → ℝ) (β γ : ℝ) :
    rateThresholdOfWeights Q hQ aBound (uniformRho Q q β γ) β ≤
      desiredRateBound Q q hQ aBound β γ := by
  rw [desiredRateBound_def]; exact le_max_right _ _

end RateThresholds

/-! ### Clamped Coefficients on `[t_init, ∞)` -/

section ClampCoeffs

/-- Clamped channel drift coefficients $a^{\ge t_{\mathrm{init}}}_e(t) := a_e(\max(t,
t_{\mathrm{init}}))$ extending continuous, bounded coefficients on $[t_{\mathrm{init}}, \infty)$
globally to $\mathbb{R}$. -/
def clampCoeffs {ι : Type*} (t_init : ℝ≥0) (a : CommEdge ι → ℝ → ℝ) : CommEdge ι → ℝ → ℝ :=
  fun e t ↦ a e (max t (t_init : ℝ))

theorem clampCoeffs_def {ι : Type*} (t_init : ℝ≥0) (a : CommEdge ι → ℝ → ℝ) :
    clampCoeffs t_init a = fun e t ↦ a e (max t (t_init : ℝ)) := by unfold clampCoeffs; rfl

@[simp] theorem clampCoeffs_apply {ι : Type*} (t_init : ℝ≥0) (a : CommEdge ι → ℝ → ℝ)
    (e : CommEdge ι) (t : ℝ) : clampCoeffs t_init a e t = a e (max t (t_init : ℝ)) := by
  unfold clampCoeffs; rfl

theorem continuous_clampCoeffs {ι : Type*} {t_init : ℝ≥0} {a : CommEdge ι → ℝ → ℝ}
    (ha_cont : ∀ e, ContinuousOn (a e) (Set.Ici (t_init : ℝ))) (e : CommEdge ι) :
    Continuous (clampCoeffs t_init a e) :=
  (ha_cont e).comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t _

theorem abs_clampCoeffs_le {ι : Type*} {t_init : ℝ≥0} {a : CommEdge ι → ℝ → ℝ}
    {aBound : CommEdge ι → ℝ} (ha_bound : ∀ e t, (t_init : ℝ) ≤ t → |a e t| ≤ aBound e)
    (e : CommEdge ι) (t : ℝ) : |clampCoeffs t_init a e t| ≤ aBound e :=
  ha_bound e (max t (t_init : ℝ)) (le_max_right _ _)

theorem clampCoeffs_eq_of_le {ι : Type*} {t_init : ℝ≥0} (a : CommEdge ι → ℝ → ℝ)
    (e : CommEdge ι) {t : ℝ} (ht : (t_init : ℝ) ≤ t) : clampCoeffs t_init a e t = a e t := by
  rw [clampCoeffs_apply, max_eq_left ht]

end ClampCoeffs

end Papers.arxiv_2511_06379
