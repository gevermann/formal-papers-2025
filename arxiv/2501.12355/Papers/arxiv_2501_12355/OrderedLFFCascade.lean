
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacheng Shi, Daniel Zelazo, "Extending the
   Leader-First Follower Structure for Bearing-only Formation Control on Directed Graphs",
   arXiv:2501.12355, https://arxiv.org/abs/2501.12355, DOI:
   https://doi.org/10.1109/TCNS.2025.3626655. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12355.OneToManyStability
public import Papers.arxiv_2501_12355.OrderedLFF

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Cascade Exponential Stability for Ordered Leader-First Follower Formations

This module completes the proof of Theorem 2 (`tex/extended-LFF.tex:86-89`) of Shi and Zelazo
(`arXiv:2501.12355v3`, Section 3.2) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), proving global asymptotic and exponential convergence of the full `n`-agent
cascade system without assuming convergence a priori:

1. **Input-to-state cascade exponential decay**:
   `exists_norm_le_mul_exp_of_hasDerivAt_quad_bound` and
   `exists_norm_le_mul_exp_of_hasDerivAt_quad_add_inner` establish exponential decay of
   `(1 / 2) * ‖e t‖ ^ 2` when the quadratic dissipation term dominates `lam * ‖e t‖ ^ 2` and the
   interconnection perturbation `f t` decays exponentially.
2. **A priori trajectory boundedness and uniform quadratic coercivity**:
   for each follower `i ≥ 2` in an ordered LFF graph, once out-neighbors `j ∈ \mathcal N_i`
   converge exponentially to `p_a j`, the Lyapunov energy `(1 / 2) * (‖p t i - p_a i‖ ^ 2 + 1)`
   is bounded by an integrating-factor Gronwall argument (`follower_trajectory_bounded`), and the
   time-varying state matrix satisfies a uniform quadratic lower bound on
   `Metric.closedBall (p_a i) R` for all sufficiently large times
   (`exists_uniform_quad_coercive_follower`).
3. **Theorem 2 (`orderedLFF_cascade_exp_convergence`)**:
   by strong induction along the topological order `i = 0, 1, 2, …, n - 1`, every collision-free
   solution of `directedBofcField G gDes` whose first follower avoids the measure-zero unstable ray
   converges exponentially to `orderedLFFTargetConfig`.

## Main declarations

- `Papers.arxiv_2501_12355.exists_norm_le_mul_exp_of_hasDerivAt_quad_bound`
- `Papers.arxiv_2501_12355.exists_norm_le_mul_exp_of_hasDerivAt_quad_add_inner`
- `Papers.arxiv_2501_12355.orderedLFF_cascade_exp_convergence`

## Source correspondence

- `tex/extended-LFF.tex` (`arXiv:2501.12355v3`, Section 3.2):
  - Theorem 2 (`tex/extended-LFF.tex:86-89`): `exists_norm_le_mul_exp_of_hasDerivAt_quad_bound`,
    `exists_norm_le_mul_exp_of_hasDerivAt_quad_add_inner`,
    `orderedLFF_cascade_exp_convergence`.
-/

public section

namespace Papers.arxiv_2501_12355

open scoped InnerProductSpace RealInnerProductSpace Matrix

section CascadeExponentialConvergence

/-- Input-to-state / cascade exponential decay lemma under a direct quadratic lower bound: if
`(1 / 2) * ‖e t‖ ^ 2` has derivative `-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ` for
`t ≥ 0` where `(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) ≥ lam * ‖e t‖ ^ 2` with `lam > 0` and
`‖f t‖ ≤ K * Real.exp (-μ * t)` with `μ > 0`, then `‖e t‖` decays exponentially. -/
theorem exists_norm_le_mul_exp_of_hasDerivAt_quad_bound {d : ℕ}
    {e f : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {lam K μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hquad_bound : ∀ t ≥ 0, lam * ‖e t‖ ^ 2 ≤ (e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp))
    (hf : ∀ t ≥ 0, ‖f t‖ ≤ K * Real.exp (-μ * t))
    (hderiv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖e s‖ ^ 2)
      (-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ) t) :
    ∃ C' > 0, ∃ α > 0, ∀ t ≥ 0, ‖e t‖ ≤ C' * Real.exp (-α * t) := by
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hf' : ∀ t ≥ 0, ‖f t‖ ≤ K' * Real.exp (-μ * t) := fun t ht ↦
    (hf t ht).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_nonneg _))
  let A : ℝ := (1 / (2 * lam)) * K' ^ 2
  have hA : 0 ≤ A := by positivity
  let ν : ℝ := 2 * μ
  have hν : 0 < ν := by positivity
  let γ : ℝ := min (lam / 2) (ν / 2)
  have hγ : 0 < γ := lt_min (half_pos hlam) (half_pos hν)
  have hγ_lt_lam : γ < lam := (min_le_left _ _).trans_lt (half_lt_self hlam)
  have hγ_le_ν : γ ≤ ν := (min_le_right _ _).trans (half_le_self hν.le)
  have hlam_sub_γ : 0 < lam - γ := sub_pos.mpr hγ_lt_lam
  let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖e t‖ ^ 2
  let c₀ : ℝ := A / (lam - γ)
  let g : ℝ → ℝ := fun t ↦ V t - c₀ * Real.exp (-γ * t)
  have hg_deriv : ∀ t ≥ 0, HasDerivAt g
      (-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ - c₀ * (-γ * Real.exp (-γ * t))) t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ c₀ * Real.exp (-γ * s)) (c₀ * (-γ * Real.exp (-γ * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -γ * s) (-γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-γ)
      have h2 := h1.exp.const_mul c₀
      convert h2 using 2
      ring
    exact (hderiv t ht).sub hexp
  have hg_ineq : ∀ t ≥ 0,
      -(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ - c₀ * (-γ * Real.exp (-γ * t)) ≤
        -lam * g t := by
    intro t ht
    have hquad := hquad_bound t ht
    have hquad2 : (lam / 2 * ‖e t‖ ^ 2) + (lam / 2 * ‖e t‖ ^ 2) ≤
        (e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) := by
      linarith
    have hinner : ⟪e t, f t⟫_ℝ ≤ (lam / 2) * ‖e t‖ ^ 2 + (1 / (2 * lam)) * ‖f t‖ ^ 2 := by
      have hcs : ⟪e t, f t⟫_ℝ ≤ ‖e t‖ * ‖f t‖ := real_inner_le_norm _ _
      have hsq : 0 ≤ (1 / (2 * lam)) * (lam * ‖e t‖ - ‖f t‖) ^ 2 := by positivity
      have hid : (lam / 2) * ‖e t‖ ^ 2 + (1 / (2 * lam)) * ‖f t‖ ^ 2 - ‖e t‖ * ‖f t‖ =
          (1 / (2 * lam)) * (lam * ‖e t‖ - ‖f t‖) ^ 2 := by
        field_simp [hlam.ne']
        ring
      linarith
    have hfsq : ‖f t‖ ^ 2 ≤ K' ^ 2 * Real.exp (-ν * t) := by
      have h1 : ‖f t‖ ^ 2 ≤ (K' * Real.exp (-μ * t)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hf' t ht) 2
      have hexp : Real.exp (-μ * t) ^ 2 = Real.exp (-ν * t) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [ν]
        ring
      rwa [mul_pow, hexp] at h1
    have hexp_mono : Real.exp (-ν * t) ≤ Real.exp (-γ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hA_term : (1 / (2 * lam)) * ‖f t‖ ^ 2 ≤ A * Real.exp (-γ * t) := by
      calc (1 / (2 * lam)) * ‖f t‖ ^ 2
          ≤ (1 / (2 * lam)) * (K' ^ 2 * Real.exp (-ν * t)) :=
            mul_le_mul_of_nonneg_left hfsq (by positivity)
        _ = A * Real.exp (-ν * t) := by dsimp only [A]; ring
        _ ≤ A * Real.exp (-γ * t) := mul_le_mul_of_nonneg_left hexp_mono hA
    have hc₀_id : A + c₀ * γ = lam * c₀ := by
      dsimp only [c₀]
      field_simp [hlam_sub_γ.ne']
      ring
    have hV_id : -lam * V t = -(lam / 2 * ‖e t‖ ^ 2) := by
      dsimp only [V]
      ring
    have hg_id : -lam * g t = -lam * V t + (lam * c₀) * Real.exp (-γ * t) := by
      dsimp only [g]
      ring
    have hexp_id : (A + c₀ * γ) * Real.exp (-γ * t) =
        A * Real.exp (-γ * t) - c₀ * (-γ * Real.exp (-γ * t)) := by
      ring
    rw [hg_id, hV_id, ← hc₀_id, hexp_id]
    calc -(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ - c₀ * (-γ * Real.exp (-γ * t))
        ≤ -(lam / 2 * ‖e t‖ ^ 2 + lam / 2 * ‖e t‖ ^ 2) +
            ((lam / 2) * ‖e t‖ ^ 2 + (1 / (2 * lam)) * ‖f t‖ ^ 2) -
            c₀ * (-γ * Real.exp (-γ * t)) := by
          rw [neg_dotProduct]
          linarith [hquad2, hinner]
      _ ≤ -(lam / 2 * ‖e t‖ ^ 2) + (A * Real.exp (-γ * t) - c₀ * (-γ * Real.exp (-γ * t))) := by
          linarith
  have hg_decay : ∀ t ≥ 0, g t ≤ g 0 * Real.exp (-lam * t) := by
    intro t ht
    have h := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (fun τ hτ ↦ hg_deriv τ hτ) (fun τ hτ ↦ hg_ineq τ hτ) ht
    simpa using h
  let B : ℝ := |g 0| + c₀
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (div_nonneg hA hlam_sub_γ.le)
  refine ⟨Real.sqrt (2 * B) + 1, by positivity, γ / 2, half_pos hγ, fun t ht ↦ ?_⟩
  have hV_le : V t ≤ B * Real.exp (-γ * t) := by
    have hexp_le : Real.exp (-lam * t) ≤ Real.exp (-γ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : g t ≤ |g 0| * Real.exp (-γ * t) :=
      (hg_decay t ht).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)))
    dsimp only [g, B] at h1 ⊢
    linarith
  have hsq_le : ‖e t‖ ^ 2 ≤ ((Real.sqrt (2 * B) + 1) * Real.exp (-(γ / 2) * t)) ^ 2 := by
    have h1 : ‖e t‖ ^ 2 ≤ (2 * B) * Real.exp (-γ * t) := by
      dsimp only [V] at hV_le
      linarith
    have hsqrt_sq : Real.sqrt (2 * B) ^ 2 = 2 * B := Real.sq_sqrt (by positivity)
    have hexp_sq : Real.exp (-(γ / 2) * t) ^ 2 = Real.exp (-γ * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [mul_pow, hexp_sq]
    have hsq1 : 2 * B ≤ (Real.sqrt (2 * B) + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * B), hsqrt_sq]
    exact h1.trans (mul_le_mul_of_nonneg_right hsq1 (Real.exp_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- Input-to-state / cascade exponential decay lemma via minimum eigenvalue: if
`minEigenvalue (M t) ≥ lam > 0` and `‖f t‖ ≤ K * Real.exp (-μ * t)` with `μ > 0`, then `‖e t‖`
decays exponentially. -/
theorem exists_norm_le_mul_exp_of_hasDerivAt_quad_add_inner {d : ℕ} [NeZero d]
    {e f : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {lam K μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hM_herm : ∀ t ≥ 0, (M t).IsHermitian)
    (hM_eig : ∀ t (ht : 0 ≤ t), lam ≤ minEigenvalue (hM_herm t ht))
    (hf : ∀ t ≥ 0, ‖f t‖ ≤ K * Real.exp (-μ * t))
    (hderiv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖e s‖ ^ 2)
      (-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ) t) :
    ∃ C' > 0, ∃ α > 0, ∀ t ≥ 0, ‖e t‖ ≤ C' * Real.exp (-α * t) :=
  exists_norm_le_mul_exp_of_hasDerivAt_quad_bound hlam hμ
    (fun t ht ↦
      (mul_le_mul_of_nonneg_right (hM_eig t ht) (sq_nonneg _)).trans
        (minEigenvalue_mul_norm_sq_le (hM_herm t ht) (e t)))
    hf hderiv

private lemma follower_quad_hasDerivAt {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} {p_a : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp_a_wd : IsWellDefinedConfig G p_a) (hp_a_bf : bearingFunction G p_a = gDes)
    {p : ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hp_ode : ∀ t ≥ 0, HasDerivAt p (directedBofcField G gDes (p t)) t)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    let e : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ p s i - p_a i
    let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦
      ∑ j ∈ (outNeighborsFinset G i).attach,
        (dist (p_a i) (p_a j.1))⁻¹ • projMatrix (p s j.1 - p s i)
    let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
      ∑ j ∈ (outNeighborsFinset G i).attach,
        (dist (p_a i) (p_a j.1))⁻¹ • projOp (p s j.1 - p s i) (p s j.1 - p_a j.1)
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖e s‖ ^ 2)
      (-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ) t := by
  intro e M f
  have hpi : HasDerivAt (fun s ↦ p s i) (bofcAgentVel G gDes (p t) i) t :=
    (hasDerivAt_pi.mp (hp_ode t ht)) i
  have hei : HasDerivAt e (bofcAgentVel G gDes (p t) i) t := hpi.sub_const (p_a i)
  have hvel_eq : bofcAgentVel G gDes (p t) i = -WithLp.toLp 2 (M t *ᵥ (e t).ofLp) + f t := by
    rw [bofcAgentVel_eq_neg_sum_outNeighborsFinset]
    have hterm : ∀ j ∈ (outNeighborsFinset G i).attach,
        projOp (p t j.1 - p t i) (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) =
          (dist (p_a i) (p_a j.1))⁻¹ • projOp (p t j.1 - p t i) (e t) -
          (dist (p_a i) (p_a j.1))⁻¹ • projOp (p t j.1 - p t i) (p t j.1 - p_a j.1) := by
      intro j _
      have hij : G.Adj i j.1 := mem_outNeighborsFinset.mp j.2
      have hd_ne : dist (p_a i) (p_a j.1) ≠ 0 := dist_ne_zero.mpr (hp_a_wd hij)
      have hgf : gDes ⟨(i, j.1), hij⟩ = bearingVec (p_a i) (p_a j.1) := by
        rw [← hp_a_bf]
        rfl
      have hbearing : p_a j.1 - p_a i = dist (p_a i) (p_a j.1) • gDes ⟨(i, j.1), hij⟩ := by
        rw [hgf]
        exact sub_eq_dist_smul_bearingVec (p_a i) (p_a j.1)
      have hg_eq : gDes ⟨(i, j.1), hij⟩ = (dist (p_a i) (p_a j.1))⁻¹ • (p_a j.1 - p_a i) := by
        rw [hbearing, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
      have hsplit : p_a j.1 - p_a i = (p t j.1 - p t i) + e t - (p t j.1 - p_a j.1) := by
        dsimp only [e]
        abel
      rw [hg_eq, map_smul, hsplit, map_sub, map_add, projOp_self, zero_add, smul_sub]
    have hM_vec : WithLp.toLp 2 (M t *ᵥ (e t).ofLp) =
        ∑ j ∈ (outNeighborsFinset G i).attach,
          (dist (p_a i) (p_a j.1))⁻¹ • projOp (p t j.1 - p t i) (e t) := by
      apply WithLp.ofLp_injective 2
      dsimp only [M]
      rw [Matrix.sum_mulVec, WithLp.ofLp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mulVec, WithLp.ofLp_smul, projOp_def, Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← hM_vec]
    dsimp only [f]
    abel
  rw [hvel_eq] at hei
  have hinner := (hei.inner ℝ hei).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) *
      (⟪e t, -WithLp.toLp 2 (M t *ᵥ (e t).ofLp) + f t⟫_ℝ +
        ⟪-WithLp.toLp 2 (M t *ᵥ (e t).ofLp) + f t, e t⟫_ℝ) =
      -(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ := by
    rw [real_inner_comm (e t) (-WithLp.toLp 2 (M t *ᵥ (e t).ofLp) + f t), inner_add_right,
      inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp, dotProduct_comm, ← neg_dotProduct]
    linarith
  rw [hval] at hinner
  simpa only [real_inner_self_eq_norm_sq] using hinner

/-- Integrating-factor Gronwall boundedness: if `(1/2) * ‖e t‖^2` has derivative
`-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ` with `M t` positive semidefinite and
`‖f t‖ ≤ K * Real.exp (-μ * t)` (`K ≥ 0`, `μ > 0`), then `‖e t‖` is uniformly bounded for all
`t ≥ 0`. -/
private lemma follower_trajectory_bounded {d : ℕ}
    {e f : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {K μ : ℝ} (hK : 0 ≤ K) (hμ : 0 < μ)
    (hM_psd : ∀ t ≥ 0, (M t).PosSemidef)
    (hf : ∀ t ≥ 0, ‖f t‖ ≤ K * Real.exp (-μ * t))
    (hderiv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖e s‖ ^ 2)
      (-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ) t) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ≥ 0, ‖e t‖ ≤ R := by
  let W : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (‖e t‖ ^ 2 + 1)
  have hW_pos : ∀ t, 0 < W t := fun t ↦ by dsimp only [W]; positivity
  have hnorm_le_W : ∀ t, ‖e t‖ ≤ W t := fun t ↦ by
    dsimp only [W]
    nlinarith [sq_nonneg (‖e t‖ - 1)]
  have hW_deriv : ∀ t ≥ 0, HasDerivAt W
      (-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ) t := by
    intro t ht
    have h1 : W = fun s ↦ (1 / 2 : ℝ) * ‖e s‖ ^ 2 + 1 / 2 := by
      ext s
      dsimp only [W]
      ring
    rw [h1]
    exact (hderiv t ht).add_const (1 / 2 : ℝ)
  let Z : ℝ → ℝ := fun t ↦ W t * Real.exp ((K / μ) * Real.exp (-μ * t))
  have hZ_deriv : ∀ t ≥ 0, HasDerivAt Z
      ((-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ -
        K * Real.exp (-μ * t) * W t) * Real.exp ((K / μ) * Real.exp (-μ * t))) t := by
    intro t ht
    have hinner_exp : HasDerivAt (fun s ↦ (K / μ) * Real.exp (-μ * s))
        (-K * Real.exp (-μ * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -μ * s) (-μ) t := by
        simpa using (hasDerivAt_id t).const_mul (-μ)
      have h2 := h1.exp.const_mul (K / μ)
      convert h2 using 1
      field_simp [hμ.ne']
    have hprod := (hW_deriv t ht).mul hinner_exp.exp
    convert hprod using 1
    ring
  have hZ_nonpos : ∀ t ≥ 0,
      (-(e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) + ⟪e t, f t⟫_ℝ -
        K * Real.exp (-μ * t) * W t) * Real.exp ((K / μ) * Real.exp (-μ * t)) ≤ 0 := by
    intro t ht
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_nonneg _)
    have hquad_nonneg : 0 ≤ (e t).ofLp ⬝ᵥ (M t *ᵥ (e t).ofLp) := by
      simpa only [star_trivial] using (hM_psd t ht).dotProduct_mulVec_nonneg (e t).ofLp
    have hinner_le : ⟪e t, f t⟫_ℝ ≤ K * Real.exp (-μ * t) * W t :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)).trans
          (by
            rw [mul_comm ‖e t‖]
            exact mul_le_mul_of_nonneg_left (hnorm_le_W t) (by positivity)))
    rw [neg_dotProduct]
    linarith
  have hZ_le : ∀ t ≥ 0, Z t ≤ Z 0 := by
    intro t ht
    have h := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (lam := 0) (fun τ hτ ↦ hZ_deriv τ hτ)
      (fun τ hτ ↦ by simpa using hZ_nonpos τ hτ) ht
    simpa using h
  refine ⟨Real.sqrt (2 * Z 0) + 1, by positivity, fun t ht ↦ ?_⟩
  have hexp_ge_one : 1 ≤ Real.exp ((K / μ) * Real.exp (-μ * t)) :=
    Real.one_le_exp (mul_nonneg (div_nonneg hK hμ.le) (Real.exp_nonneg _))
  have hW_le : W t ≤ Z 0 :=
    (le_mul_of_one_le_right (hW_pos t).le hexp_ge_one).trans (hZ_le t ht)
  have hsq : ‖e t‖ ^ 2 ≤ (Real.sqrt (2 * Z 0) + 1) ^ 2 := by
    have h1 : ‖e t‖ ^ 2 ≤ 2 * Z 0 := by
      dsimp only [W] at hW_le
      linarith
    have hsqrt_sq : Real.sqrt (2 * Z 0) ^ 2 = 2 * Z 0 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 * Z 0), hsqrt_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma continuousAt_projOp_fun {α : Type*} [TopologicalSpace α] {d : ℕ}
    {w x v : α → EuclideanSpace ℝ (Fin d)} {z₀ : α}
    (hw : ContinuousAt w z₀) (hx : ContinuousAt x z₀) (hv : ContinuousAt v z₀)
    (hwx : w z₀ - x z₀ ≠ 0) :
    ContinuousAt (fun z ↦ projOp (w z - x z) (v z)) z₀ := by
  have hsub : ContinuousAt (fun z ↦ w z - x z) z₀ := hw.sub hx
  have hu : ContinuousAt (fun z ↦ unitVec (w z - x z)) z₀ := by
    have hnorm_ne : ‖w z₀ - x z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hwx
    exact ((continuous_norm.continuousAt.comp hsub).inv₀ hnorm_ne).smul hsub
  refine (hv.sub ((hu.inner (𝕜 := ℝ) hv).smul hu)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  exact (projOp_apply (w z - x z) (v z)).symm

private lemma continuousOn_finset_sum_set {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (S : Set α) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma nonCollinear_realizing_follower {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (hasp : IsOrderedLFFAssumption G gDes)
    {p_a : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp_a_wd : IsWellDefinedConfig G p_a) (hp_a_bf : bearingFunction G p_a = gDes)
    {i j k : Fin n} (hi : 2 ≤ i.val) (hij : G.Adj i j) (hik : G.Adj i k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({p_a i, p_a j, p_a k} : Set (EuclideanSpace ℝ (Fin d))) := by
  have hnp_g := hasp.areNonParallel_bearing hi hij hik hjk
  have hd_ij : 0 < dist (p_a i) (p_a j) := dist_pos.mpr (hp_a_wd hij)
  have hd_ik : 0 < dist (p_a i) (p_a k) := dist_pos.mpr (hp_a_wd hik)
  have hgj : p_a j - p_a i = dist (p_a i) (p_a j) • gDes ⟨(i, j), hij⟩ := by
    have hgf : gDes ⟨(i, j), hij⟩ = bearingVec (p_a i) (p_a j) := by rw [← hp_a_bf]; rfl
    rw [hgf]
    exact sub_eq_dist_smul_bearingVec (p_a i) (p_a j)
  have hgk : p_a k - p_a i = dist (p_a i) (p_a k) • gDes ⟨(i, k), hik⟩ := by
    have hgf : gDes ⟨(i, k), hik⟩ = bearingVec (p_a i) (p_a k) := by rw [← hp_a_bf]; rfl
    rw [hgf]
    exact sub_eq_dist_smul_bearingVec (p_a i) (p_a k)
  refine areNonParallel_sub_iff_not_collinear.mp
    ⟨sub_ne_zero.mpr (hp_a_wd hij).symm, sub_ne_zero.mpr (hp_a_wd hik).symm, fun c hc ↦ ?_⟩
  rw [hgj, hgk, smul_smul] at hc
  have hgk_eq : gDes ⟨(i, k), hik⟩ =
      ((dist (p_a i) (p_a k))⁻¹ * (c * dist (p_a i) (p_a j))) • gDes ⟨(i, j), hij⟩ := by
    calc gDes ⟨(i, k), hik⟩
        = (dist (p_a i) (p_a k))⁻¹ • (dist (p_a i) (p_a k) • gDes ⟨(i, k), hik⟩) := by
          rw [smul_smul, inv_mul_cancel₀ hd_ik.ne', one_smul]
      _ = (dist (p_a i) (p_a k))⁻¹ • ((c * dist (p_a i) (p_a j)) • gDes ⟨(i, j), hij⟩) := by
          rw [hc]
      _ = ((dist (p_a i) (p_a k))⁻¹ * (c * dist (p_a i) (p_a j))) • gDes ⟨(i, j), hij⟩ := by
          rw [smul_smul]
  exact hnp_g.2.2 _ hgk_eq

/-- Frozen-neighbor quadratic coercivity on `Metric.closedBall (p_a i) R`: when `y = p_a` on
`outNeighborsFinset G i`, the follower state matrix satisfies a uniform positive quadratic
coercivity bound on any closed ball around `p_a i`. -/
private lemma exists_frozen_quad_coercive_follower {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (hasp : IsOrderedLFFAssumption G gDes)
    {p_a : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp_a_wd : IsWellDefinedConfig G p_a) (hp_a_bf : bearingFunction G p_a = gDes)
    {i : Fin n} (hi : 2 ≤ i.val) (R : ℝ) :
    ∃ lam_f > 0, ∀ x ∈ Metric.closedBall (p_a i) R,
      lam_f * ‖x - p_a i‖ ^ 2 ≤
        ∑ j ∈ (outNeighborsFinset G i).attach,
          (dist (p_a i) (p_a j.1))⁻¹ * ‖projOp (p_a j.1 - x) (x - p_a i)‖ ^ 2 := by
  let N_i := { u : Fin n // u ∈ outNeighborsFinset G i }
  let m_i : ℕ := Fintype.card N_i
  obtain ⟨j₀, j₁, hjk_ne, hij₀, hij₁⟩ := hasp.isOrderedLFFGraph.exists_two_outNeighbors hi
  have hm_ge : 2 ≤ m_i := by
    have hcard := Fintype.card_le_of_injective
      (fun b : Bool ↦ if b then (⟨j₀, mem_outNeighborsFinset.mpr hij₀⟩ : N_i)
        else ⟨j₁, mem_outNeighborsFinset.mpr hij₁⟩)
      (by
        intro b₁ b₂ h
        cases b₁ <;> cases b₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
          exact absurd h.symm hjk_ne
        · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
          exact absurd h hjk_ne
        · rfl)
    dsimp only [m_i]
    rw [Fintype.card_coe]
    simpa using hcard
  let n_i : ℕ := m_i + 1
  have hn_i_ge : 3 ≤ n_i := by omega
  let e_idx : N_i ≃ Fin m_i := Fintype.equivFin N_i
  let pLead_star : LeaderIdx n_i → EuclideanSpace ℝ (Fin d) := fun u ↦
    p_a (e_idx.symm ⟨u.1.val, u.2⟩).1
  let p_star_cfg : Fin n_i → EuclideanSpace ℝ (Fin d) := oneToManyConfig pLead_star (p_a i)
  have hp_star_wd : IsWellDefinedConfig (oneToManyGraph n_i) p_star_cfg := by
    intro a b hab
    rw [oneToManyGraph_adj_iff] at hab
    rcases hab with ⟨ha, hb⟩
    have ha_eq : a = oneToManyFollower (by omega : 1 ≤ n_i) :=
      Fin.ext (by simp only [oneToManyFollower_def]; omega)
    rw [ha_eq]
    simp only [p_star_cfg, oneToManyConfig_follower,
      oneToManyConfig_leader pLead_star (p_a i) ⟨b, hb⟩, pLead_star]
    exact hp_a_wd (mem_outNeighborsFinset.mp (e_idx.symm ⟨b.val, hb⟩).2)
  let g_star : BearingVector (oneToManyGraph n_i) d :=
    bearingFunction (oneToManyGraph n_i) p_star_cfg
  have hasp_star : IsOneToManyAssumption g_star := by
    refine ⟨hn_i_ge, ⟨p_star_cfg, hp_star_wd, rfl⟩, p_star_cfg, hp_star_wd, rfl, ?_⟩
    intro u₁ u₂ hu₁ hu₂ hu_ne
    let k₁ : N_i := e_idx.symm ⟨u₁.val, hu₁⟩
    let k₂ : N_i := e_idx.symm ⟨u₂.val, hu₂⟩
    have hk_ne : k₁.1 ≠ k₂.1 := by
      intro heq
      have hk_eq : k₁ = k₂ := Subtype.ext heq
      have hfin : (⟨u₁.val, hu₁⟩ : Fin m_i) = ⟨u₂.val, hu₂⟩ := e_idx.symm.injective hk_eq
      exact hu_ne (Fin.ext (congrArg (fun x : Fin m_i ↦ x.val) hfin))
    have hnc := nonCollinear_realizing_follower hasp hp_a_wd hp_a_bf hi
      (mem_outNeighborsFinset.mp k₁.2) (mem_outNeighborsFinset.mp k₂.2) hk_ne
    have hset : ({p_star_cfg u₁, p_star_cfg u₂, p_star_cfg ⟨n_i - 1, by omega⟩} :
        Set (EuclideanSpace ℝ (Fin d))) = {p_a i, p_a k₁.1, p_a k₂.1} := by
      have h1 : p_star_cfg u₁ = p_a k₁.1 :=
        oneToManyConfig_leader pLead_star (p_a i) ⟨u₁, hu₁⟩
      have h2 : p_star_cfg u₂ = p_a k₂.1 :=
        oneToManyConfig_leader pLead_star (p_a i) ⟨u₂, hu₂⟩
      have h3 : p_star_cfg ⟨n_i - 1, by omega⟩ = p_a i :=
        oneToManyConfig_follower (by omega) pLead_star (p_a i)
      rw [h1, h2, h3]
      ext z
      simp [or_left_comm, or_comm]
    rw [hset]
    exact hnc
  have hpStar_eq : oneToManyEquilibriumPos (by omega : 1 ≤ n_i) g_star pLead_star = p_a i := by
    have h := oneToManyEquilibriumPos_eq_of_realizes hasp_star rfl
      (fun u ↦ oneToManyConfig_leader pLead_star (p_a i) u)
    simpa [p_star_cfg] using h
  obtain ⟨lam_f, hlam_f, hcoerc⟩ :=
    exists_pos_mul_norm_sq_le_oneToManyStateMatrix hasp_star hp_star_wd rfl
      (fun u ↦ oneToManyConfig_leader pLead_star (p_a i) u) R
  rw [hpStar_eq] at hcoerc
  refine ⟨lam_f, hlam_f, fun x hx ↦ ?_⟩
  have hquad_eq :
      (x - p_a i).ofLp ⬝ᵥ (oneToManyStateMatrix pLead_star (p_a i) x *ᵥ (x - p_a i).ofLp) =
        ∑ j ∈ (outNeighborsFinset G i).attach,
          (dist (p_a i) (p_a j.1))⁻¹ * ‖projOp (p_a j.1 - x) (x - p_a i)‖ ^ 2 := by
    rw [dotProduct_oneToManyStateMatrix_mulVec]
    let e_lead : LeaderIdx n_i ≃ N_i :=
      { toFun := fun u ↦ e_idx.symm ⟨u.1.val, u.2⟩
        invFun := fun k ↦ ⟨⟨(e_idx k).val, by have := (e_idx k).isLt; dsimp [n_i]; omega⟩,
          (e_idx k).isLt⟩
        left_inv := fun u ↦ by
          ext
          simp
        right_inv := fun k ↦ by
          simp }
    rw [← Finset.univ_eq_attach]
    refine Fintype.sum_equiv e_lead _ _ fun u ↦ ?_
    simp only [pLead_star, e_lead, Equiv.coe_fn_mk, dist_eq_norm, norm_sub_rev]
  exact (hcoerc x hx).trans_eq hquad_eq

/-- Uniform quadratic coercivity for perturbed neighbor positions `y : N_i → E` close to `p_a`:
for any `R > 0`, there exist `δ > 0` and `lam_loc > 0` such that whenever `‖y j - p_a j.1‖ < δ`
for all `j ∈ outNeighborsFinset G i`, the time-varying quadratic form is `≥ lam_loc * ‖x - p_a i‖^2`
uniformly for all `x ∈ Metric.closedBall (p_a i) R`. -/
private lemma exists_uniform_quad_coercive_follower {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (hasp : IsOrderedLFFAssumption G gDes)
    {p_a : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp_a_wd : IsWellDefinedConfig G p_a) (hp_a_bf : bearingFunction G p_a = gDes)
    {i : Fin n} (hi : 2 ≤ i.val) (R : ℝ) :
    ∃ δ > 0, ∃ lam_loc > 0,
      ∀ (y : { u : Fin n // u ∈ outNeighborsFinset G i } → EuclideanSpace ℝ (Fin d)),
        (∀ j, ‖y j - p_a j.1‖ < δ) →
        ∀ x ∈ Metric.closedBall (p_a i) R,
          lam_loc * ‖x - p_a i‖ ^ 2 ≤
            (x - p_a i).ofLp ⬝ᵥ
              ((∑ j ∈ (outNeighborsFinset G i).attach,
                  (dist (p_a i) (p_a j.1))⁻¹ • projMatrix (y j - x)) *ᵥ (x - p_a i).ofLp) := by
  let N_i := { u : Fin n // u ∈ outNeighborsFinset G i }
  let term : N_i → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x w ↦ (dist (p_a i) (p_a j.1))⁻¹ * ‖projOp (w - x) (x - p_a i)‖ ^ 2
  let quadForm : EuclideanSpace ℝ (Fin d) → (N_i → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x y ↦ ∑ j ∈ (outNeighborsFinset G i).attach, term j x (y j)
  have hquad_mat : ∀ (x : EuclideanSpace ℝ (Fin d)) (y : N_i → EuclideanSpace ℝ (Fin d)),
      (x - p_a i).ofLp ⬝ᵥ
        ((∑ j ∈ (outNeighborsFinset G i).attach,
            (dist (p_a i) (p_a j.1))⁻¹ • projMatrix (y j - x)) *ᵥ (x - p_a i).ofLp) =
        quadForm x y := by
    intro x y
    dsimp only [quadForm, term]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_projMatrix_mulVec_eq_norm_sq]
  -- Step 1: local quadratic lower bound near each neighbor `p_a j₀.1`
  have hnear_nbr : ∀ j₀ : N_i, ∃ ρ > 0, ∃ c > 0,
      ∀ (x : EuclideanSpace ℝ (Fin d)) (y : N_i → EuclideanSpace ℝ (Fin d)),
        x ∈ Metric.closedBall (p_a j₀.1) ρ →
        (∀ j, ‖y j - p_a j.1‖ ≤ ρ) →
        c * ‖x - p_a i‖ ^ 2 ≤ quadForm x y := by
    intro j₀
    obtain ⟨a₀, b₀, hab_ne, hia₀, hib₀⟩ := hasp.isOrderedLFFGraph.exists_two_outNeighbors hi
    let j₁ : N_i := if j₀.1 = a₀ then ⟨b₀, mem_outNeighborsFinset.mpr hib₀⟩
      else ⟨a₀, mem_outNeighborsFinset.mpr hia₀⟩
    have hj_ne : j₀.1 ≠ j₁.1 := by
      dsimp only [j₁]
      split_ifs with h0
      · rw [h0]; exact hab_ne
      · exact h0
    have hnc := nonCollinear_realizing_follower hasp hp_a_wd hp_a_bf hi
      (mem_outNeighborsFinset.mp j₀.2) (mem_outNeighborsFinset.mp j₁.2) hj_ne
    have hpj1_ne_j0 : p_a j₁.1 - p_a j₀.1 ≠ 0 := by
      intro h0
      have heq : p_a j₁.1 = p_a j₀.1 := sub_eq_zero.mp h0
      rw [heq] at hnc
      have hset : ({p_a i, p_a j₀.1, p_a j₀.1} : Set (EuclideanSpace ℝ (Fin d))) =
          {p_a i, p_a j₀.1} := by
        ext z
        simp
      rw [hset] at hnc
      exact hnc (collinear_pair ℝ (p_a i) (p_a j₀.1))
    have hproj_ne : projOp (p_a j₁.1 - p_a j₀.1) (p_a j₀.1 - p_a i) ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := projOp_eq_zero_iff.mp h0
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact sub_ne_zero.mpr (hp_a_wd (mem_outNeighborsFinset.mp j₀.2)).symm hc
      have hcol : p_a j₁.1 - p_a i = (c⁻¹ * (1 + c)) • (p_a j₀.1 - p_a i) := by
        calc p_a j₁.1 - p_a i
            = c⁻¹ • (c • (p_a j₁.1 - p_a j₀.1) + c • (p_a j₀.1 - p_a i)) := by
              rw [← smul_add, sub_add_sub_cancel, inv_smul_smul₀ hc0]
          _ = c⁻¹ • ((1 : ℝ) • (p_a j₀.1 - p_a i) + c • (p_a j₀.1 - p_a i)) := by
              rw [← hc, one_smul]
          _ = (c⁻¹ * (1 + c)) • (p_a j₀.1 - p_a i) := by
              rw [← add_smul, smul_smul]
      apply hnc
      refine collinear_iff_of_mem (Set.mem_insert _ _) |>.mpr ⟨p_a j₀.1 - p_a i, fun z hz ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨c⁻¹ * (1 + c), ?_⟩
        rw [← hcol, vadd_eq_add, sub_add_cancel]
    let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ term j₁ q.1 q.2
    have hφ_pos : 0 < φ (p_a j₀.1, p_a j₁.1) := by
      dsimp only [φ, term]
      have hw : 0 < (dist (p_a i) (p_a j₁.1))⁻¹ :=
        inv_pos.mpr (dist_pos.mpr (hp_a_wd (mem_outNeighborsFinset.mp j₁.2)))
      have hnrm : 0 < ‖projOp (p_a j₁.1 - p_a j₀.1) (p_a j₀.1 - p_a i)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hproj_ne)
      exact mul_pos hw hnrm
    have hφ_cont : ContinuousAt φ (p_a j₀.1, p_a j₁.1) := by
      have hp := continuousAt_projOp_fun
        (z₀ := (p_a j₀.1, p_a j₁.1))
        (w := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.2)
        (x := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1)
        (v := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 - p_a i)
        continuousAt_snd continuousAt_fst (continuousAt_fst.sub continuousAt_const) hpj1_ne_j0
      exact continuousAt_const.mul ((hp.norm).pow 2)
    obtain ⟨ρ₀, hρ₀, hball₀⟩ :=
      Metric.continuousAt_iff.mp hφ_cont (φ (p_a j₀.1, p_a j₁.1) / 2) (half_pos hφ_pos)
    let r_nbr : ℝ := dist (p_a j₀.1) (p_a i)
    have hr_nbr : 0 < r_nbr := dist_pos.mpr (hp_a_wd (mem_outNeighborsFinset.mp j₀.2)).symm
    let ρ : ℝ := min (ρ₀ / 2) (r_nbr / 2)
    have hρ : 0 < ρ := lt_min (half_pos hρ₀) (half_pos hr_nbr)
    let B_max : ℝ := r_nbr + ρ
    let c : ℝ := (φ (p_a j₀.1, p_a j₁.1) / 2) / (B_max ^ 2 + 1)
    refine ⟨ρ, hρ, c, div_pos (half_pos hφ_pos) (by positivity), fun x y hx hy ↦ ?_⟩
    have hdist_x : dist x (p_a j₀.1) < ρ₀ :=
      (Metric.mem_closedBall.mp hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ₀))
    have hdist_y : dist (y j₁) (p_a j₁.1) < ρ₀ := by
      rw [dist_eq_norm]
      exact (hy j₁).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ₀))
    have hdist_pair : dist (x, y j₁) (p_a j₀.1, p_a j₁.1) < ρ₀ := by
      rw [Prod.dist_eq]
      exact max_lt hdist_x hdist_y
    have hφ_ge : φ (p_a j₀.1, p_a j₁.1) / 2 ≤ term j₁ x (y j₁) := by
      have hlt := (abs_lt.mp (Real.dist_eq _ _ ▸ hball₀ hdist_pair)).1
      dsimp only [φ] at hlt ⊢
      linarith
    have hquad_ge : term j₁ x (y j₁) ≤ quadForm x y :=
      Finset.single_le_sum (f := fun m ↦ term m x (y m))
        (fun m _ ↦ mul_nonneg (inv_nonneg.mpr dist_nonneg) (sq_nonneg _))
        (Finset.mem_attach _ j₁)
    have hnorm_le : ‖x - p_a i‖ ≤ B_max := by
      calc ‖x - p_a i‖ = dist x (p_a i) := (dist_eq_norm x (p_a i)).symm
        _ ≤ dist x (p_a j₀.1) + dist (p_a j₀.1) (p_a i) := dist_triangle _ _ _
        _ ≤ ρ + r_nbr := add_le_add (Metric.mem_closedBall.mp hx) le_rfl
        _ = B_max := add_comm _ _
    have hsq_le : ‖x - p_a i‖ ^ 2 ≤ B_max ^ 2 + 1 := by
      have h0 : 0 ≤ ‖x - p_a i‖ := norm_nonneg _
      nlinarith
    calc c * ‖x - p_a i‖ ^ 2
        ≤ c * (B_max ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hsq_le (div_nonneg (half_pos hφ_pos).le (by positivity))
      _ = φ (p_a j₀.1, p_a j₁.1) / 2 := div_mul_cancel₀ _ (by positivity)
      _ ≤ term j₁ x (y j₁) := hφ_ge
      _ ≤ quadForm x y := hquad_ge
  choose ρ hρ c_nbr hc_nbr hnear_le using hnear_nbr
  obtain ⟨j₀, _, _, hij₀, _⟩ := hasp.isOrderedLFFGraph.exists_two_outNeighbors hi
  let j₀Att : N_i := ⟨j₀, mem_outNeighborsFinset.mpr hij₀⟩
  let ρ_min : ℝ := (outNeighborsFinset G i).attach.inf' ⟨j₀Att, Finset.mem_attach _ _⟩ ρ
  have hρ_min : 0 < ρ_min :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hρ j
  -- Step 2: near `p_a i`, `M_act(x, y)` is positive definite and jointly continuous
  obtain ⟨lam_f, hlam_f, hfrozen_coerc⟩ :=
    exists_frozen_quad_coercive_follower hasp hp_a_wd hp_a_bf hi R
  let p_a_nbr : N_i → EuclideanSpace ℝ (Fin d) := fun j ↦ p_a j.1
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    exact hp_a_wd (mem_outNeighborsFinset.mp j₀Att.2) (Subsingleton.elim _ _)
  have : NeZero d := ⟨hd_pos.ne'⟩
  let M_act : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) →
      Matrix (Fin d) (Fin d) ℝ := fun z ↦
    ∑ j ∈ (outNeighborsFinset G i).attach,
      (dist (p_a i) (p_a j.1))⁻¹ • projMatrix (z.2 j - z.1)
  have hM_herm : ∀ z, (M_act z).IsHermitian := fun z ↦
    (posSemidef_sum_projMatrix (outNeighborsFinset G i).attach
      (fun _ _ ↦ inv_nonneg.mpr dist_nonneg) (fun j ↦ z.2 j - z.1)).isHermitian
  have hM_pd0 : (M_act (p_a i, p_a_nbr)).PosDef := by
    dsimp only [M_act, p_a_nbr]
    have hterm : ∀ j ∈ (outNeighborsFinset G i).attach,
        (dist (p_a i) (p_a j.1))⁻¹ • projMatrix (p_a j.1 - p_a i) =
          (dist (p_a i) (p_a j.1))⁻¹ •
            projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) := by
      intro j _
      have hij : G.Adj i j.1 := mem_outNeighborsFinset.mp j.2
      have hd_pos_j : 0 < dist (p_a i) (p_a j.1) := dist_pos.mpr (hp_a_wd hij)
      have hgf : gDes ⟨(i, j.1), hij⟩ = bearingVec (p_a i) (p_a j.1) := by
        rw [← hp_a_bf]
        rfl
      have hbearing : p_a j.1 - p_a i = dist (p_a i) (p_a j.1) • gDes ⟨(i, j.1), hij⟩ := by
        rw [hgf]
        exact sub_eq_dist_smul_bearingVec (p_a i) (p_a j.1)
      rw [hbearing, projMatrix_smul_pos hd_pos_j]
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨a₀, b₀, hab_ne, hia₀, hib₀⟩ := hasp.isOrderedLFFGraph.exists_two_outNeighbors hi
    refine posDef_sum_projMatrix_of_exists_areNonParallel (outNeighborsFinset G i).attach
      (fun m _ ↦ inv_pos.mpr (dist_pos.mpr (hp_a_wd (mem_outNeighborsFinset.mp m.2))))
      (fun m ↦ gDes ⟨(i, m.1), mem_outNeighborsFinset.mp m.2⟩) ?_
    refine ⟨⟨a₀, mem_outNeighborsFinset.mpr hia₀⟩, Finset.mem_attach _ _,
      ⟨b₀, mem_outNeighborsFinset.mpr hib₀⟩, Finset.mem_attach _ _, ?_⟩
    exact hasp.areNonParallel_bearing hi hia₀ hib₀ hab_ne
  have hM_cont0 : ContinuousAt M_act (p_a i, p_a_nbr) := by
    let : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.normedSpace
    have hsum : ∀ s : Finset N_i,
        ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦
          ∑ j ∈ s, (dist (p_a i) (p_a j.1))⁻¹ • projMatrix (z.2 j - z.1)) (p_a i, p_a_nbr) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        have ha_cont : ContinuousAt
            (fun z : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦
              (dist (p_a i) (p_a a.1))⁻¹ • projMatrix (z.2 a - z.1)) (p_a i, p_a_nbr) := by
          have hij : G.Adj i a.1 := mem_outNeighborsFinset.mp a.2
          have hdiff : ContinuousAt
              (fun z : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦
                z.2 a - z.1) (p_a i, p_a_nbr) :=
            ((continuous_apply a).continuousAt.comp continuousAt_snd).sub continuousAt_fst
          have hne : p_a a.1 - p_a i ≠ 0 := sub_ne_zero.mpr (hp_a_wd hij).symm
          have hp : ContinuousAt
              (fun z : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦
                projMatrix (z.2 a - z.1)) (p_a i, p_a_nbr) :=
            ContinuousAt.comp (g := projMatrix (d := d))
              (f := fun z : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦
                z.2 a - z.1)
              (continuousAt_projMatrix hne) hdiff
          exact hp.const_smul ((dist (p_a i) (p_a a.1))⁻¹)
        have hcomb : ContinuousAt
            (fun z : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦
              (dist (p_a i) (p_a a.1))⁻¹ • projMatrix (z.2 a - z.1) +
                ∑ j ∈ s, (dist (p_a i) (p_a j.1))⁻¹ • projMatrix (z.2 j - z.1))
            (p_a i, p_a_nbr) :=
          ha_cont.add ih
        refine hcomb.congr (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [Finset.sum_insert ha]
    exact hsum (outNeighborsFinset G i).attach
  have hmin_cont0 : ContinuousAt (fun z ↦ minEigenvalue (hM_herm z)) (p_a i, p_a_nbr) :=
    continuousAt_minEigenvalue hM_herm hM_cont0
  have hmin_pos0 : 0 < minEigenvalue (hM_herm (p_a i, p_a_nbr)) :=
    (minEigenvalue_pos_iff_posDef (hM_herm (p_a i, p_a_nbr))).mpr hM_pd0
  obtain ⟨δ_center, hδ_center, hball_center⟩ :=
    Metric.continuousAt_iff.mp hmin_cont0
      (minEigenvalue (hM_herm (p_a i, p_a_nbr)) / 2) (half_pos hmin_pos0)
  -- Step 3: uniform continuity on compact far region `K_far ×ˢ Metric.closedBall p_a_nbr r_center`
  let diffForm : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun z ↦ quadForm z.1 z.2 - quadForm z.1 p_a_nbr
  let dMin_i : ℝ :=
    (outNeighborsFinset G i).attach.inf' ⟨j₀Att, Finset.mem_attach _ _⟩
      fun j ↦ dist (p_a i) (p_a j.1)
  have hdMin_i : 0 < dMin_i :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ dist_pos.mpr (hp_a_wd (mem_outNeighborsFinset.mp j.2))
  let r_center : ℝ := min (min (ρ_min / 2) (dMin_i / 4)) δ_center
  have hr_center : 0 < r_center := lt_min (lt_min (half_pos hρ_min) (by positivity)) hδ_center
  let K_far : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (p_a i) R \
      (Metric.ball (p_a i) r_center ∪ ⋃ j₀ : N_i, Metric.ball (p_a j₀.1) (ρ j₀))
  have hK_far_compact : IsCompact K_far :=
    (isCompact_closedBall _ _).diff
      (Metric.isOpen_ball.union (isOpen_iUnion fun _ ↦ Metric.isOpen_ball))
  let S_far : Set (EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d))) :=
    K_far ×ˢ Metric.closedBall p_a_nbr r_center
  have hS_far_compact : IsCompact S_far :=
    hK_far_compact.prod (isCompact_closedBall _ _)
  have hS_far_cont : ContinuousOn diffForm S_far := by
    have hterm_cont : ∀ j ∈ (outNeighborsFinset G i).attach,
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦
          term j z.1 (z.2 j)) S_far := by
      intro j _ z hz
      have hnot_ball : z.1 ∉ Metric.ball (p_a j.1) (ρ j) := fun hb ↦
        hz.1.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, hb⟩))
      have hxj : ρ_min ≤ ‖p_a j.1 - z.1‖ := by
        have h1 : ρ j ≤ dist z.1 (p_a j.1) :=
          not_lt.mp (by simpa [Metric.mem_ball] using hnot_ball)
        rw [dist_eq_norm, norm_sub_rev] at h1
        exact (Finset.inf'_le _ (Finset.mem_attach _ j)).trans h1
      have hyj : ‖z.2 j - p_a j.1‖ ≤ r_center := by
        have h1 : dist (z.2 j) (p_a_nbr j) ≤ dist z.2 p_a_nbr := dist_le_pi_dist z.2 p_a_nbr j
        simpa [p_a_nbr, dist_eq_norm] using h1.trans (Metric.mem_closedBall.mp hz.2)
      have hwx : z.2 j - z.1 ≠ 0 := by
        intro h0
        have heq : z.2 j = z.1 := sub_eq_zero.mp h0
        rw [heq, norm_sub_rev] at hyj
        have hr_le : r_center ≤ ρ_min / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hp := continuousAt_projOp_fun
        (w := fun q : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦ q.2 j)
        (x := fun q : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦ q.1)
        (v := fun q : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦ q.1 - p_a i)
        ((continuous_apply j).continuousAt.comp continuousAt_snd) continuousAt_fst
        (continuousAt_fst.sub continuousAt_const) hwx
      exact (continuousAt_const.mul ((hp.norm).pow 2)).continuousWithinAt
    have hfrozen_cont : ∀ j ∈ (outNeighborsFinset G i).attach,
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦
          term j z.1 (p_a_nbr j)) S_far := by
      intro j _ z hz
      have hnot_ball : z.1 ∉ Metric.ball (p_a j.1) (ρ j) := fun hb ↦
        hz.1.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, hb⟩))
      have hxj : ρ_min ≤ ‖p_a j.1 - z.1‖ := by
        have h1 : ρ j ≤ dist z.1 (p_a j.1) :=
          not_lt.mp (by simpa [Metric.mem_ball] using hnot_ball)
        rw [dist_eq_norm, norm_sub_rev] at h1
        exact (Finset.inf'_le _ (Finset.mem_attach _ j)).trans h1
      have hwx : p_a_nbr j - z.1 ≠ 0 := by
        intro h0
        have hnorm0 : ‖p_a j.1 - z.1‖ = 0 := norm_eq_zero.mpr h0
        linarith
      have hp := continuousAt_projOp_fun
        (w := fun _ : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦ p_a_nbr j)
        (x := fun q : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦ q.1)
        (v := fun q : EuclideanSpace ℝ (Fin d) × (N_i → EuclideanSpace ℝ (Fin d)) ↦ q.1 - p_a i)
        continuousAt_const continuousAt_fst (continuousAt_fst.sub continuousAt_const) hwx
      exact (continuousAt_const.mul ((hp.norm).pow 2)).continuousWithinAt
    dsimp only [diffForm, quadForm]
    exact (continuousOn_finset_sum_set _ _ _ hterm_cont).sub
      (continuousOn_finset_sum_set _ _ _ hfrozen_cont)
  let eps_far : ℝ := (lam_f / 2) * r_center ^ 2
  have heps_far : 0 < eps_far := by positivity
  obtain ⟨δ_far, hδ_far, hunif_far⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hS_far_compact.uniformContinuousOn_of_continuous hS_far_cont) eps_far heps_far
  -- Combine all radii and coercivity constants
  let δ : ℝ := min r_center δ_far
  have hδ : 0 < δ := lt_min hr_center hδ_far
  let c_nbr_min : ℝ := (outNeighborsFinset G i).attach.inf' ⟨j₀Att, Finset.mem_attach _ _⟩ c_nbr
  have hc_nbr_min : 0 < c_nbr_min :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hc_nbr j
  let lam_loc : ℝ := min (min (lam_f / 2) c_nbr_min) (minEigenvalue (hM_herm (p_a i, p_a_nbr)) / 2)
  have hlam_loc : 0 < lam_loc :=
    lt_min (lt_min (half_pos hlam_f) hc_nbr_min) (half_pos hmin_pos0)
  refine ⟨δ, hδ, lam_loc, hlam_loc, fun y hy x hxR ↦ ?_⟩
  rw [hquad_mat]
  have hy_dist : dist y p_a_nbr < δ := by
    rw [dist_pi_lt_iff hδ]
    intro j
    simpa [p_a_nbr, dist_eq_norm] using hy j
  have hy_le_r_center : y ∈ Metric.closedBall p_a_nbr r_center :=
    Metric.mem_closedBall.mpr (hy_dist.le.trans (min_le_left _ _))
  by_cases hxc : x ∈ Metric.ball (p_a i) r_center
  · -- Case 1: `x` is near `p_a i`
    have hdist_z : dist (x, y) (p_a i, p_a_nbr) < δ_center := by
      rw [Prod.dist_eq]
      exact max_lt
        ((Metric.mem_ball.mp hxc).trans_le (min_le_right _ _))
        (hy_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have heig_ge :
        minEigenvalue (hM_herm (p_a i, p_a_nbr)) / 2 ≤ minEigenvalue (hM_herm (x, y)) := by
      have hlt := (abs_lt.mp (Real.dist_eq _ _ ▸ hball_center hdist_z)).1
      linarith
    have hquad_pos : minEigenvalue (hM_herm (x, y)) * ‖x - p_a i‖ ^ 2 ≤
        (x - p_a i).ofLp ⬝ᵥ (M_act (x, y) *ᵥ (x - p_a i).ofLp) :=
      minEigenvalue_mul_norm_sq_le (hM_herm (x, y)) (x - p_a i)
    have hM_eq : (x - p_a i).ofLp ⬝ᵥ (M_act (x, y) *ᵥ (x - p_a i).ofLp) = quadForm x y :=
      hquad_mat x y
    calc lam_loc * ‖x - p_a i‖ ^ 2
        ≤ (minEigenvalue (hM_herm (p_a i, p_a_nbr)) / 2) * ‖x - p_a i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ minEigenvalue (hM_herm (x, y)) * ‖x - p_a i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right heig_ge (sq_nonneg _)
      _ ≤ (x - p_a i).ofLp ⬝ᵥ (M_act (x, y) *ᵥ (x - p_a i).ofLp) := hquad_pos
      _ = quadForm x y := hM_eq
  · by_cases hxn : ∃ j₀ : N_i, x ∈ Metric.ball (p_a j₀.1) (ρ j₀)
    · -- Case 2: `x` is near some out-neighbor `p_a j₀.1`
      obtain ⟨j₀, hxj₀⟩ := hxn
      have hy_le_ρ : ∀ j, ‖y j - p_a j.1‖ ≤ ρ j₀ := by
        intro j
        have h1 : ‖y j - p_a j.1‖ ≤ r_center := (hy j).le.trans (min_le_left _ _)
        have h2 : r_center ≤ ρ_min :=
          (min_le_left _ _).trans ((min_le_left _ _).trans (half_le_self hρ_min.le))
        exact h1.trans (h2.trans (Finset.inf'_le _ (Finset.mem_attach _ j₀)))
      have hc_le : lam_loc ≤ c_nbr j₀ :=
        (min_le_left _ _).trans ((min_le_right _ _).trans
          (Finset.inf'_le _ (Finset.mem_attach _ j₀)))
      exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)).trans
        (hnear_le j₀ x y (Metric.ball_subset_closedBall hxj₀) hy_le_ρ)
    · -- Case 3: `x ∈ K_far`
      have hx_far : x ∈ K_far := ⟨hxR, fun hmem ↦ by
        rcases hmem with h1 | h2
        · exact hxc h1
        · exact hxn (Set.mem_iUnion.mp h2)⟩
      have hdist_far : dist (x, y) (x, p_a_nbr) < δ_far := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hδ_far (hy_dist.trans_le (min_le_right _ _))
      have hp_a_nbr_mem : p_a_nbr ∈ Metric.closedBall p_a_nbr r_center :=
        Metric.mem_closedBall_self hr_center.le
      have hdiff_lt : |quadForm x y - quadForm x p_a_nbr| < eps_far := by
        have h := hunif_far (x, y) ⟨hx_far, hy_le_r_center⟩ (x, p_a_nbr) ⟨hx_far, hp_a_nbr_mem⟩
          hdist_far
        simpa [diffForm, Real.dist_eq] using h
      have hquad_frozen : lam_f * ‖x - p_a i‖ ^ 2 ≤ quadForm x p_a_nbr :=
        hfrozen_coerc x hxR
      have hx_norm_ge : r_center ≤ ‖x - p_a i‖ := by
        have h1 : r_center ≤ dist x (p_a i) := not_lt.mp (by simpa [Metric.mem_ball] using hxc)
        rwa [dist_eq_norm] at h1
      have heps_le : eps_far ≤ (lam_f / 2) * ‖x - p_a i‖ ^ 2 := by
        dsimp only [eps_far]
        gcongr
      have hlam_le : lam_loc ≤ lam_f / 2 :=
        (min_le_left _ _).trans (min_le_left _ _)
      have hquad_ge : (lam_f / 2) * ‖x - p_a i‖ ^ 2 ≤ quadForm x y := by
        have h1 := (abs_lt.mp hdiff_lt).1
        linarith
      exact (mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)).trans hquad_ge

/-- **Theorem 2 (`tex/extended-LFF.tex:86-89`)**: under Assumption 2 on an ordered LFF digraph `G`,
along any collision-free trajectory `p` of `directedBofcField G gDes` whose first follower avoids
the measure-zero unstable ray `p 0 0 + ℝ≥0 • gDes_{10}`, every agent `i` converges globally and
exponentially fast to the unique target configuration `p_a = orderedLFFTargetConfig`. -/
theorem orderedLFF_cascade_exp_convergence {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (hasp : IsOrderedLFFAssumption G gDes)
    {p : ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hp_ode : ∀ t ≥ 0, HasDerivAt p (directedBofcField G gDes (p t)) t)
    (hp_wd : ∀ t ≥ 0, IsWellDefinedConfig G (p t))
    (hray : ∀ c : ℝ, 0 ≤ c →
      p 0 1 - p 0 0 ≠ c • gDes ⟨(1, 0), hasp.isOrderedLFFGraph.adj_one_zero⟩) :
    ∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i : Fin n,
      ‖p t i - orderedLFFTargetConfig hasp.isOrderedLFFGraph gDes (p 0 0) (p 0 1) i‖ ≤
        C * Real.exp (-lam * t) := by
  have hG := hasp.isOrderedLFFGraph
  let p_a := orderedLFFTargetConfig hG gDes (p 0 0) (p 0 1)
  have hp10 : p 0 1 ≠ p 0 0 := hp_wd 0 le_rfl hG.adj_one_zero
  obtain ⟨hp_a_wd, hp_a_bf⟩ := orderedLFFTargetConfig_realizes hasp hp10
  have hp_cont : ContinuousOn p (Set.Ici (0 : ℝ)) :=
    fun t ht ↦ (hp_ode t ht).continuousAt.continuousWithinAt
  have hp0_eq : ∀ t ≥ 0, p t 0 = p 0 0 := by
    intro t ht
    have h0 : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun τ ↦ p τ 0) 0 s := by
      intro s hs
      have h := (hasDerivAt_pi.mp (hp_ode s hs)) 0
      simpa only [directedBofcField_apply, bofcAgentVel_orderedLFF_zero hG] using h
    apply eq_of_sub_eq_zero
    have hnorm : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun τ ↦ ‖p τ 0 - p 0 0‖ ^ 2) 0 s := by
      intro s hs
      have hsub := (h0 s hs).sub_const (p 0 0)
      have hinn := hsub.inner ℝ hsub
      simpa only [real_inner_self_eq_norm_sq, inner_zero_left, inner_zero_right, add_zero]
        using hinn
    have hle : ‖p t 0 - p 0 0‖ ^ 2 ≤ ‖p 0 0 - p 0 0‖ ^ 2 := by
      have h := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul (lam := 0) hnorm
        (fun _ _ ↦ by simp) ht
      simpa using h
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have h_agent : ∀ m : ℕ, ∀ hm : m < n,
      ∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ‖p t ⟨m, hm⟩ - p_a ⟨m, hm⟩‖ ≤ C * Real.exp (-lam * t) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      match m with
      | 0 =>
        have hzero : (⟨0, hm⟩ : Fin n) = 0 := Fin.ext rfl
        refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩
        rw [hzero, hp0_eq t ht]
        simp only [p_a, orderedLFFTargetConfig_zero, sub_self, norm_zero]
        positivity
      | 1 =>
        have hone : (⟨1, hm⟩ : Fin n) = 1 := Fin.ext (by
          rw [Fin.val_one']
          exact (Nat.mod_eq_of_lt (by have := hG.two_le; omega)).symm)
        have hg10 : ‖gDes ⟨(1, 0), hG.adj_one_zero⟩‖ = 1 :=
          hasp.isRealizable.norm_eq_one ⟨(1, 0), hG.adj_one_zero⟩
        have hp1_ode : ∀ t ≥ 0, HasDerivAt (fun s ↦ p s 1)
            (-projOp (p 0 0 - p t 1) (gDes ⟨(1, 0), hG.adj_one_zero⟩)) t := by
          intro t ht
          have h := (hasDerivAt_pi.mp (hp_ode t ht)) 1
          rw [directedBofcField_apply, bofcAgentVel_orderedLFF_one hG, hp0_eq t ht] at h
          exact h
        obtain ⟨C₁, hC₁, lam₁, hlam₁, hbound₁⟩ :=
          orderedLFF_firstFollower_exp_convergence hg10 hp1_ode hray
        refine ⟨C₁, hC₁, lam₁, hlam₁, fun t ht ↦ ?_⟩
        rw [hone]
        simpa [p_a, dist_eq_norm] using hbound₁ t ht
      | k + 2 =>
        let i : Fin n := ⟨k + 2, hm⟩
        have hi : 2 ≤ i.val := by dsimp [i]; omega
        choose Cj hCj lamj hlamj hboundj using
          fun j : { x : Fin n // x ∈ outNeighborsFinset G i } ↦
            ih j.1.val (hG.adj_lt (mem_outNeighborsFinset.mp j.2)) j.1.isLt
        obtain ⟨j₀, _, _, hij₀, _⟩ := hG.exists_two_outNeighbors hi
        let j₀Att : { x : Fin n // x ∈ outNeighborsFinset G i } :=
          ⟨j₀, mem_outNeighborsFinset.mpr hij₀⟩
        let μ : ℝ :=
          ((outNeighborsFinset G i).attach.inf' ⟨j₀Att, Finset.mem_attach _ _⟩ lamj)
        have hμ : 0 < μ :=
          (Finset.lt_inf'_iff ⟨j₀Att, Finset.mem_attach _ _⟩).mpr fun j _ ↦ hlamj j
        let K : ℝ := ∑ j ∈ (outNeighborsFinset G i).attach, (dist (p_a i) (p_a j.1))⁻¹ * Cj j
        have hK : 0 ≤ K := Finset.sum_nonneg fun j _ ↦
          mul_nonneg (inv_nonneg.mpr dist_nonneg) (hCj j).le
        let e : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ p s i - p_a i
        let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦
          ∑ j ∈ (outNeighborsFinset G i).attach,
            (dist (p_a i) (p_a j.1))⁻¹ • projMatrix (p s j.1 - p s i)
        let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
          ∑ j ∈ (outNeighborsFinset G i).attach,
            (dist (p_a i) (p_a j.1))⁻¹ • projOp (p s j.1 - p s i) (p s j.1 - p_a j.1)
        have hf_bound : ∀ t ≥ 0, ‖f t‖ ≤ K * Real.exp (-μ * t) := by
          intro t ht
          dsimp only [f, K]
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr dist_nonneg)
          have hμ_le : μ ≤ lamj j := Finset.inf'_le lamj (Finset.mem_attach _ _)
          have hexp_le : Real.exp (-lamj j * t) ≤ Real.exp (-μ * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact (norm_projOp_le _ _).trans
            ((hboundj j t ht).trans (mul_le_mul_of_nonneg_left hexp_le (hCj j).le))
        have hM_psd : ∀ s ≥ 0, (M s).PosSemidef := fun s _ ↦
          posSemidef_sum_projMatrix (outNeighborsFinset G i).attach
            (fun _ _ ↦ inv_nonneg.mpr dist_nonneg) (fun j ↦ p s j.1 - p s i)
        obtain ⟨R_i, hR_i, hbound_R⟩ :=
          follower_trajectory_bounded hK hμ hM_psd hf_bound
            (fun s hs ↦ follower_quad_hasDerivAt hp_a_wd hp_a_bf hp_ode i hs)
        obtain ⟨δ_i, hδ_i, lam_loc, hlam_loc, hcoerc_loc⟩ :=
          exists_uniform_quad_coercive_follower hasp hp_a_wd hp_a_bf hi R_i
        let C_nbr_max : ℝ :=
          (outNeighborsFinset G i).attach.sup' ⟨j₀Att, Finset.mem_attach _ _⟩ Cj
        have hC_nbr_max : 0 < C_nbr_max :=
          (Finset.lt_sup'_iff ⟨j₀Att, Finset.mem_attach _ _⟩).mpr
            ⟨j₀Att, Finset.mem_attach _ _, hCj j₀Att⟩
        let T : ℝ := max 0 (Real.log (C_nbr_max / δ_i + 1) / μ)
        have hT : 0 ≤ T := le_max_left 0 _
        have hnbr_close : ∀ t ≥ T, ∀ j : { x : Fin n // x ∈ outNeighborsFinset G i },
            ‖p t j.1 - p_a j.1‖ < δ_i := by
          intro t ht j
          have ht0 : 0 ≤ t := hT.trans ht
          have ht_log : Real.log (C_nbr_max / δ_i + 1) ≤ μ * t := by
            have h1 : Real.log (C_nbr_max / δ_i + 1) / μ ≤ t := (le_max_right 0 _).trans ht
            have h2 := (div_le_iff₀ hμ).mp h1
            linarith
          have hexp_bound : Real.exp (-μ * t) ≤ (C_nbr_max / δ_i + 1)⁻¹ := by
            have hneg : -μ * t = -(μ * t) := by ring
            rw [hneg, Real.exp_neg]
            have hexp_ge : C_nbr_max / δ_i + 1 ≤ Real.exp (μ * t) := by
              calc C_nbr_max / δ_i + 1
                  = Real.exp (Real.log (C_nbr_max / δ_i + 1)) :=
                    (Real.exp_log (by positivity)).symm
                _ ≤ Real.exp (μ * t) := Real.exp_le_exp.mpr ht_log
            exact inv_anti₀ (by positivity) hexp_ge
          have hμ_le : μ ≤ lamj j := Finset.inf'_le lamj (Finset.mem_attach _ _)
          have hexp_le : Real.exp (-lamj j * t) ≤ Real.exp (-μ * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hCj_le : Cj j ≤ C_nbr_max := Finset.le_sup' Cj (Finset.mem_attach _ _)
          calc ‖p t j.1 - p_a j.1‖
              ≤ Cj j * Real.exp (-lamj j * t) := hboundj j t ht0
            _ ≤ C_nbr_max * Real.exp (-μ * t) :=
                mul_le_mul hCj_le hexp_le (Real.exp_nonneg _) hC_nbr_max.le
            _ ≤ C_nbr_max * (C_nbr_max / δ_i + 1)⁻¹ :=
                mul_le_mul_of_nonneg_left hexp_bound hC_nbr_max.le
            _ < δ_i := by
                rw [mul_inv_lt_iff₀ (by positivity)]
                have hmul : δ_i * (C_nbr_max / δ_i + 1) = C_nbr_max + δ_i := by
                  field_simp [hδ_i.ne']
                linarith
        have hquad_shift : ∀ s ≥ 0,
            lam_loc * ‖e (s + T)‖ ^ 2 ≤ (e (s + T)).ofLp ⬝ᵥ (M (s + T) *ᵥ (e (s + T)).ofLp) := by
          intro s hs
          have hsT : 0 ≤ s + T := by linarith
          have hball : p (s + T) i ∈ Metric.closedBall (p_a i) R_i := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact hbound_R (s + T) hsT
          exact hcoerc_loc (fun j ↦ p (s + T) j.1)
            (hnbr_close (s + T) (by linarith)) (p (s + T) i) hball
        have hf_shift : ∀ s ≥ 0, ‖f (s + T)‖ ≤ (K * Real.exp (-μ * T)) * Real.exp (-μ * s) := by
          intro s hs
          calc ‖f (s + T)‖ ≤ K * Real.exp (-μ * (s + T)) := hf_bound (s + T) (by linarith)
            _ = (K * Real.exp (-μ * T)) * Real.exp (-μ * s) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              ring
        have hderiv_shift : ∀ s ≥ 0, HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖e (τ + T)‖ ^ 2)
            (-(e (s + T)).ofLp ⬝ᵥ (M (s + T) *ᵥ (e (s + T)).ofLp) +
              ⟪e (s + T), f (s + T)⟫_ℝ) s := by
          intro s hs
          have hcomp : HasDerivAt (fun τ ↦ τ + T) 1 s := (hasDerivAt_id s).add_const T
          have hd :=
            (follower_quad_hasDerivAt hp_a_wd hp_a_bf hp_ode i (by linarith : 0 ≤ s + T)).comp
              s hcomp
          simpa only [Function.comp_def, mul_one] using hd
        obtain ⟨C_tail, hC_tail, α, hα, htail⟩ :=
          exists_norm_le_mul_exp_of_hasDerivAt_quad_bound hlam_loc hμ
            hquad_shift hf_shift hderiv_shift
        have hcont_head : ContinuousOn (fun t ↦ ‖e t‖ * Real.exp (α * t)) (Set.Icc 0 T) := by
          have hpi_cont : ContinuousOn (fun t ↦ p t i) (Set.Icc 0 T) :=
            (continuous_apply i).continuousOn.comp
              (hp_cont.mono Set.Icc_subset_Ici_self) (fun _ _ ↦ Set.mem_univ _)
          exact ((hpi_cont.sub continuousOn_const).norm).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn
        obtain ⟨B_head, hB_head⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_head
        let C_i : ℝ := max (|B_head| + 1) (C_tail * Real.exp (α * T))
        have hC_i : 0 < C_i := lt_of_lt_of_le (by positivity) (le_max_left _ _)
        refine ⟨C_i, hC_i, α, hα, fun t ht ↦ ?_⟩
        by_cases htT : t ≤ T
        · have hb := hB_head t ⟨ht, htT⟩
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))] at hb
          have h1 : ‖e t‖ * Real.exp (α * t) ≤ C_i :=
            hb.trans ((le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans
              (le_max_left _ _)))
          calc ‖e t‖ = (‖e t‖ * Real.exp (α * t)) * Real.exp (-α * t) := by
                rw [mul_assoc, ← Real.exp_add]
                simp
            _ ≤ C_i * Real.exp (-α * t) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        · push Not at htT
          have hs : 0 ≤ t - T := sub_nonneg.mpr htT.le
          have hts := htail (t - T) hs
          rw [sub_add_cancel] at hts
          calc ‖e t‖ ≤ C_tail * Real.exp (-α * (t - T)) := hts
            _ = (C_tail * Real.exp (α * T)) * Real.exp (-α * t) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              ring
            _ ≤ C_i * Real.exp (-α * t) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  choose Ci hCi lami hlami hboundi using fun i : Fin n ↦ h_agent i.val i.isLt
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty Ci
  let lam : ℝ := Finset.univ.inf' Finset.univ_nonempty lami
  have hC : 0 < C := (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨0, Finset.mem_univ _, hCi 0⟩
  have hlam : 0 < lam :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlami i
  refine ⟨C, hC, lam, hlam, fun t ht i ↦ ?_⟩
  have hCi_le : Ci i ≤ C := Finset.le_sup' Ci (Finset.mem_univ i)
  have hlam_le : lam ≤ lami i := Finset.inf'_le lami (Finset.mem_univ i)
  have hexp_le : Real.exp (-lami i * t) ≤ Real.exp (-lam * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (hboundi i t ht).trans
    ((mul_le_mul_of_nonneg_right hCi_le (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hexp_le hC.le))

end CascadeExponentialConvergence

end Papers.arxiv_2501_12355
