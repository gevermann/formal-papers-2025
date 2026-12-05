module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2511_11122.Defs
public import Papers.arxiv_2511_11122.RiccatiBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.CostAndLipschitz
import Papers.arxiv_2511_11122.Gronwall
import Papers.arxiv_2511_11122.TailExpIntegral
import Papers.arxiv_2511_11122.VariationalConvergence
import TauCeti.Analysis.Convex.Midpoint

/-!
# Exponential Trajectory Convergence and LQR Riccati Structure

Section 4.2 (Remark 4.3) and Section 4.3 (`\label{thm: conv of traj}` and
`\label{cor: conv of traj}`, `main.tex:1107-1458`) of Yuyang Huang, Dante Kalise, and Hicham
Kouhkouh, *Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence Rates*
(`arXiv:2511.11122`), formalized under standard Lean axioms. Semiconcavity
everywhere-differentiability and the Turnpike results
are formalized downstream in `Papers/arxiv_2511_11122/SemiconcavityAndTurnpike.lean`.

1. **LQR discounted algebraic Riccati equation (`\label{rem: lqr}` / Remark 4.3)**: explicit
   scalar-multiple symmetric solution `E = ϱ • 1` of `lam • E = c • 1 - E * E`, orthogonal
   conjugation invariance, and exact verification of the LQR feedback control and trajectory.
2. **Exponential convergence of quasi-optimal trajectories**:
   repaired Grönwall residual with the missing `K` factor restored, sharp small-parameter paper
   residual, and initial-state distance replacement when `r ≤ infDist x M`.
3. **Optimal trajectory & velocity convergence**: unconditional
   a.e. velocity bound for arbitrary `M > 0` together with tube-trapping bounds for downstream
   semiconcavity and turnpike results.

## Source correspondence
- Section 4.2 Remark 4.3 (`main.tex:1107-1120`): `lqr_algebraic_riccati_eq`,
  `lqr_algebraic_riccati_orthog_conj`, `lqr_feedback_traj_and_valueFun`.
- Section 4.3 Theorem 4.5 (`main.tex:1302-1393`):
  `trajectory_conv_of_isQuasiOptCtrl`, `trajectory_conv_of_isQuasiOptCtrl_paper_residual`,
  `trajectory_conv_of_isQuasiOptCtrl_init_dist`.
- Section 4.3 Corollary 4.6 (`main.tex:1398-1458`):
  `corollary_conv_of_traj_with_tube`, `corollary_conv_of_traj`.

## Formalization notes
- **Section 4.3 (`main.tex:1341, 1349, 1365`)**: integrating the
  differential Grönwall inequality from Theorem 3.4 on `[τ, t]` carries a factor `K = c₁ / (2 C₂)`
  in front of `ε₀` (`K * ε₀ ∫_τ^t e^{-C(s,t)} ds ≤ K * δ⁻¹ * ε₀`), omitted in `main.tex:1341`.
  Using the sharp lower quadratic bound `C₁ d(t)² ≤ ũ(y t)` and upper bound `ũ(y τ) ≤ C₂ d(τ)²`
  on the practical-stability tube yields the sharp general residual
  `(ε₀ / C₁) * (K * δ⁻¹ + exp(-δ (t - τ)))` (`trajectory_conv_of_isQuasiOptCtrl`), and whenever
  `‖η‖_∞ * K + lam ≤ 1` (`K ≤ δ + 1`), `K * δ⁻¹ ≤ 1 + δ⁻¹` recovers the paper's residual
  `(ε₀ / C₁) * (1 + δ⁻¹ + (2 + ‖η‖_∞) * exp(-δ (t - τ)))`
  (`trajectory_conv_of_isQuasiOptCtrl_paper_residual`).
- **Section 4.3 (`main.tex:1386`)**: replacing `dist(y(τ), M)²` by `dist(x, M)²` requires
  `r ≤ dist(x, M)` (or `dist(y(τ), M) ≤ dist(x, M)`); when `dist(x, M) < r`, a quasi-optimal
  trajectory starting near `M` can satisfy `dist(x, M) < dist(y(τ), M) ≤ r`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2511_11122

variable {n : ℕ}

/-! ### 1. LQR Discounted Algebraic Riccati Equation (`main.tex:1107-1120`) -/

section LQR

/-- **Discounted algebraic Riccati equation for the scalar LQR problem** (`main.tex:1115-1120`):
for `lam : ℝ` and `c > 0`, `E = riccatiRate lam c • 1` is symmetric and satisfies
`lam • E = c • 1 - E * E`. -/
theorem lqr_algebraic_riccati_eq {lam c : ℝ} (hc : 0 < c) :
    let E : Matrix (Fin n) (Fin n) ℝ :=
      riccatiRate lam c • (1 : Matrix (Fin n) (Fin n) ℝ)
    E.IsSymm ∧ lam • E = c • (1 : Matrix (Fin n) (Fin n) ℝ) - E * E := by
  set ϱ := riccatiRate lam c
  have hpoly : ϱ ^ 2 + lam * ϱ - c = 0 := riccatiRate_sq_add_mul_sub hc.le
  refine ⟨?_, ?_⟩
  · change (ϱ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = ϱ • (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  · calc lam • (ϱ • (1 : Matrix (Fin n) (Fin n) ℝ))
        = (lam * ϱ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [smul_smul]
      _ = (c - ϱ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          congr 1; linarith
      _ = c • (1 : Matrix (Fin n) (Fin n) ℝ) - (ϱ * ϱ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [sq, sub_smul]
      _ = c • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (ϱ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (ϱ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul]

/-- **Orthogonal invariance of the discounted algebraic Riccati equation**: if `E` is a symmetric
solution of `lam • E = c • 1 - E * E` and `U` is orthogonal (`U * Uᵀ = 1` and `Uᵀ * U = 1`),
then `Uᵀ * E * U` is also a symmetric solution. -/
theorem lqr_algebraic_riccati_orthog_conj {lam c : ℝ}
    {E U : Matrix (Fin n) (Fin n) ℝ} (hE_sym : E.IsSymm)
    (hE_eq : lam • E = c • (1 : Matrix (Fin n) (Fin n) ℝ) - E * E)
    (hU_mul : U * Uᵀ = 1) (hU_mul' : Uᵀ * U = 1) :
    (Uᵀ * E * U).IsSymm ∧
      lam • (Uᵀ * E * U) = c • (1 : Matrix (Fin n) (Fin n) ℝ) - (Uᵀ * E * U) * (Uᵀ * E * U) := by
  refine ⟨?_, ?_⟩
  · change (Uᵀ * E * U)ᵀ = Uᵀ * E * U
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hE_sym.eq,
      Matrix.mul_assoc]
  · calc lam • (Uᵀ * E * U) = Uᵀ * (lam • E) * U := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = Uᵀ * (c • (1 : Matrix (Fin n) (Fin n) ℝ) - E * E) * U := by rw [hE_eq]
      _ = c • (Uᵀ * U) - (Uᵀ * E) * (E * U) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          simp [Matrix.mul_assoc]
      _ = c • (1 : Matrix (Fin n) (Fin n) ℝ) - (Uᵀ * E * U) * (Uᵀ * E * U) := by
          rw [hU_mul']
          have hsq : (Uᵀ * E * U) * (Uᵀ * E * U) = (Uᵀ * E) * (E * U) := by
            calc (Uᵀ * E * U) * (Uᵀ * E * U)
                = Uᵀ * E * (U * Uᵀ) * (E * U) := by simp only [Matrix.mul_assoc]
              _ = (Uᵀ * E) * (E * U) := by rw [hU_mul, Matrix.mul_one, Matrix.mul_assoc]
          rw [hsq]

/-- **LQR feedback trajectory, control law, and exact cost evaluation** (`main.tex:1115-1120`):
for `lam > 0`, `c > 0`, `ϱ = riccatiRate lam c`, and `α*(s) = -(ϱ • (exp(-ϱ * s) • x))`,
the trajectory is `y(t) = exp(-ϱ * t) • x`, `α*(t) = -E *ᵥ y(t)` for `E = ϱ • 1`, and the
discounted quadratic cost equals `(ϱ / 2) * ‖x‖² = unboundedRiccatiValueFun lam c {0} x`. -/
theorem lqr_feedback_traj_and_valueFun {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin n)) :
    let ϱ := riccatiRate lam c
    let E : Matrix (Fin n) (Fin n) ℝ := ϱ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let αStar : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ -(ϱ • (Real.exp (-ϱ * s) • x))
    IsUnboundedCtrl lam αStar ∧
    (∀ t ≥ 0, ctrlTrajectory x αStar t = Real.exp (-ϱ * t) • x) ∧
    (∀ t ≥ 0, EuclideanSpace.equiv (Fin n) ℝ (αStar t) =
      -(E *ᵥ EuclideanSpace.equiv (Fin n) ℝ (ctrlTrajectory x αStar t))) ∧
    (∫ s in Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖αStar s‖ ^ 2 +
      (c / 2 : ℝ) * ‖ctrlTrajectory x αStar s‖ ^ 2) * Real.exp (-lam * s)) =
        (ϱ / 2) * ‖x‖ ^ 2 ∧
    riccatiCost lam c ({0} : Set (EuclideanSpace ℝ (Fin n))) x αStar =
      unboundedRiccatiValueFun lam c ({0} : Set (EuclideanSpace ℝ (Fin n))) x ∧
    unboundedRiccatiValueFun lam c ({0} : Set (EuclideanSpace ℝ (Fin n))) x =
      (ϱ / 2) * ‖x‖ ^ 2 := by
  set ϱ := riccatiRate lam c
  set E : Matrix (Fin n) (Fin n) ℝ := ϱ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let αStar : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ -(ϱ • (Real.exp (-ϱ * s) • x))
  have hϱ_pos : 0 < ϱ := riccatiRate_pos hc
  have hϱ_eq : ϱ ^ 2 + lam * ϱ - c = 0 := riccatiRate_sq_add_mul_sub hc.le
  have hα_cont : Continuous αStar := by fun_prop
  have hrate_pos : 0 < lam + 2 * ϱ := by linarith
  have hexp_comb (s : ℝ) : Real.exp ((2 : ℕ) * (-ϱ * s)) * Real.exp (-lam * s) =
      Real.exp (-(lam + 2 * ϱ) * s) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  have hα_norm_sq (s : ℝ) : ‖αStar s‖ ^ 2 * Real.exp (-lam * s) =
      (ϱ ^ 2 * ‖x‖ ^ 2) * Real.exp (-(lam + 2 * ϱ) * s) := by
    simp only [αStar, norm_neg, norm_smul, Real.norm_of_nonneg hϱ_pos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    linear_combination (ϱ ^ 2 * ‖x‖ ^ 2) * hexp_comb s
  have hα_unb : IsUnboundedCtrl lam αStar := isUnboundedCtrl_iff.2 ⟨hα_cont.measurable,
    Integrable.congr ((exp_neg_integrableOn_Ioi 0 hrate_pos).const_mul (ϱ ^ 2 * ‖x‖ ^ 2))
      (.of_forall fun s ↦ by simp only [hα_norm_sq s])⟩
  have htraj : ∀ t ≥ 0, ctrlTrajectory x αStar t = Real.exp (-ϱ * t) • x := fun t _ ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ Real.exp (-ϱ * r) • x) (αStar s) s := fun s _ ↦ by
      convert (((hasDerivAt_id' s).const_mul (-ϱ)).exp).smul_const x using 1
      simp only [αStar, smul_smul, ← neg_smul]; congr 1; ring
    rw [ctrlTrajectory_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hα_cont.intervalIntegrable 0 t), neg_mul, mul_zero, Real.exp_zero, one_smul]
    abel
  have hfb : ∀ t ≥ 0, EuclideanSpace.equiv (Fin n) ℝ (αStar t) =
      -(E *ᵥ EuclideanSpace.equiv (Fin n) ℝ (ctrlTrajectory x αStar t)) := fun t ht ↦ by
    rw [htraj t ht]
    change EuclideanSpace.equiv (Fin n) ℝ (-(ϱ • (Real.exp (-ϱ * t) • x))) =
      -((ϱ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        EuclideanSpace.equiv (Fin n) ℝ (Real.exp (-ϱ * t) • x))
    rw [map_neg, map_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hint_eq : (∫ s in Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖αStar s‖ ^ 2 +
      (c / 2 : ℝ) * ‖ctrlTrajectory x αStar s‖ ^ 2) * Real.exp (-lam * s)) =
      (ϱ / 2) * ‖x‖ ^ 2 := by
    have hcongr : EqOn (fun s ↦ ((1 / 2 : ℝ) * ‖αStar s‖ ^ 2 +
          (c / 2 : ℝ) * ‖ctrlTrajectory x αStar s‖ ^ 2) * Real.exp (-lam * s))
        (fun s ↦ ((1 / 2 : ℝ) * (ϱ ^ 2 + c) * ‖x‖ ^ 2) *
          Real.exp (-(lam + 2 * ϱ) * s)) (Ioi 0) := fun s hs ↦ by
      have hynorm : ‖ctrlTrajectory x αStar s‖ ^ 2 * Real.exp (-lam * s) =
          ‖x‖ ^ 2 * Real.exp (-(lam + 2 * ϱ) * s) := by
        rw [htraj s hs.out.le, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
          ← Real.exp_nat_mul]
        linear_combination ‖x‖ ^ 2 * hexp_comb s
      linear_combination (1 / 2 : ℝ) * hα_norm_sq s + (c / 2 : ℝ) * hynorm
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      setIntegral_Ioi_exp_neg_mul hrate_pos 0, mul_zero, Real.exp_zero,
      show ϱ ^ 2 + c = ϱ * (lam + 2 * ϱ) by linarith [hϱ_eq]]
    field_simp [hrate_pos.ne']
  have hrc_eq : riccatiCost lam c ({0} : Set (EuclideanSpace ℝ (Fin n))) x αStar =
      (ϱ / 2) * ‖x‖ ^ 2 := by
    rw [riccatiCost_apply]; simpa only [Metric.infDist_singleton, dist_zero_right] using hint_eq
  have huv_eq : unboundedRiccatiValueFun lam c ({0} : Set (EuclideanSpace ℝ (Fin n))) x =
      (ϱ / 2) * ‖x‖ ^ 2 := by
    rw [unboundedRiccatiValueFun_eq hlam hc (singleton_nonempty 0) isCompact_singleton x,
      Metric.infDist_singleton, dist_zero_right, riccatiCoeff_eq_rate_div_two]
  exact ⟨hα_unb, htraj, hfb, hint_eq, hrc_eq.trans huv_eq.symm, huv_eq⟩

end LQR

/-! ### 2. Private Riccati Sandwich and Quasi-Optimal Grönwall Bridge -/

section PrivateBridge

private lemma exists_last_le_of_continuousOn {a b c : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a ≤ c) (hb : c < g b) :
    ∃ t ∈ Icc a b, g t = c ∧ ∀ s ∈ Ioc t b, c < g s := by
  let S : Set ℝ := Icc a b ∩ {s | g s ≤ c}
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  let t : ℝ := sSup S
  have ht_mem : t ∈ S := hS_comp.sSup_mem ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hout : ∀ s ∈ Ioc t b, c < g s := fun s hs ↦ by
    by_contra hle
    exact hs.1.not_ge
      (le_csSup hS_comp.bddAbove ⟨⟨ht_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.1 hle⟩)
  have htb : t < b := lt_of_le_of_ne ht_mem.1.2 fun h ↦ hb.not_ge (h ▸ ht_mem.2)
  refine ⟨t, ht_mem.1, le_antisymm ht_mem.2 ?_, hout⟩
  by_contra hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((hg t ht_mem.1).eventually (Iio_mem_nhds (not_le.1 hlt))))
  set s₁ := min (t + δ / 2) b
  have hs₁_gt : t < s₁ := lt_min (by linarith) htb
  have hs₁_dist : dist s₁ t < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs₁_gt)]; linarith [min_le_left (t + δ / 2) b]
  exact (hball hs₁_dist ⟨ht_mem.1.1.trans hs₁_gt.le, min_le_right _ _⟩).not_gt
    (hout s₁ ⟨hs₁_gt, min_le_right _ _⟩)

private lemma feedback_riccati_ctrl_props {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO_ne : O.Nonempty) (hO_comp : IsCompact O)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ O, dist ξ z = Metric.infDist ξ O ∧
      let γ := fun t ↦ (-riccatiRate lam c * Real.exp (-riccatiRate lam c * t)) • (ξ - z)
      IsUnboundedCtrl lam γ ∧
      (∀ t ≥ 0, ctrlTrajectory ξ γ t = z + Real.exp (-riccatiRate lam c * t) • (ξ - z)) ∧
      (∀ t ≥ 0, ‖γ t‖ ≤ riccatiRate lam c * Metric.infDist ξ O) ∧
      riccatiCost lam c O ξ γ ≤ riccatiCoeff lam c * Metric.infDist ξ O ^ 2 := by
  obtain ⟨z, hzO, hz_min⟩ := hO_comp.exists_isMinOn hO_ne
    (by fun_prop : Continuous fun w ↦ dist ξ w).continuousOn
  have hdist : dist ξ z = Metric.infDist ξ O := le_antisymm
    ((Metric.le_infDist hO_ne).2 fun w hw ↦ hz_min hw) (Metric.infDist_le_dist_of_mem hzO)
  refine ⟨z, hzO, hdist, ?_⟩
  set p := riccatiRate lam c; have hp_pos : 0 < p := riccatiRate_pos hc
  have hp_eq : p ^ 2 + lam * p - c = 0 := riccatiRate_sq_add_mul_sub hc.le
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (-p * Real.exp (-p * t)) • (ξ - z)
  have hγ_cont : Continuous γ := by fun_prop
  have hrate_pos : 0 < lam + 2 * p := by linarith
  have hexp_comb (s : ℝ) : Real.exp ((2 : ℕ) * (-p * s)) * Real.exp (-lam * s) =
      Real.exp (-(lam + 2 * p) * s) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  have hγ_norm_sq (t : ℝ) : ‖γ t‖ ^ 2 * Real.exp (-lam * t) =
      (p ^ 2 * ‖ξ - z‖ ^ 2) * Real.exp (-(lam + 2 * p) * t) := by
    simp only [γ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, ← Real.exp_nat_mul]
    linear_combination (p ^ 2 * ‖ξ - z‖ ^ 2) * hexp_comb t
  have hγ_unb : IsUnboundedCtrl lam γ := isUnboundedCtrl_iff.2 ⟨hγ_cont.measurable,
    Integrable.congr ((exp_neg_integrableOn_Ioi 0 hrate_pos).const_mul (p ^ 2 * ‖ξ - z‖ ^ 2))
      (.of_forall fun t ↦ by simp only [hγ_norm_sq t])⟩
  have htraj : ∀ t ≥ 0, ctrlTrajectory ξ γ t = z + Real.exp (-p * t) • (ξ - z) := fun t _ ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ Real.exp (-p * r) • (ξ - z)) (γ s) s := fun s _ ↦ by
      convert (((hasDerivAt_id' s).const_mul (-p)).exp).smul_const (ξ - z) using 1
      simp only [γ]; congr 1; ring
    rw [ctrlTrajectory_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hγ_cont.intervalIntegrable 0 t), neg_mul, mul_zero, Real.exp_zero, one_smul]; abel
  have hγ_bd : ∀ t ≥ 0, ‖γ t‖ ≤ p * Metric.infDist ξ O := fun t ht ↦ by
    simp only [γ, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp_pos,
      abs_of_pos (Real.exp_pos _), ← dist_eq_norm, hdist]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.2 (by nlinarith)) hp_pos.le) Metric.infDist_nonneg).trans_eq (by ring)
  have hcost : riccatiCost lam c O ξ γ ≤ riccatiCoeff lam c * Metric.infDist ξ O ^ 2 := by
    rw [riccatiCost_apply]
    have hmono := setIntegral_mono_on (hγ_unb.riccatiCost_integrableOn hlam c O ξ)
      ((exp_neg_integrableOn_Ioi 0 hrate_pos).const_mul
        ((1 / 2 : ℝ) * (p ^ 2 + c) * ‖ξ - z‖ ^ 2)) measurableSet_Ioi fun s hs ↦ by
        have hd_le : Metric.infDist (ctrlTrajectory ξ γ s) O ≤ Real.exp (-p * s) * ‖ξ - z‖ := by
          refine (Metric.infDist_le_dist_of_mem hzO).trans ?_
          rw [htraj s hs.out.le, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        have hd_sq : Metric.infDist (ctrlTrajectory ξ γ s) O ^ 2 * Real.exp (-lam * s) ≤
            ‖ξ - z‖ ^ 2 * Real.exp (-(lam + 2 * p) * s) := by
          have h1 := pow_le_pow_left₀ Metric.infDist_nonneg hd_le 2
          rw [mul_pow, ← Real.exp_nat_mul] at h1; nlinarith [Real.exp_pos (-lam * s), hexp_comb s]
        linear_combination (1 / 2 : ℝ) * (hγ_norm_sq s).le + (c / 2 : ℝ) * hd_sq
    rw [integral_const_mul, setIntegral_Ioi_exp_neg_mul hrate_pos 0, mul_zero,
      Real.exp_zero] at hmono
    refine hmono.trans_eq ?_
    rw [← dist_eq_norm, hdist, riccatiCoeff_eq_rate_div_two,
      show p ^ 2 + c = p * (lam + 2 * p) by linarith [hp_eq]]
    field_simp [hrate_pos.ne']; dsimp [p]; ring
  exact ⟨hγ_unb, htraj, hγ_bd, hcost⟩

private lemma riccatiCost_piecewise {lam c T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (O : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hα₁ : IsUnboundedCtrl lam α₁)
    (hα₂ : IsUnboundedCtrl lam α₂) :
    riccatiCost lam c O x (fun s ↦ if s < T then α₁ s else α₂ (s - T)) =
      (∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α₁ s‖ ^ 2 +
        (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α₁ s) O ^ 2) * Real.exp (-lam * s)) +
      Real.exp (-lam * T) * riccatiCost lam c O (ctrlTrajectory x α₁ T) α₂ := by
  let β : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s < T then α₁ s else α₂ (s - T)
  have hβ : IsUnboundedCtrl lam β := hα₁.piecewise hα₂ hT
  have hI := hβ.riccatiCost_integrableOn hlam c O x
  rw [riccatiCost_apply, ← intervalIntegral.integral_interval_add_Ioi hI
    (hI.mono_set (Ioi_subset_Ioi hT))]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne T] with s hsT hsIoc
    have hlt : s < T := lt_of_le_of_ne (uIoc_of_le hT ▸ hsIoc).2 hsT
    have htr := hα₁.ctrlTrajectory_piecewise_left x
      (uIoc_of_le hT ▸ hsIoc).1.le (uIoc_of_le hT ▸ hsIoc).2 (α₂ := α₂)
    change _ = _ at htr; simp only [β, hlt, ↓reduceIte, htr]
  · have htr := (measurePreserving_add_right volume T).setIntegral_preimage_emb
      (measurableEmbedding_addRight T) (fun s ↦ ((1 / 2 : ℝ) * ‖β s‖ ^ 2 +
        (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x β s) O ^ 2) * Real.exp (-lam * s)) (Ioi T)
    rw [show (fun s ↦ s + T) ⁻¹' Ioi T = Ioi 0 by ext s; simp [mem_Ioi]] at htr
    rw [← htr, riccatiCost_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hshift : ctrlTrajectory x β (s + T) = ctrlTrajectory (ctrlTrajectory x α₁ T) α₂ s := by
      rw [← hβ.ctrlTrajectory_shift x hT hs.out.le, hα₁.ctrlTrajectory_piecewise_left x hT le_rfl]
      simp only [ctrlTrajectory_apply]; congr 1
      refine intervalIntegral.integral_congr_ae ?_; filter_upwards with r hr
      simp only [β, not_lt.2 (by linarith [(uIoc_of_le hs.out.le ▸ hr).1] : T ≤ r + T),
        ↓reduceIte, add_sub_cancel_right]
    simp only [β, not_lt.2 (by linarith [hs.out] : T ≤ s + T), ↓reduceIte, add_sub_cancel_right,
      hshift, show -lam * (s + T) = -lam * T + -lam * s by ring, Real.exp_add]; ring

private lemma shiftedValueFun_le_riccatiCoeff_mul_infDist_sq {lam M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hcomp : IsCompact (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ_r : Metric.infDist ξ (globalMinimizers f) ≤ r)
    (hξ_M : riccatiRate lam c₂ * Metric.infDist ξ (globalMinimizers f) ≤ M) :
    shiftedValueFun lam M f ξ ≤
      riccatiCoeff lam c₂ * Metric.infDist ξ (globalMinimizers f) ^ 2 := by
  obtain ⟨_, hc₁_pos, hc₁_le_c₂, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨z, hzO, hdist, hβ_unb, htraj, hβ_bd, hcost⟩ :=
    feedback_riccati_ctrl_props hlam hc₂_pos (hasMinimizer_iff.1 hmin) hcomp ξ
  let β : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (-riccatiRate lam c₂ * Real.exp (-riccatiRate lam c₂ * t)) • (ξ - z)
  have hβ_adm : IsAdmissibleCtrl M β :=
    isAdmissibleCtrl_iff.2 ⟨hβ_unb.measurable, fun t ht ↦ (hβ_bd t ht).trans hξ_M⟩
  have hv_le := valueFun_le_costFunctional hlam hf.shiftedObj (x := ξ) hβ_adm
  rw [← shiftedValueFun_def] at hv_le
  have hcost_le : costFunctional lam (shiftedObj f) ξ β ≤
      riccatiCost lam c₂ (globalMinimizers f) ξ β := by
    rw [costFunctional_apply, riccatiCost_apply]
    refine setIntegral_mono_on (hβ_adm.costFunctional_integrableOn hlam hf.shiftedObj ξ)
      (hβ_unb.riccatiCost_integrableOn hlam c₂ (globalMinimizers f) ξ) measurableSet_Ioi
      fun s hs ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hinf_le : Metric.infDist (ctrlTrajectory ξ β s) (globalMinimizers f) ≤ r := by
      refine (Metric.infDist_le_dist_of_mem hzO).trans ?_
      rw [htraj s hs.out.le, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm, hdist]
      have hexp1 : Real.exp (-riccatiRate lam c₂ * s) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hs.out, riccatiRate_pos (lam := lam) hc₂_pos])
      exact (mul_le_of_le_one_left Metric.infDist_nonneg hexp1).trans hξ_r
    rw [shiftedObj_apply]; linarith [(hQG_bd _ hinf_le).2]
  exact (hv_le.trans hcost_le).trans hcost

private lemma riccatiCoeff_mul_infDist_sq_le_shiftedValueFun {lam M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hlam_c₁ : lam ≤ √c₁ / 4) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ_r4 : Metric.infDist ξ (globalMinimizers f) ≤ r / 4) :
    riccatiCoeff lam c₁ * Metric.infDist ξ (globalMinimizers f) ^ 2 ≤
      shiftedValueFun lam M f ξ := by
  obtain ⟨hr_pos, hc₁_pos, _, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  let O := globalMinimizers f; rw [shiftedValueFun_def]
  refine le_valueFun_of_forall hM fun β hβ ↦ ?_
  by_cases hall : ∀ s ≥ 0, Metric.infDist (ctrlTrajectory ξ β s) O ≤ r
  · have hrc := riccatiCoeff_mul_infDist_sq_le_riccatiValueFun hM hlam hc₁_pos O ξ
    have hbdd : BddBelow {v | ∃ α, IsAdmissibleCtrl M α ∧ v = riccatiCost lam c₁ O ξ α} :=
      ⟨0, by
        rintro _ ⟨_, _, hv⟩
        rw [hv, riccatiCost_apply]
        exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
          mul_nonneg (by positivity) (Real.exp_pos _).le⟩
    have hcost_le : riccatiCost lam c₁ O ξ β ≤ costFunctional lam (shiftedObj f) ξ β := by
      rw [riccatiCost_apply, costFunctional_apply]
      refine setIntegral_mono_on
        ((hβ.isUnboundedCtrl hlam).riccatiCost_integrableOn hlam c₁ O ξ)
        (hβ.costFunctional_integrableOn hlam hf.shiftedObj ξ) measurableSet_Ioi
        fun s hs ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [shiftedObj_apply]; linarith [(hQG_bd _ (hall s hs.out.le)).1]
    have h_inf : riccatiValueFun lam M c₁ O ξ ≤ riccatiCost lam c₁ O ξ β := by
      rw [riccatiValueFun_def]
      exact csInf_le hbdd ⟨β, hβ, rfl⟩
    exact hrc.trans (h_inf.trans hcost_le)
  · push Not at hall; obtain ⟨s₁, hs₁_nn, hs₁_gt⟩ := hall
    let g : ℝ → ℝ := fun s ↦ Metric.infDist (ctrlTrajectory ξ β s) O
    have hg_cont : ContinuousOn g (Ici 0) :=
      (Metric.continuous_infDist_pt O).comp_continuousOn (ctrlTrajectory_continuousOn ξ hβ)
    have hg0 : g 0 ≤ r / 4 := by simpa [g, O, ctrlTrajectory_zero] using hξ_r4
    have hrev_cont : ContinuousOn (fun u ↦ -g (s₁ - u)) (Icc 0 s₁) :=
      (hg_cont.comp (continuousOn_const.sub continuousOn_id)
        fun u (hu : u ∈ Icc 0 s₁) ↦ show 0 ≤ s₁ - u from sub_nonneg.2 hu.2).neg
    obtain ⟨u₀, hu₀_mem, hu₀_eq, hu₀_out⟩ := exists_last_le_of_continuousOn
      (g := fun u ↦ -g (s₁ - u)) (c := -r) hs₁_nn hrev_cont
      (by rw [sub_zero]; linarith [show r < g s₁ from hs₁_gt]) (by rw [sub_self]; linarith)
    set T := s₁ - u₀; have hT_nn : 0 ≤ T := sub_nonneg.2 hu₀_mem.2
    have hgT : g T = r := by change -g T = -r at hu₀_eq; linarith
    have hg_le_r : ∀ s ∈ Icc 0 T, g s ≤ r := fun s hs ↦ hs.2.eq_or_lt.elim (fun h ↦ h ▸ hgT.le)
      fun hlt ↦ by
        have hout := hu₀_out (s₁ - s) ⟨by dsimp [T] at hlt; linarith, by linarith [hs.1]⟩
        change -r < -g (s₁ - (s₁ - s)) at hout; rw [sub_sub_cancel] at hout; linarith
    obtain ⟨s₀, hs₀_mem, hs₀_eq, hs₀_out⟩ := exists_last_le_of_continuousOn (c := r / 4) hT_nn
      (hg_cont.mono fun _ hs ↦ hs.1) hg0 (by linarith)
    have hsp := costFunctional_split hlam hT_nn hf.shiftedObj ξ hβ
    have htail_nn : 0 ≤ Real.exp (-lam * T) *
        costFunctional lam (shiftedObj f) (ctrlTrajectory ξ β T) (fun s ↦ β (s + T)) :=
      mul_nonneg (Real.exp_pos _).le
        (by simpa [zero_div] using le_costFunctional hlam hf.shiftedObj _ (hβ.shift hT_nn))
    let F : ℝ → ℝ := fun s ↦ ((1 / 2 : ℝ) * ‖β s‖ ^ 2 +
      shiftedObj f (ctrlTrajectory ξ β s)) * Real.exp (-lam * s)
    have hF_int : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable F volume a b := fun a b ha hab ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        ((hβ.costFunctional_integrableOn hlam hf.shiftedObj ξ).mono_set
          fun _ hs ↦ ha.trans_lt hs.1)
    have hsplit_0T : (∫ s in (0 : ℝ)..T, F s) = (∫ s in (0 : ℝ)..s₀, F s) + ∫ s in s₀..T, F s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_int 0 s₀ le_rfl hs₀_mem.1) (hF_int s₀ T hs₀_mem.1 hs₀_mem.2)).symm
    have hhead : riccatiCoeff lam c₁ * Metric.infDist ξ O ^ 2 -
        (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) ≤ ∫ s in (0 : ℝ)..s₀, F s := by
      obtain ⟨z₀, _, _, hγ_unb, _, _, hγ_cost⟩ := feedback_riccati_ctrl_props hlam hc₁_pos
        (hasMinimizer_iff.1 hmin) hcomp (ctrlTrajectory ξ β s₀)
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
        (-riccatiRate lam c₁ * Real.exp (-riccatiRate lam c₁ * t)) • (ctrlTrajectory ξ β s₀ - z₀)
      have hlb := riccatiCoeff_mul_infDist_sq_le_unboundedRiccatiValueFun hlam hc₁_pos O ξ
      have hbdd_unb :
          BddBelow {v | ∃ α, IsUnboundedCtrl lam α ∧ v = riccatiCost lam c₁ O ξ α} :=
        ⟨0, by
          rintro _ ⟨_, _, hv⟩
          rw [hv, riccatiCost_apply]
          exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
            mul_nonneg (by positivity) (Real.exp_pos _).le⟩
      have hcost_tilde : riccatiCoeff lam c₁ * Metric.infDist ξ O ^ 2 ≤
          riccatiCost lam c₁ O ξ (fun s ↦ if s < s₀ then β s else γ (s - s₀)) :=
        hlb.trans (by
          rw [unboundedRiccatiValueFun_def]
          exact csInf_le hbdd_unb ⟨_, (hβ.isUnboundedCtrl hlam).piecewise hγ_unb hs₀_mem.1, rfl⟩)
      rw [riccatiCost_piecewise hlam hs₀_mem.1 O ξ (hβ.isUnboundedCtrl hlam) hγ_unb] at hcost_tilde
      have hR_int : IntervalIntegrable (fun s ↦ ((1 / 2 : ℝ) * ‖β s‖ ^ 2 +
          (c₁ / 2 : ℝ) * Metric.infDist (ctrlTrajectory ξ β s) O ^ 2) * Real.exp (-lam * s))
          volume 0 s₀ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀_mem.1).2
        (((hβ.isUnboundedCtrl hlam).riccatiCost_integrableOn hlam c₁ O ξ).mono_set
          Ioc_subset_Ioi_self)
      have hmono := intervalIntegral.integral_mono_on hs₀_mem.1 hR_int
        (hF_int 0 s₀ le_rfl hs₀_mem.1) fun s hs ↦ mul_le_mul_of_nonneg_right (by
          rw [shiftedObj_apply]; linarith [(hQG_bd _ (hg_le_r s ⟨hs.1, hs.2.trans hs₀_mem.2⟩)).1])
          (Real.exp_pos _).le
      have hC₁_le : riccatiCoeff lam c₁ ≤ √c₁ / 2 := by
        rw [riccatiCoeff_eq_rate_div_two]; linarith [riccatiRate_le_sqrt hlam.le hc₁_pos.le]
      have hγ_tail_bd : riccatiCost lam c₁ O (ctrlTrajectory ξ β s₀) γ ≤ (√c₁ / 32) * r ^ 2 := by
        have h1 : riccatiCoeff lam c₁ * Metric.infDist (ctrlTrajectory ξ β s₀) O ^ 2 =
            riccatiCoeff lam c₁ * (r / 4) ^ 2 := by
          rw [show Metric.infDist (ctrlTrajectory ξ β s₀) O = r / 4 from hs₀_eq]
        nlinarith [hγ_cost, mul_le_mul_of_nonneg_right hC₁_le (by positivity : 0 ≤ (r / 4) ^ 2)]
      linarith [mul_le_mul_of_nonneg_left hγ_tail_bd (Real.exp_pos (-lam * s₀)).le]
    have htail_seg : (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) ≤ ∫ s in s₀..T, F s := by
      have hexp_half : ∀ s, s₀ ≤ s → s ≤ s₀ + 1 / (2 * lam) →
          (1 / 2 : ℝ) * Real.exp (-lam * s₀) ≤ Real.exp (-lam * s) := fun s hs1 hs2 ↦ by
        have h1 : 1 - lam * (s - s₀) ≤ Real.exp (-lam * (s - s₀)) := by
          linarith [Real.add_one_le_exp (-lam * (s - s₀))]
        have h2 : lam * (s - s₀) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (by linarith : s - s₀ ≤ 1 / (2 * lam)) hlam.le).trans_eq
            (by field_simp)
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-lam * (s - s₀)) := by linarith
        exact (mul_le_mul_of_nonneg_right hhalf (Real.exp_pos (-lam * s₀)).le).trans_eq
          (by rw [← Real.exp_add, show -lam * (s - s₀) + -lam * s₀ = -lam * s by ring])
      have hf_ge_on : ∀ s ∈ Icc s₀ T,
          (c₁ / 32) * r ^ 2 ≤ shiftedObj f (ctrlTrajectory ξ β s) := fun s hs ↦ by
        have hgs_ge : r / 4 ≤ g s :=
          hs.1.eq_or_lt.elim (fun h ↦ h ▸ hs₀_eq.symm.le) fun h ↦ (hs₀_out s ⟨h, hs.2⟩).le
        have hqg := (hQG_bd _ (hg_le_r s ⟨hs₀_mem.1.trans hs.1, hs.2⟩)).1
        rw [shiftedObj_apply]; nlinarith [sq_le_sq' (by linarith) hgs_ge]
      by_cases hshort : T ≤ s₀ + 1 / (2 * lam)
      · have hmono := intervalIntegral.integral_mono_on hs₀_mem.2
          ((hβ.intervalIntegrable hs₀_mem.1 hT_nn).norm.const_mul
            ((√c₁ / 8) * r * Real.exp (-lam * s₀)))
          (hF_int s₀ T hs₀_mem.1 hs₀_mem.2) fun s hs ↦ by
            have hf_s := hf_ge_on s hs; have hcsq : √c₁ ^ 2 = c₁ := Real.sq_sqrt hc₁_pos.le
            have hsum : (√c₁ / 4) * r * ‖β s‖ ≤
                (1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory ξ β s) := by
              nlinarith [sq_nonneg (‖β s‖ - (√c₁ / 4) * r)]
            have hprod := mul_le_mul hsum (hexp_half s hs.1 (hs.2.trans hshort))
              (by positivity) (add_nonneg (by positivity) (hf.shiftedObj.le_apply _))
            dsimp only [F]; linarith
        rw [intervalIntegral.integral_const_mul] at hmono
        have hdisp : 3 * r / 4 ≤ ∫ s in s₀..T, ‖β s‖ := by
          have heq_sub : ctrlTrajectory ξ β T - ctrlTrajectory ξ β s₀ = ∫ s in s₀..T, β s := by
            simp only [ctrlTrajectory_apply, add_sub_add_left_eq_sub]
            exact intervalIntegral.integral_interval_sub_left
              (hβ.intervalIntegrable le_rfl hT_nn) (hβ.intervalIntegrable le_rfl hs₀_mem.1)
          have htri : g T - g s₀ ≤ ‖ctrlTrajectory ξ β T - ctrlTrajectory ξ β s₀‖ := by
            have h1 := Metric.infDist_le_infDist_add_dist (x := ctrlTrajectory ξ β T)
              (y := ctrlTrajectory ξ β s₀) (s := O)
            rw [dist_eq_norm] at h1; linarith
          have hni :=
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := β) hs₀_mem.2
          rw [← heq_sub] at hni; linarith [hgT, hs₀_eq]
        nlinarith [mul_le_mul_of_nonneg_left hdisp
          (by positivity : 0 ≤ (√c₁ / 8) * r * Real.exp (-lam * s₀)),
          show 0 ≤ √c₁ * r ^ 2 * Real.exp (-lam * s₀) by positivity]
      · set τ₁ := s₀ + 1 / (2 * lam); have hτ₁_lt : τ₁ < T := not_le.1 hshort
        have hs₀_τ₁ : s₀ ≤ τ₁ := by dsimp [τ₁]; linarith [show 0 < 1 / (2 * lam) by positivity]
        have hsub_int : (∫ s in s₀..τ₁, F s) ≤ ∫ s in s₀..T, F s := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hF_int s₀ τ₁ hs₀_mem.1 hs₀_τ₁) (hF_int τ₁ T (hs₀_mem.1.trans hs₀_τ₁) hτ₁_lt.le)]
          have htail_pos : 0 ≤ ∫ s in τ₁..T, F s :=
            intervalIntegral.integral_nonneg hτ₁_lt.le fun s _ ↦
              mul_nonneg (add_nonneg (by positivity) (hf.shiftedObj.le_apply _))
                (Real.exp_pos _).le
          linarith
        have hmono := intervalIntegral.integral_mono_ae_restrict hs₀_τ₁
          (intervalIntegrable_const (c := (c₁ / 64) * r ^ 2 * Real.exp (-lam * s₀)))
          (hF_int s₀ τ₁ hs₀_mem.1 hs₀_τ₁) (by
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hsum : (c₁ / 32) * r ^ 2 ≤ (1 / 2 : ℝ) * ‖β s‖ ^ 2 +
                shiftedObj f (ctrlTrajectory ξ β s) := by
              linarith [hf_ge_on s ⟨hs.1.le, hs.2.trans hτ₁_lt.le⟩, sq_nonneg ‖β s‖]
            have hprod := mul_le_mul hsum (hexp_half s hs.1.le hs.2) (by positivity)
              (add_nonneg (by positivity) (hf.shiftedObj.le_apply _))
            dsimp only [F]; linarith)
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show τ₁ - s₀ = 1 / (2 * lam) by dsimp [τ₁]; ring] at hmono
        have hcsq : √c₁ * √c₁ = c₁ := Real.mul_self_sqrt hc₁_pos.le
        have h1 : √c₁ / 32 ≤ c₁ / (128 * lam) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hlam_c₁ (Real.sqrt_nonneg c₁)]
        have h2 := mul_le_mul_of_nonneg_right h1
          (by positivity : 0 ≤ r ^ 2 * Real.exp (-lam * s₀))
        have halg : (c₁ / (128 * lam)) * (r ^ 2 * Real.exp (-lam * s₀)) =
            (1 / (2 * lam)) * ((c₁ / 64) * r ^ 2 * Real.exp (-lam * s₀)) := by
          field_simp [hlam.ne']; ring
        linarith
    linarith

private lemma ae_eta_le_eLpNorm_toReal {η : ℝ → ℝ}
    (hη : MemLp η ⊤ (volume.restrict (Ici 0))) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      η t ≤ (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal := by
  have hlt := hη.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hη.aestronglyMeasurable] at hlt ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := η) (μ := volume.restrict (Ici 0))] with t ht
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1
    ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      (by simpa [Real.eNorm_eq_ofReal_abs] using ht))

private lemma intervalIntegrable_eta_of_isQuasiOptCtrl {lam M ε₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ}
    (hq : IsQuasiOptCtrl lam M f x α η ε₀) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable η volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hsub : Ioc a b ⊆ Ici 0 := fun _ hs ↦ ha.trans hs.1.le
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hq.eta_memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl))
    (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal ?_
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (ae_eta_le_eLpNorm_toReal hq.eta_memLp),
    ae_restrict_mem measurableSet_Ioc] with s hs_le hs_mem
  rwa [Real.norm_of_nonneg (hq.eta_nonneg (ha.trans hs_mem.1.le))]

private lemma shiftedCostFunctional_eq_tailExpIntegral {lam M : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α) {s : ℝ} (hs : 0 ≤ s) :
    shiftedCostFunctional lam f (ctrlTrajectory x α s) (fun r ↦ α (r + s)) =
      tailExpIntegral lam
        (fun r ↦ (1 / 2 : ℝ) * ‖α r‖ ^ 2 + shiftedObj f (ctrlTrajectory x α r)) s := by
  rw [← tailExpIntegral_shift, tailExpIntegral_def, shiftedCostFunctional_def,
    costFunctional_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [sub_zero]; rw [ctrlTrajectory_shift x hα hs hr.out.le, add_comm r s]

private lemma shiftedCostFunctional_le_of_isQuasiOptCtrl {lam M fLow fHigh ε₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ → ℝ} (hlam : 0 < lam)
    (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hq : IsQuasiOptCtrl lam M f x α η ε₀)
    {t : ℝ} (ht : 0 ≤ t) :
    shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
      (1 + (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal) *
        shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀ := by
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  have hM := hq.admissible.nonneg_bound
  let φ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ‖α r‖ ^ 2 + shiftedObj f (ctrlTrajectory x α r)
  have hφ_int := hq.admissible.costFunctional_integrableOn hlam hf.shiftedObj x
  have hL_eq : EqOn (fun u ↦ shiftedCostFunctional lam f (ctrlTrajectory x α u)
      (fun r ↦ α (r + u))) (tailExpIntegral lam φ) (Ici 0) :=
    fun _ hu ↦ shiftedCostFunctional_eq_tailExpIntegral x hq.admissible hu
  have hpt : ∀ᵐ s ∂volume.restrict (Ici 0),
      tailExpIntegral lam φ s ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α s) + ε₀ := by
    filter_upwards [hq.ae_cost_le, ae_eta_le_eLpNorm_toReal hq.eta_memLp,
      ae_restrict_mem measurableSet_Ici] with s hqs hηs hs0
    rw [← hL_eq hs0]; nlinarith [shiftedValueFun_nonneg hlam hM hf (ctrlTrajectory x α s)]
  have hfreq : ∀ k : ℕ, ∃ s ∈ Ioo t (t + 1 / ((k : ℝ) + 1)),
      tailExpIntegral lam φ s ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α s) + ε₀ := by
    intro k; rw [ae_iff] at hpt; by_contra hnot
    have hvol : (0 : ℝ≥0∞) < volume.restrict (Ici 0) (Ioo t (t + 1 / ((k : ℝ) + 1))) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (fun _ (h : _ ∈ Ioo t _) ↦ ht.trans h.1.le), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact hvol.ne' (measure_mono_null (s := Ioo t (t + 1 / ((k : ℝ) + 1)))
      (t := {s | ¬ tailExpIntegral lam φ s ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α s) + ε₀})
      (fun s hs hle ↦ hnot ⟨s, hs, hle⟩) hpt)
  choose s hs_mem hs_ineq using hfreq
  have hs_within : Tendsto s atTop (𝓝[Ici 0] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (.of_forall fun k ↦ ht.trans (hs_mem k).1.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun k ↦ (hs_mem k).1.le) (.of_forall fun k ↦ (hs_mem k).2.le)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hR_cont : ContinuousOn (fun u ↦
      (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α u) + ε₀) (Ici 0) := by
    simp_rw [shiftedValueFun_def]
    exact (continuousOn_const.mul ((continuous_valueFun hlam hM hf.shiftedObj).comp_continuousOn
      (ctrlTrajectory_continuousOn x hq.admissible))).add continuousOn_const
  have hlim := le_of_tendsto_of_tendsto (((tailExpIntegral_continuousOn hφ_int) t ht).tendsto.comp
    hs_within) ((hR_cont t ht).tendsto.comp hs_within) (.of_forall hs_ineq)
  rwa [← hL_eq ht] at hlim

private lemma quasiOpt_rate_pos {lam K C_eta : ℝ} (hlam : 0 < lam) (hlamK : lam < K)
    (hη_lt : C_eta < 1 - lam / K) :
    0 < (1 - C_eta) * K - lam := by
  have hK : 0 < K := hlam.trans hlamK
  have hmul : (1 - (1 - lam / K)) * K < (1 - C_eta) * K :=
    mul_lt_mul_of_pos_right (by linarith) hK
  have hcancel : (1 - (1 - lam / K)) * K = lam := by field_simp [hK.ne']; ring
  linarith

private lemma tailExpIntegral_le_exp_tail_of_tube
    {lam M fLow fHigh r c₁ c₂ ε₀ τ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ → ℝ}
    (hlam : 0 < lam) (hM : 0 < M) (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hcomp : IsCompact (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α η ε₀) (hτ : 0 < τ) (htube : ∀ t ≥ τ,
      Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ min (r / 4) (M / √c₂))
    (hlam_c₁ : lam ≤ √c₁ / 4) (hlam_K : lam < c₁ / (2 * riccatiCoeff lam c₂))
    (hη_lt : (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal <
      1 - lam / (c₁ / (2 * riccatiCoeff lam c₂))) :
    let C₁ := riccatiCoeff lam c₁
    let C₂ := riccatiCoeff lam c₂
    let K := c₁ / (2 * C₂)
    let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
    let δ := (1 - C_eta) * K - lam
    0 < δ ∧
    ∀ t ≥ τ,
      C₁ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
        shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        C₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        (1 + C_eta) * Real.exp (-δ * (t - τ)) *
          shiftedValueFun lam M f (ctrlTrajectory x α τ) +
          ε₀ * (Real.exp (-δ * (t - τ)) + K * δ⁻¹) := by
  obtain ⟨_, hc₁_pos, hc₁_le_c₂, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  set C₁ := riccatiCoeff lam c₁; set C₂ := riccatiCoeff lam c₂
  set K := c₁ / (2 * C₂); set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  set δ := (1 - C_eta) * K - lam
  have hC₂_pos : 0 < C₂ := riccatiCoeff_pos hc₂_pos
  have hK_pos : 0 < K := div_pos hc₁_pos (by positivity)
  have hδ : 0 < δ := quasiOpt_rate_pos hlam hlam_K hη_lt
  have hsand : ∀ t ≥ τ,
      C₁ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
        shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        C₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 := fun t ht ↦ by
    have hd_min := htube t ht
    have hd_M : riccatiRate lam c₂ *
        Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ M :=
      (mul_le_mul (riccatiRate_le_sqrt hlam.le hc₂_pos.le) (hd_min.trans (min_le_right _ _))
        Metric.infDist_nonneg (Real.sqrt_nonneg _)).trans_eq
        (mul_div_cancel₀ M (Real.sqrt_pos.2 hc₂_pos).ne')
    exact ⟨riccatiCoeff_mul_infDist_sq_le_shiftedValueFun hlam hM.le hf hmin hcomp hQG
      hlam_c₁ (hd_min.trans (min_le_left _ _)),
      shiftedValueFun_le_riccatiCoeff_mul_infDist_sq hlam hf hmin hcomp hQG
        (by linarith [hd_min.trans (min_le_left _ _)]) hd_M⟩
  refine ⟨hδ, fun t ht ↦ ⟨(hsand t ht).1, (hsand t ht).2, ?_⟩⟩
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)
  have hφ_int := hq.admissible.costFunctional_integrableOn hlam hf.shiftedObj x
  have htail_eq : ∀ s ≥ 0, shiftedCostFunctional lam f (ctrlTrajectory x α s)
      (fun r ↦ α (r + s)) = tailExpIntegral lam φ s :=
    fun _ hs ↦ shiftedCostFunctional_eq_tailExpIntegral x hq.admissible hs
  have hu_le_tail : ∀ s ≥ 0,
      shiftedValueFun lam M f (ctrlTrajectory x α s) ≤ tailExpIntegral lam φ s := fun s hs ↦ by
    rw [← htail_eq s hs, shiftedValueFun_def, shiftedCostFunctional_def]
    exact valueFun_le_costFunctional hlam hf.shiftedObj (hq.admissible.shift hs)
  have hJ_τ : tailExpIntegral lam φ τ ≤
      (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α τ) + ε₀ := by
    rw [← htail_eq τ hτ.le]; exact shiftedCostFunctional_le_of_isQuasiOptCtrl hlam hf hq hτ.le
  have hinit_nn : 0 ≤ (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α τ) + ε₀ :=
    add_nonneg (mul_nonneg (by positivity) (shiftedValueFun_nonneg hlam hM.le hf _))
      hq.eps0_nonneg
  have hc_int : IntervalIntegrable (fun s ↦ (1 - η s) * K - lam) volume τ t :=
    ((intervalIntegrable_const.sub (intervalIntegrable_eta_of_isQuasiOptCtrl hq hτ.le ht)).mul_const
      K).sub intervalIntegrable_const
  have hsub : Ioc τ t ⊆ Ici 0 := fun _ hs ↦ hτ.le.trans hs.1.le
  have hδc : ∀ᵐ s ∂volume.restrict (Ioc τ t), δ ≤ (1 - η s) * K - lam := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (ae_eta_le_eLpNorm_toReal hq.eta_memLp)] with s hs_le
    dsimp only [δ]; nlinarith [mul_le_mul_of_nonneg_right hs_le hK_pos.le]
  have hderiv_le : ∀ᵐ s ∂volume.restrict (Ioc τ t),
      deriv (tailExpIntegral lam φ) s ≤
        -((1 - η s) * K - lam) * tailExpIntegral lam φ s + K * ε₀ := by
    filter_upwards [tailExpIntegral_ae_hasDerivAt_Ioc hφ_int hτ.le,
      ae_mono (Measure.restrict_mono hsub le_rfl) hq.ae_cost_le,
      ae_restrict_mem measurableSet_Ioc] with s hds hqs hs_mem
    have hs_ge_τ : τ ≤ s := hs_mem.1.le; have hs0 : 0 ≤ s := hτ.le.trans hs_ge_τ
    have hds' : HasDerivAt (tailExpIntegral lam φ)
        (lam * tailExpIntegral lam φ s - φ s) s := hds
    rw [htail_eq s hs0] at hqs; rw [hds'.deriv]
    set J_s := tailExpIntegral lam φ s; set u_s := shiftedValueFun lam M f (ctrlTrajectory x α s)
    have hηJ := mul_le_mul_of_nonneg_left (hu_le_tail s hs0) (hq.eta_nonneg hs0)
    have hKJ := mul_le_mul_of_nonneg_left (by linarith : J_s ≤ u_s + η s * J_s + ε₀) hK_pos.le
    have hd_r : Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f) ≤ r :=
      (htube s hs_ge_τ).trans ((min_le_left _ _).trans (by linarith))
    have hpl : K * u_s ≤ φ s := by
      have hf_ge : (c₁ / 2) * Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f) ^ 2 ≤
          shiftedObj f (ctrlTrajectory x α s) := by rw [shiftedObj_apply]; exact (hQG_bd _ hd_r).1
      have halg : K * (C₂ * Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f) ^ 2) =
          (c₁ / 2) * Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f) ^ 2 := by
        dsimp only [K]; field_simp [hC₂_pos.ne']
      have hKu := mul_le_mul_of_nonneg_left (hsand s hs_ge_τ).2 hK_pos.le
      simp only [φ]; linarith [sq_nonneg ‖α s‖]
    linarith
  exact (hu_le_tail t (hτ.le.trans ht)).trans
    (le_exp_neg_mul_add_mul_eps_of_ae_deriv_le ht hδ hK_pos.le hq.eps0_nonneg hinit_nn hJ_τ
      (tailExpIntegral_absolutelyContinuousOnInterval_Icc hφ_int hτ.le ht)
      hc_int hδc hderiv_le t ⟨ht, le_rfl⟩)

end PrivateBridge

/-! ### 3. Exponential Convergence of Quasi-Optimal Trajectories -/

section TrajectoryConvergence

private lemma trajectory_conv_core
    {M fLow fHigh r c₁ c₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∃ ε_max > 0,
      (∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
        lam ≤ √c₁ / 4 ∧ lam < c₁ / (2 * riccatiCoeff lam c₂)) ∧
      ∀ {lam ε₀ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ},
        0 < lam → lam ≤ lam₀ → IsQuasiOptCtrl lam M f x α η ε₀ →
        (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal <
          1 - lam / (c₁ / (2 * riccatiCoeff lam c₂)) →
        ε₀ ≤ ε_max →
        ∃ τ > 0,
          (∀ t ≥ τ, Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
            min (r / 4) (M / (2 * √c₂))) ∧
          ∀ t ≥ τ,
            let C₁ := riccatiCoeff lam c₁
            let C₂ := riccatiCoeff lam c₂
            let K := c₁ / (2 * C₂)
            let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
            let δ := (1 - C_eta) * K - lam
            0 < δ ∧
            C₁ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
              shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
            shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
              C₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ∧
            shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
              (1 + C_eta) * Real.exp (-δ * (t - τ)) *
                shiftedValueFun lam M f (ctrlTrajectory x α τ) +
                ε₀ * (Real.exp (-δ * (t - τ)) + K * δ⁻¹) := by
  obtain ⟨_, hc₁_pos, hc₁_le_c₂, _⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  set r' : ℝ := min (r / 4) (M / (2 * √c₂))
  obtain ⟨lam₁, hlam₁_pos, ε_max, hε_pos, hstab⟩ :=
    practical_stability_of_isQuasiOptCtrl hf hmin hgap hM x
      (lt_min (by positivity) (by positivity) : 0 < r') zero_le_one
  set lam₀ : ℝ := min lam₁ (min (√c₁ / 4) (c₁ / (2 * √c₂)))
  have hlam_props : ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
      lam ≤ √c₁ / 4 ∧ lam < c₁ / (2 * riccatiCoeff lam c₂) := fun {lam} hlam hlam_le ↦ by
    refine ⟨hlam_le.trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have h2C₂_le : 2 * riccatiCoeff lam c₂ ≤ √c₂ := by
      rw [riccatiCoeff_eq_rate_div_two]; linarith [riccatiRate_le_sqrt hlam.le hc₂_pos.le]
    have h1 : lam ≤ c₁ / (2 * √c₂) := hlam_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : c₁ / (2 * √c₂) < c₁ / √c₂ := div_lt_div_of_pos_left hc₁_pos
      (Real.sqrt_pos.2 hc₂_pos) (by linarith [Real.sqrt_pos.2 hc₂_pos])
    exact (h1.trans_lt h2).trans_le (div_le_div_of_nonneg_left hc₁_pos.le
      (mul_pos two_pos (riccatiCoeff_pos hc₂_pos)) h2C₂_le)
  refine ⟨lam₀, lt_min hlam₁_pos (lt_min (by positivity) (by positivity)),
    ε_max, hε_pos, @hlam_props,
    fun {lam ε₀ α η} hlam hlam_le hq hη_lt hε_le ↦ ?_⟩
  obtain ⟨hlam_c₁, hlam_K⟩ := hlam_props hlam hlam_le
  have hK_pos : 0 < c₁ / (2 * riccatiCoeff lam c₂) := hlam.trans hlam_K
  have hη_le_one : (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal ≤ 1 := by
    have hpos : 0 < lam / (c₁ / (2 * riccatiCoeff lam c₂)) := div_pos hlam hK_pos
    linarith
  obtain ⟨τ, hτ_pos, hτ⟩ := hstab hlam (hlam_le.trans (min_le_left _ _)) hq hη_le_one hε_le
  have htube : ∀ t ≥ τ,
      Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ min (r / 4) (M / √c₂) :=
    fun t ht ↦ (hτ t ht).trans (min_le_min le_rfl (div_le_div_of_nonneg_left hM.le
      (Real.sqrt_pos.2 hc₂_pos) (by linarith [Real.sqrt_pos.2 hc₂_pos])))
  obtain ⟨hδ, hbound⟩ := tailExpIntegral_le_exp_tail_of_tube hlam hM hf hmin hcomp hQG hq hτ_pos
    htube hlam_c₁ hlam_K hη_lt
  exact ⟨τ, hτ_pos, hτ, fun t ht ↦ ⟨hδ, hbound t ht⟩⟩

private lemma conv_bounds_of_core_tube {M r c₁ c₂ lam ε₀ τ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ}
    (hQG : HasQuadGrowth f r c₁ c₂)
    (htube : ∀ t ≥ τ, Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
      min (r / 4) (M / (2 * √c₂)))
    (hcore : ∀ t ≥ τ,
      let C₁ := riccatiCoeff lam c₁
      let C₂ := riccatiCoeff lam c₂
      let K := c₁ / (2 * C₂)
      let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
      let δ := (1 - C_eta) * K - lam
      0 < δ ∧
      C₁ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
        shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        C₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        (1 + C_eta) * Real.exp (-δ * (t - τ)) *
          shiftedValueFun lam M f (ctrlTrajectory x α τ) +
          ε₀ * (Real.exp (-δ * (t - τ)) + K * δ⁻¹)) :
    ∀ t ≥ τ,
      let C₁ := riccatiCoeff lam c₁
      let C₂ := riccatiCoeff lam c₂
      let K := c₁ / (2 * C₂)
      let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
      let a := C₂ * (1 + C_eta) / C₁
      let δ := (1 - C_eta) * K - lam
      let O_err := (ε₀ / C₁) * (K * δ⁻¹ + Real.exp (-δ * (t - τ)))
      0 < δ ∧
      Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
        a * Real.exp (-δ * (t - τ)) *
          Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 + O_err ∧
      f (ctrlTrajectory x α t) - globalMinVal f ≤
        (c₂ * a / c₁) * Real.exp (-δ * (t - τ)) *
          (f (ctrlTrajectory x α τ) - globalMinVal f) + (c₂ / 2) * O_err := by
  obtain ⟨hr_pos, hc₁_pos, hc₁_le_c₂, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  have hτ_r : Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ≤ r :=
    (htube τ le_rfl).trans ((min_le_left _ _).trans (by linarith))
  intro t ht
  set C₁ := riccatiCoeff lam c₁; set C₂ := riccatiCoeff lam c₂; set K := c₁ / (2 * C₂)
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  set a := C₂ * (1 + C_eta) / C₁; set δ := (1 - C_eta) * K - lam
  set O_err := (ε₀ / C₁) * (K * δ⁻¹ + Real.exp (-δ * (t - τ)))
  have hC₁_pos : 0 < C₁ := riccatiCoeff_pos hc₁_pos
  obtain ⟨hδ, hc₁_t, _, hbd_t⟩ := hcore t ht
  obtain ⟨_, _, hc₂_τ, _⟩ := hcore τ le_rfl
  have hC₁d : C₁ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
      C₂ * (1 + C_eta) * Real.exp (-δ * (t - τ)) *
        Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 +
        ε₀ * (K * δ⁻¹ + Real.exp (-δ * (t - τ))) := by
    have hmul_τ := mul_le_mul_of_nonneg_left hc₂_τ
      (by positivity : 0 ≤ (1 + C_eta) * Real.exp (-δ * (t - τ)))
    linarith
  have hd_bd : Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
      a * Real.exp (-δ * (t - τ)) *
        Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 + O_err := by
    have hdiv := div_le_div_of_nonneg_right hC₁d hC₁_pos.le
    rw [mul_div_cancel_left₀ _ hC₁_pos.ne'] at hdiv
    exact hdiv.trans_eq (by dsimp only [a, O_err]; ring)
  have ht_r : Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ r :=
    (htube t ht).trans ((min_le_left _ _).trans (by linarith))
  have hobj_bd : f (ctrlTrajectory x α t) - globalMinVal f ≤
      (c₂ * a / c₁) * Real.exp (-δ * (t - τ)) * (f (ctrlTrajectory x α τ) - globalMinVal f) +
        (c₂ / 2) * O_err := by
    have h1 := (hQG_bd _ ht_r).2.trans
      (mul_le_mul_of_nonneg_left hd_bd (by positivity : 0 ≤ c₂ / 2))
    have halg : (c₂ / 2) * (a * Real.exp (-δ * (t - τ)) *
          Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 + O_err) =
        (c₂ * a / c₁) * Real.exp (-δ * (t - τ)) *
          ((c₁ / 2) * Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) +
          (c₂ / 2) * O_err := by field_simp [hc₁_pos.ne']
    have h2 : (c₂ * a / c₁) * Real.exp (-δ * (t - τ)) *
          ((c₁ / 2) * Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) ≤
        (c₂ * a / c₁) * Real.exp (-δ * (t - τ)) * (f (ctrlTrajectory x α τ) - globalMinVal f) :=
      mul_le_mul_of_nonneg_left (hQG_bd _ hτ_r).1 (mul_nonneg (div_nonneg (mul_nonneg hc₂_pos.le
        (div_nonneg (mul_nonneg (riccatiCoeff_pos hc₂_pos).le (by positivity)) hC₁_pos.le))
        hc₁_pos.le) (Real.exp_pos _).le)
    linarith
  exact ⟨hδ, hd_bd, hobj_bd⟩

/-- **Theorem 4.5 (`\label{thm: conv of traj}`, `main.tex:1302-1384`) — general repaired form**:
along a quasi-optimal trajectory (`IsQuasiOptCtrl lam M f x α η ε₀`) with `0 < lam ≤ lam₀`,
`‖η‖_{L^∞} < 1 - lam / K`, and `ε₀ ≤ ε_max`, there exists `τ > 0` such that
both `dist(y(t), M)²` and `f(y(t)) - globalMinVal f` decay exponentially at rate
`δ = (1 - ‖η‖_{L^∞}) * K - lam > 0` up to `(ε₀ / C₁) * (K * δ⁻¹ + exp(-δ (t - τ)))`. -/
theorem trajectory_conv_of_isQuasiOptCtrl
    {M fLow fHigh r c₁ c₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∃ ε_max > 0,
      ∀ {lam ε₀ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ},
        0 < lam → lam ≤ lam₀ → IsQuasiOptCtrl lam M f x α η ε₀ →
        (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal <
          1 - lam / (c₁ / (2 * riccatiCoeff lam c₂)) →
        ε₀ ≤ ε_max →
        ∃ τ > 0, ∀ t ≥ τ,
          let C₁ := riccatiCoeff lam c₁
          let C₂ := riccatiCoeff lam c₂
          let K := c₁ / (2 * C₂)
          let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
          let a := C₂ * (1 + C_eta) / C₁
          let δ := (1 - C_eta) * K - lam
          let O_err := (ε₀ / C₁) * (K * δ⁻¹ + Real.exp (-δ * (t - τ)))
          0 < δ ∧
          Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
            a * Real.exp (-δ * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 + O_err ∧
          f (ctrlTrajectory x α t) - globalMinVal f ≤
            (c₂ * a / c₁) * Real.exp (-δ * (t - τ)) *
              (f (ctrlTrajectory x α τ) - globalMinVal f) + (c₂ / 2) * O_err := by
  obtain ⟨lam₀, hlam₀, ε_max, hε, _, hcore⟩ :=
    trajectory_conv_core hf hmin hgap hcomp hQG hM x
  refine ⟨lam₀, hlam₀, ε_max, hε, fun hlam hlam_le hq hη_lt hε_le ↦ ?_⟩
  obtain ⟨τ, hτ_pos, htube, hτ⟩ := hcore hlam hlam_le hq hη_lt hε_le
  exact ⟨τ, hτ_pos, conv_bounds_of_core_tube hQG htube hτ⟩

/-- **Theorem 4.5 with the paper's exact residual**: whenever
`‖η‖_{L^∞} * K + lam ≤ 1` (`K ≤ δ + 1`, so `K * δ⁻¹ ≤ 1 + δ⁻¹`), any error term bounded by
`(ε₀ / C₁) * (K * δ⁻¹ + exp(-δ (t - τ)))` is bounded by
`(ε₀ / C₁) * (1 + δ⁻¹ + (2 + ‖η‖_{L^∞}) * exp(-δ (t - τ)))` (`main.tex:1325`). -/
theorem trajectory_conv_of_isQuasiOptCtrl_paper_residual
    {M fLow fHigh r c₁ c₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∃ ε_max > 0,
      ∀ {lam ε₀ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ},
        0 < lam → lam ≤ lam₀ → IsQuasiOptCtrl lam M f x α η ε₀ →
        (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal <
          1 - lam / (c₁ / (2 * riccatiCoeff lam c₂)) →
        (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal *
          (c₁ / (2 * riccatiCoeff lam c₂)) + lam ≤ 1 →
        ε₀ ≤ ε_max →
        ∃ τ > 0, ∀ t ≥ τ,
          let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
          let δ := (1 - C_eta) * (c₁ / (2 * riccatiCoeff lam c₂)) - lam
          let a := riccatiCoeff lam c₂ * (1 + C_eta) / riccatiCoeff lam c₁
          let O_pap := (ε₀ / riccatiCoeff lam c₁) *
            (1 + δ⁻¹ + (2 + C_eta) * Real.exp (-δ * (t - τ)))
          0 < δ ∧
          Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
            a * Real.exp (-δ * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 + O_pap ∧
          f (ctrlTrajectory x α t) - globalMinVal f ≤
            (c₂ * a / c₁) * Real.exp (-δ * (t - τ)) *
              (f (ctrlTrajectory x α τ) - globalMinVal f) + (c₂ / 2) * O_pap := by
  obtain ⟨_, hc₁_pos, hc₁_le_c₂, _⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨lam₀, hlam₀, ε_max, hε, hmain⟩ :=
    trajectory_conv_of_isQuasiOptCtrl hf hmin hgap hcomp hQG hM x
  refine ⟨lam₀, hlam₀, ε_max, hε,
    fun {lam ε₀ α η} hlam hlam_le hq hη_lt hsmall hε_le ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hτ⟩ := hmain hlam hlam_le hq hη_lt hε_le
  refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
  obtain ⟨hδ, hd_bd, hobj_bd⟩ := hτ t ht
  set C₁ := riccatiCoeff lam c₁; set C₂ := riccatiCoeff lam c₂; set K := c₁ / (2 * C₂)
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal; set δ := (1 - C_eta) * K - lam
  have hC₁_pos : 0 < C₁ := riccatiCoeff_pos hc₁_pos
  have hK_le : K ≤ δ + 1 := by
    have : K - δ = C_eta * K + lam := by dsimp [δ]; ring
    linarith
  have hK_inv : K * δ⁻¹ ≤ 1 + δ⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hK_le (inv_nonneg.2 hδ.le)
    rwa [add_mul, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
  have hO_le : (ε₀ / C₁) * (K * δ⁻¹ + Real.exp (-δ * (t - τ))) ≤
      (ε₀ / C₁) * (1 + δ⁻¹ + (2 + C_eta) * Real.exp (-δ * (t - τ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hq.eps0_nonneg hC₁_pos.le)
    have hC_nn : 0 ≤ C_eta := ENNReal.toReal_nonneg
    nlinarith [Real.exp_pos (-δ * (t - τ))]
  have hc₂_nn : 0 ≤ c₂ / 2 := by positivity
  refine ⟨hδ, hd_bd.trans (by gcongr), hobj_bd.trans (by gcongr)⟩

/-- **Initial-state distance replacement (`main.tex:1386-1393`)**: when `r ≤ infDist x M`,
`infDist (y τ) M ≤ r ≤ infDist x M` holds at the stabilization time `τ`, so `infDist (y τ) M²`
in `trajectory_conv_of_isQuasiOptCtrl` can be bounded above by `infDist x M²`. -/
theorem trajectory_conv_of_isQuasiOptCtrl_init_dist
    {M fLow fHigh r c₁ c₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM : 0 < M) {x : EuclideanSpace ℝ (Fin n)}
    (hrx : r ≤ Metric.infDist x (globalMinimizers f)) :
    ∃ lam₀ > 0, ∃ ε_max > 0,
      ∀ {lam ε₀ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ},
        0 < lam → lam ≤ lam₀ → IsQuasiOptCtrl lam M f x α η ε₀ →
        (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal <
          1 - lam / (c₁ / (2 * riccatiCoeff lam c₂)) →
        ε₀ ≤ ε_max →
        ∃ τ > 0, ∀ t ≥ τ,
          let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
          let δ := (1 - C_eta) * (c₁ / (2 * riccatiCoeff lam c₂)) - lam
          0 < δ ∧
          Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ≤ r ∧
          Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
            (riccatiCoeff lam c₂ * (1 + C_eta) / riccatiCoeff lam c₁) *
              Real.exp (-δ * (t - τ)) * Metric.infDist x (globalMinimizers f) ^ 2 +
              (ε₀ / riccatiCoeff lam c₁) *
                ((c₁ / (2 * riccatiCoeff lam c₂)) * δ⁻¹ + Real.exp (-δ * (t - τ))) := by
  obtain ⟨_, hc₁_pos, hc₁_le_c₂, _⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨lam₀, hlam₀, ε_max, hε, _, hcore⟩ :=
    trajectory_conv_core hf hmin hgap hcomp hQG hM x
  refine ⟨lam₀, hlam₀, ε_max, hε,
    fun {lam ε₀ α η} hlam hlam_le hq hη_lt hε_le ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hτ_tube, hτ_core⟩ := hcore hlam hlam_le hq hη_lt hε_le
  have hτ := conv_bounds_of_core_tube hQG hτ_tube hτ_core
  have hd_τ_r : Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ≤ r :=
    (hτ_tube τ le_rfl).trans ((min_le_left _ _).trans (by linarith))
  have hd_τ_le_x : Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 ≤
      Metric.infDist x (globalMinimizers f) ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg (hd_τ_r.trans hrx) 2
  refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
  obtain ⟨hδ, hd_bd, _⟩ := hτ t ht
  have ha_nn : 0 ≤ riccatiCoeff lam c₂ * (1 + (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal) /
      riccatiCoeff lam c₁ :=
    div_nonneg (mul_nonneg (riccatiCoeff_pos hc₂_pos).le (by positivity))
      (riccatiCoeff_pos hc₁_pos).le
  exact ⟨hδ, hd_τ_r, hd_bd.trans (by gcongr)⟩

end TrajectoryConvergence

/-! ### 4. Optimal Velocity Convergence -/

section CorollaryOptVel

private lemma shiftedValueFun_eq_tailExpIntegral_opt {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) {s : ℝ} (hs : 0 ≤ s) :
    shiftedValueFun lam M f (ctrlTrajectory x α s) =
      tailExpIntegral lam
        (fun r ↦ (1 / 2 : ℝ) * ‖α r‖ ^ 2 + shiftedObj f (ctrlTrajectory x α r)) s := by
  rw [← shiftedCostFunctional_eq_tailExpIntegral x hopt.admissible hs,
    shiftedCostFunctional_eq_costFunctional_sub hlam hf _ (hopt.admissible.shift hs),
    shiftedValueFun_eq_valueFun_sub hlam hopt.admissible.nonneg_bound hf _,
    (hopt.shift hlam hf hs).cost_eq]

private lemma norm_sq_ctrl_le_of_hasDerivAt_tail {lam M fLow fHigh t : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalCtrl lam M f x α) (ht : 0 < t)
    (hy_der : HasDerivAt (ctrlTrajectory x α) (α t) t)
    (hJ_der : HasDerivAt
      (tailExpIntegral lam (fun r ↦ (1 / 2 : ℝ) * ‖α r‖ ^ 2 + shiftedObj f (ctrlTrajectory x α r)))
      (lam * tailExpIntegral lam
        (fun r ↦ (1 / 2 : ℝ) * ‖α r‖ ^ 2 + shiftedObj f (ctrlTrajectory x α r)) t -
        ((1 / 2 : ℝ) * ‖α t‖ ^ 2 + shiftedObj f (ctrlTrajectory x α t))) t) :
    ‖α t‖ ^ 2 ≤ 2 * (shiftedObj f (ctrlTrajectory x α t) -
      lam * shiftedValueFun lam M f (ctrlTrajectory x α t)) := by
  set y := ctrlTrajectory x α; set u := shiftedValueFun lam M f
  let φ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ‖α r‖ ^ 2 + shiftedObj f (y r)
  have hu_eq : ∀ s ≥ 0, u (y s) = tailExpIntegral lam φ s :=
    fun _ hs ↦ shiftedValueFun_eq_tailExpIntegral_opt hlam hf hopt hs
  have hu_der : HasDerivAt (fun s ↦ u (y s))
      (lam * u (y t) - (1 / 2 : ℝ) * ‖α t‖ ^ 2 - shiftedObj f (y t)) t := by
    convert hJ_der.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hu_eq s hs.out.le) using 1
    rw [hu_eq t ht.le]; ring
  set A := shiftedObj f (y t) - lam * u (y t)
  have hA_nn : 0 ≤ A := by
    have hmul := mul_le_mul_of_nonneg_left (shiftedValueFun_le_div hlam hM.le hf (y t)) hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at hmul
    dsimp only [A]; rw [shiftedObj_apply, ← hf.low_eq_globalMinVal]; linarith
  by_contra! hlt
  have hα_pos : 0 < ‖α t‖ := norm_pos_iff.2 fun h0 ↦ by simp [h0] at hlt; linarith
  set v := (2 * A / ‖α t‖ + ‖α t‖) / 2
  have hdiv_lt : 2 * A / ‖α t‖ < ‖α t‖ := (div_lt_iff₀ hα_pos).2 (by nlinarith)
  have hdiv_nn : 0 ≤ 2 * A / ‖α t‖ := by positivity
  have hv_pos : 0 < v := by dsimp [v]; linarith
  have hv_lt : v < ‖α t‖ := by dsimp [v]; linarith
  have hv_le_M : v ≤ M := hv_lt.le.trans (hopt.admissible.norm_le ht.le)
  have hv_prod : 2 * A < v * ‖α t‖ := by
    have h1 : 2 * A / ‖α t‖ < v := by dsimp [v]; linarith
    simpa [mul_comm] using (div_lt_iff₀ hα_pos).1 h1
  have hbound_eps : ∀ ε > 0, (1 / 2 : ℝ) * ‖α t‖ ^ 2 + A + lam * (‖α t‖ / v) * u (y t) ≤
      ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε) * (‖α t‖ / v) := fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hf.shiftedObj.continuous.continuousAt ε hε
    have hadd_nhds : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝 t) :=
      ((continuous_const.add continuous_id).tendsto' 0 t (add_zero t)).mono_left nhdsWithin_le_nhds
    have hadd_ne : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd_nhds
        (eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ne_of_gt (by linarith))
    have hsl_y : Tendsto (fun h : ℝ ↦ h⁻¹ • (y (t + h) - y t)) (𝓝[>] 0) (𝓝 (α t)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hy_der).comp hadd_ne).congr fun h ↦ by
        simp [slope_def_module]
    have hnorm_lim : Tendsto (fun h : ℝ ↦ ‖y (t + h) - y t‖ / h) (𝓝[>] 0) (𝓝 ‖α t‖) := by
      refine hsl_y.norm.congr' (eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), inv_mul_eq_div]
    have hτ_lim : Tendsto (fun h : ℝ ↦ (‖y (t + h) - y t‖ / v) / h) (𝓝[>] 0) (𝓝 (‖α t‖ / v)) :=
      (hnorm_lim.div_const v).congr fun h ↦ by ring
    have hτ_zero : Tendsto (fun h : ℝ ↦ ‖y (t + h) - y t‖ / v) (𝓝[>] 0) (𝓝 0) := by
      have hy_lim : Tendsto (fun h : ℝ ↦ y (t + h)) (𝓝[>] 0) (𝓝 (y t)) :=
        hy_der.continuousAt.tendsto.comp hadd_nhds
      have hsub : Tendsto (fun h : ℝ ↦ y (t + h) - y t) (𝓝[>] 0) (𝓝 0) := by
        simpa only [sub_self] using
          hy_lim.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ y t) (𝓝[>] 0) (𝓝 (y t)))
      simpa using hsub.norm.div_const v
    have hL_lim : Tendsto (fun h : ℝ ↦ (u (y t) - u (y (t + h))) / h +
        (lam * ((‖y (t + h) - y t‖ / v) / h) / (1 + lam * (‖y (t + h) - y t‖ / v))) *
          u (y (t + h))) (𝓝[>] 0)
        (𝓝 (-(lam * u (y t) - (1 / 2 : ℝ) * ‖α t‖ ^ 2 - shiftedObj f (y t)) +
          lam * (‖α t‖ / v) * u (y t))) := by
      have hsl_u : Tendsto (fun h : ℝ ↦ (u (y t) - u (y (t + h))) / h) (𝓝[>] 0)
          (𝓝 (-(lam * u (y t) - (1 / 2 : ℝ) * ‖α t‖ ^ 2 - shiftedObj f (y t)))) :=
        (((hasDerivAt_iff_tendsto_slope.1 hu_der).comp hadd_ne).neg).congr fun h ↦ by
          simp [slope_def_field]; ring
      have hden : Tendsto (fun h : ℝ ↦ 1 + lam * (‖y (t + h) - y t‖ / v)) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hτ_zero)
      simpa using hsl_u.add ((((tendsto_const_nhds.mul hτ_lim).div hden one_ne_zero).mul
        (hu_der.continuousAt.tendsto.comp hadd_nhds)))
    have hR_lim : Tendsto (fun h : ℝ ↦ ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε) *
        ((‖y (t + h) - y t‖ / v) / h)) (𝓝[>] 0)
        (𝓝 (((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε) * (‖α t‖ / v))) :=
      tendsto_const_nhds.mul hτ_lim
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (u (y t) - u (y (t + h))) / h +
          (lam * ((‖y (t + h) - y t‖ / v) / h) / (1 + lam * (‖y (t + h) - y t‖ / v))) *
            u (y (t + h)) ≤
          ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε) * ((‖y (t + h) - y t‖ / v) / h) := by
      filter_upwards [self_mem_nhdsWithin,
        hnorm_lim.eventually (Ioi_mem_nhds (by positivity : 0 < ‖α t‖)),
        (hy_der.continuousAt.tendsto.comp hadd_nhds).eventually (Metric.ball_mem_nhds (y t) hδ)]
        with h (hh : 0 < h) hnh hball_y
      set d_h := ‖y (t + h) - y t‖
      have hd_pos : 0 < d_h :=
        (div_pos_iff.1 (hnh : 0 < d_h / h)).elim (fun h1 ↦ h1.1) fun h1 ↦ absurd hh h1.2.not_gt
      set τ_h := d_h / v; have hτ_pos : 0 < τ_h := div_pos hd_pos hv_pos
      set w_h : EuclideanSpace ℝ (Fin n) := (v / d_h) • (y (t + h) - y t)
      have hw_norm : ‖w_h‖ = v := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hv_pos.le hd_pos.le),
          div_mul_cancel₀ _ hd_pos.ne']
      have hβ_adm : IsAdmissibleCtrl M (fun _ ↦ w_h) := IsAdmissibleCtrl.const (hw_norm ▸ hv_le_M)
      have hreach : ctrlTrajectory (y t) (fun _ ↦ w_h) τ_h = y (t + h) := by
        rw [ctrlTrajectory_const]; simp only [τ_h, w_h, smul_smul]
        rw [show d_h / v * (v / d_h) = 1 by field_simp, one_smul, add_sub_cancel]
      have hpw := costFunctional_piecewise hlam hτ_pos.le hf.shiftedObj (y t) hβ_adm
        (hopt.admissible.shift (by linarith : 0 ≤ t + h))
      rw [hreach] at hpw
      have htail : costFunctional lam (shiftedObj f) (y (t + h)) (fun s ↦ α (s + (t + h))) =
          u (y (t + h)) := by
        rw [← shiftedCostFunctional_def,
          shiftedCostFunctional_eq_costFunctional_sub hlam hf _
            (hopt.admissible.shift (by linarith)),
          (hopt.shift hlam hf (by linarith)).cost_eq,
          ← shiftedValueFun_eq_valueFun_sub hlam hM.le hf _]
      have hu_le := valueFun_le_costFunctional hlam hf.shiftedObj (x := y t)
        (hβ_adm.piecewise (hopt.admissible.shift (by linarith : 0 ≤ t + h)) (T := τ_h))
      rw [← shiftedValueFun_def, hpw, htail] at hu_le
      have hint_le : ∫ s in (0 : ℝ)..τ_h, ((1 / 2 : ℝ) * ‖w_h‖ ^ 2 +
          shiftedObj f (ctrlTrajectory (y t) (fun _ ↦ w_h) s)) * Real.exp (-lam * s) ≤
          ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε) * τ_h := by
        have hfn : Continuous fun s : ℝ ↦ ((1 / 2 : ℝ) * ‖w_h‖ ^ 2 +
            shiftedObj f (ctrlTrajectory (y t) (fun _ ↦ w_h) s)) * Real.exp (-lam * s) := by
          simp_rw [ctrlTrajectory_const]
          exact (continuous_const.add (hf.shiftedObj.continuous.comp (continuous_const.add
            (continuous_id.smul continuous_const)))).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := τ_h)
          ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε)
        simp only [sub_zero, smul_eq_mul, mul_comm τ_h _] at hconst; rw [← hconst]
        refine intervalIntegral.integral_mono_on hτ_pos.le (hfn.intervalIntegrable 0 τ_h)
          intervalIntegrable_const fun s hs ↦ ?_
        have hdist_s : dist (ctrlTrajectory (y t) (fun _ ↦ w_h) s) (y t) < δ := by
          rw [ctrlTrajectory_const, dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm,
            Real.norm_of_nonneg hs.1]
          exact ((mul_le_mul_of_nonneg_right hs.2 hv_pos.le).trans_eq
            (div_mul_cancel₀ _ hv_pos.ne')).trans_lt (by simpa [d_h, dist_eq_norm] using hball_y)
        have hf_s : shiftedObj f (ctrlTrajectory (y t) (fun _ ↦ w_h) s) ≤
            shiftedObj f (y t) + ε := by
          have := hball hdist_s; rw [Real.dist_eq] at this; linarith [(abs_lt.1 this).2]
        have h1 : 0 ≤ (1 / 2 : ℝ) * ‖w_h‖ ^ 2 +
            shiftedObj f (ctrlTrajectory (y t) (fun _ ↦ w_h) s) :=
          add_nonneg (by positivity) (hf.shiftedObj.le_apply _)
        have hexp1 : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
        rw [hw_norm] at h1 ⊢; nlinarith [Real.exp_pos (-lam * s)]
      have hexp_lb : lam * τ_h / (1 + lam * τ_h) ≤ 1 - Real.exp (-lam * τ_h) := by
        have hpos_den : 0 < 1 + lam * τ_h := by positivity
        have hexp_up : Real.exp (-lam * τ_h) ≤ (1 + lam * τ_h)⁻¹ := by
          rw [show -lam * τ_h = -(lam * τ_h) by ring, Real.exp_neg]
          exact inv_anti₀ hpos_den (by linarith [Real.add_one_le_exp (lam * τ_h)])
        have h1 : 1 - (1 + lam * τ_h)⁻¹ = lam * τ_h / (1 + lam * τ_h) := by field_simp; ring
        linarith
      have hstep : u (y t) - u (y (t + h)) +
          (lam * τ_h / (1 + lam * τ_h)) * u (y (t + h)) ≤
          ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε) * τ_h := by
        have hunn := shiftedValueFun_nonneg hlam hM.le hf (y (t + h))
        nlinarith [mul_le_mul_of_nonneg_right hexp_lb hunn]
      calc (u (y t) - u (y (t + h))) / h +
            (lam * (τ_h / h) / (1 + lam * τ_h)) * u (y (t + h))
          = (u (y t) - u (y (t + h)) + (lam * τ_h / (1 + lam * τ_h)) * u (y (t + h))) / h := by
            ring
        _ ≤ (((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε) * τ_h) / h :=
          div_le_div_of_nonneg_right hstep hh.le
        _ = ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + ε) * (τ_h / h) := by ring
    have hlim := le_of_tendsto_of_tendsto hL_lim hR_lim hev
    dsimp only [A]; linarith
  have hle0 : (1 / 2 : ℝ) * ‖α t‖ ^ 2 + A + lam * (‖α t‖ / v) * u (y t) ≤
      ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t)) * (‖α t‖ / v) := by
    by_contra hbad
    set g1 := (1 / 2 : ℝ) * ‖α t‖ ^ 2 + A + lam * (‖α t‖ / v) * u (y t)
    set g2 := ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t)) * (‖α t‖ / v)
    have hgap : 0 < g1 - g2 := sub_pos.2 (not_le.1 hbad)
    have hratio : 0 < ‖α t‖ / v := div_pos hα_pos hv_pos
    have hε_val := hbound_eps ((g1 - g2) / (2 * (‖α t‖ / v))) (by positivity)
    have halg : ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t) + (g1 - g2) / (2 * (‖α t‖ / v))) *
        (‖α t‖ / v) = g2 + (g1 - g2) / 2 := by dsimp only [g2]; field_simp [hratio.ne']
    linarith
  have hrearr : (v - ‖α t‖) * (2 * A - v * ‖α t‖) ≤ 0 := by
    have halg : (v - ‖α t‖) * (2 * A - v * ‖α t‖) =
        2 * v * (((1 / 2 : ℝ) * ‖α t‖ ^ 2 + A + lam * (‖α t‖ / v) * u (y t)) -
          ((1 / 2 : ℝ) * v ^ 2 + shiftedObj f (y t)) * (‖α t‖ / v)) := by
      dsimp only [A]; field_simp [hv_pos.ne']; ring
    rw [halg]; nlinarith
  nlinarith

/-- Tube-trapping plus optimal trajectory/value/velocity convergence:
exposes the practical-stability tube `infDist (y t) M ≤ min (r / 4) (M / (2 * √c₂))` alongside
all bounds of `corollary_conv_of_traj` for downstream semiconcavity and turnpike results. -/
theorem corollary_conv_of_traj_with_tube
    {M fLow fHigh r c₁ c₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0,
      (∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
        lam ≤ √c₁ / 4 ∧ lam < c₁ / (2 * riccatiCoeff lam c₂)) ∧
      ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
        0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
        ∃ τ > 0,
          (∀ t ≥ τ, Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
            min (r / 4) (M / (2 * √c₂))) ∧
          let C₁ := riccatiCoeff lam c₁
          let C₂ := riccatiCoeff lam c₂
          let δ := c₁ / (2 * C₂) - lam
          0 < δ ∧
          (∀ t ≥ τ,
            Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
              (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
                Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) ∧
          (∀ t ≥ τ,
            f (ctrlTrajectory x α t) - globalMinVal f ≤
              (c₂ * (C₂ / C₁) / c₁) * Real.exp (-δ * (t - τ)) *
                (f (ctrlTrajectory x α τ) - globalMinVal f)) ∧
          (∀ᵐ t ∂volume.restrict (Ici τ),
            ‖α t‖ ^ 2 ≤
              c₂ * (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
                Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) := by
  obtain ⟨hr_pos, hc₁_pos, hc₁_le_c₂, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨lam₀, hlam₀, _, hε, hlam_props, hcore⟩ :=
    trajectory_conv_core hf hmin hgap hcomp hQG hM x
  refine ⟨lam₀, hlam₀, @hlam_props, fun {lam α} hlam hlam_le hopt ↦ ?_⟩
  obtain ⟨_, hlam_K⟩ := hlam_props hlam hlam_le
  have hK_pos : 0 < c₁ / (2 * riccatiCoeff lam c₂) := hlam.trans hlam_K
  have hη_lt : (eLpNorm (0 : ℝ → ℝ) ⊤ (volume.restrict (Ici 0))).toReal <
      1 - lam / (c₁ / (2 * riccatiCoeff lam c₂)) := by
    simpa using sub_pos.2 ((div_lt_one hK_pos).2 hlam_K)
  obtain ⟨τ, hτ_pos, htube, hτ_core⟩ :=
    hcore hlam hlam_le (hopt.isQuasiOptCtrl hlam hf) hη_lt hε.le
  have hτ := conv_bounds_of_core_tube hQG htube hτ_core
  have hδ : 0 < c₁ / (2 * riccatiCoeff lam c₂) - lam := by
    have := (hτ τ le_rfl).1; simpa using this
  have hd_bd : ∀ t ≥ τ, Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
      (riccatiCoeff lam c₂ / riccatiCoeff lam c₁) *
        Real.exp (-(c₁ / (2 * riccatiCoeff lam c₂) - lam) * (t - τ)) *
        Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 := fun t ht ↦ by
    have h := (hτ t ht).2.1; simpa using h
  have hf_bd : ∀ t ≥ τ, f (ctrlTrajectory x α t) - globalMinVal f ≤
      (c₂ * (riccatiCoeff lam c₂ / riccatiCoeff lam c₁) / c₁) *
        Real.exp (-(c₁ / (2 * riccatiCoeff lam c₂) - lam) * (t - τ)) *
        (f (ctrlTrajectory x α τ) - globalMinVal f) := fun t ht ↦ by
    have h := (hτ t ht).2.2; simpa using h
  refine ⟨τ, hτ_pos, htube, hδ, hd_bd, hf_bd, ?_⟩
  have hy_der := ae_mono (Measure.restrict_mono (Ici_subset_Ici.2 hτ_pos.le) le_rfl)
    (ctrlTrajectory_ae_hasDerivAt x hopt.admissible)
  have hJ_der := ae_mono (Measure.restrict_mono (show Ici τ ⊆ Ioi 0 from fun _ ht ↦
      hτ_pos.trans_le ht) le_rfl)
    (tailExpIntegral_ae_hasDerivAt
      (hopt.admissible.costFunctional_integrableOn hlam hf.shiftedObj x))
  filter_upwards [hy_der, hJ_der, ae_restrict_mem measurableSet_Ici] with t hyt hJt ht_mem
  have ht_pos : 0 < t := hτ_pos.trans_le ht_mem
  have hvel := norm_sq_ctrl_le_of_hasDerivAt_tail hlam hM hf hopt ht_pos hyt hJt
  have hu_nn := shiftedValueFun_nonneg hlam hM.le hf (ctrlTrajectory x α t)
  have ht_r : Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ r :=
    (htube t ht_mem).trans ((min_le_left _ _).trans (by linarith))
  have hf_le : shiftedObj f (ctrlTrajectory x α t) ≤
      (c₂ / 2) * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 := by
    rw [shiftedObj_apply]; exact (hQG_bd _ ht_r).2
  have hsq_d : ‖α t‖ ^ 2 ≤ c₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 := by
    nlinarith
  exact (hsq_d.trans (mul_le_mul_of_nonneg_left (hd_bd t ht_mem) hc₂_pos.le)).trans_eq (by ring)

/-- **Corollary 4.6 (`\label{cor: conv of traj}`, `main.tex:1398-1428`)**:
for an optimal control-trajectory pair (`IsOptimalCtrl lam M f x α`) with arbitrary `M > 0`,
for `0 < lam ≤ lam₀` there exists `τ > 0` such that `infDist (y t) M ^ 2` and `f (y t) - f_min`
decay exponentially for all `t ≥ τ`, and
`‖α t‖ ^ 2 ≤ c₂ * (C₂ / C₁) * exp(-δ(t - τ)) * dist(y τ, M)²` holds for almost every `t ≥ τ`. -/
theorem corollary_conv_of_traj
    {M fLow fHigh r c₁ c₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      ∃ τ > 0,
        let C₁ := riccatiCoeff lam c₁
        let C₂ := riccatiCoeff lam c₂
        let δ := c₁ / (2 * C₂) - lam
        0 < δ ∧
        (∀ t ≥ τ,
          Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
            (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) ∧
        (∀ t ≥ τ,
          f (ctrlTrajectory x α t) - globalMinVal f ≤
            (c₂ * (C₂ / C₁) / c₁) * Real.exp (-δ * (t - τ)) *
              (f (ctrlTrajectory x α τ) - globalMinVal f)) ∧
        (∀ᵐ t ∂volume.restrict (Ici τ),
          ‖α t‖ ^ 2 ≤
            c₂ * (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) := by
  obtain ⟨lam₀, hlam₀, _, hcore⟩ := corollary_conv_of_traj_with_tube hf hmin hgap hcomp hQG hM x
  exact ⟨lam₀, hlam₀, fun hlam hlam_le hopt ↦
    let ⟨τ, hτ_pos, _, hδ, hd, hf_bd, hvel⟩ := hcore hlam hlam_le hopt
    ⟨τ, hτ_pos, hδ, hd, hf_bd, hvel⟩⟩

end CorollaryOptVel

end Papers.arxiv_2511_11122
end
