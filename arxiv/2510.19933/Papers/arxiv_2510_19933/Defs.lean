module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sultan AlRashed (Alrashed),
   Francesco Orabona, and Peter Richtárik, "Beyond the Ideal: Analyzing the Inexact Muon Update",
   arXiv:2510.19933 (v1), https://arxiv.org/abs/2510.19933.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions, Smooth Descent, and Stochastic Momentum Primitives

Shared definitions and foundational lemmas for exact and inexact Linear Minimization Oracles
(LMOs), dual-norm gradient Lipschitz smoothness, deterministic and momentum per-iteration descent
bounds, unbiased bounded-variance stochastic gradient oracles, and recursive momentum-error
unrolling under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.19933».isDualNormPair_add_le_left`,
  `Papers.«arxiv-2510.19933».isDualNormPair_add_le_right`,
  `Papers.«arxiv-2510.19933».isDualNormPair_sub_le_left`,
  `Papers.«arxiv-2510.19933».isDualNormPair_sub_le_right`,
  `Papers.«arxiv-2510.19933».isDualNormPair_sub_comm_right`,
  `Papers.«arxiv-2510.19933».isDualNormPair_abs_inner_le`,
  `Papers.«arxiv-2510.19933».isDualNormPair_eq_zero_iff_left`,
  `Papers.«arxiv-2510.19933».isDualNormPair_eq_zero_iff_right`: triangle inequalities, symmetric
  Cauchy–Schwarz, and definiteness for `TauCeti.IsDualNormPair`.
* `Papers.«arxiv-2510.19933».IsExactLMO`, `Papers.«arxiv-2510.19933».IsInexactLMO`,
  `Papers.«arxiv-2510.19933».isExactLMO_iff_inner_eq`,
  `Papers.«arxiv-2510.19933».exists_isExactLMO`,
  `Papers.«arxiv-2510.19933».IsInexactLMO.norm_le`,
  `Papers.«arxiv-2510.19933».IsInexactLMO.inner_le`: exact and additive-error inexact LMO models.
* `Papers.«arxiv-2510.19933».IsGradientLipschitz`,
  `Papers.«arxiv-2510.19933».IsGradientLipschitz.descent_le`,
  `Papers.«arxiv-2510.19933».IsGradientLipschitz.inexactStep_descent`,
  `Papers.«arxiv-2510.19933».IsGradientLipschitz.inexactMomentumStep_descent`,
  `Papers.«arxiv-2510.19933».IsGradientLipschitz.inexactMomentumStep_grad_norm_le`,
  `Papers.«arxiv-2510.19933».IsGradientLipschitz.inexactMomentumStep_grad_norm_sharp_le`:
  general-norm gradient Lipschitz smoothness and deterministic/momentum per-step descent bounds.
* `Papers.«arxiv-2510.19933».IsStochasticGradientOracle`,
  `Papers.«arxiv-2510.19933».IsStochasticGradientOracle.integral_dualNorm_sum_smul_le`,
  `Papers.«arxiv-2510.19933».momentum_error_unroll`: stochastic first-order oracle API,
  martingale-difference $L^2$-orthogonality bound in dual norm, and exact algebraic unrolling of
  the momentum deviation recursion.

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* `\eqref{eq:lmo_definition}` (lines 134–136): `IsExactLMO`, `isExactLMO_iff_inner_eq`,
  `exists_isExactLMO`.
* Assumption `\ref{assump:inexact_lmo_main}` / `\eqref{eq:inexact_assumption}` (lines 148–155):
  `IsInexactLMO`, `IsInexactLMO.norm_le`, `IsInexactLMO.inner_le`.
* Assumption `\ref{assump:smoothness}` (lines 169–176) and per-step descent (lines 448–487):
  `IsGradientLipschitz`, `IsGradientLipschitz.descent_le`,
  `IsGradientLipschitz.inexactStep_descent`.
* Assumption `\ref{assump:stochastic_oracle}` (lines 241–246) and Algorithm
  `\ref{alg:stochastic_inaxact_lmo}` (lines 249–262): `IsStochasticGradientOracle`,
  `IsStochasticGradientOracle.integral_dualNorm_sum_smul_le`, `momentum_error_unroll`.
* Lemma `\ref{lemma:inexact_descent_appendix}` (lines 652–717, 796–815, 1041–1049):
  `IsGradientLipschitz.inexactMomentumStep_descent`,
  `IsGradientLipschitz.inexactMomentumStep_grad_norm_le`,
  `IsGradientLipschitz.inexactMomentumStep_grad_norm_sharp_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Dual-norm triangle inequalities, Cauchy–Schwarz, and definiteness -/

section DualNormProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E → ℝ}

/-- Triangle inequality for the left norm of a dual-norm pair. -/
theorem isDualNormPair_add_le_left (hd : TauCeti.IsDualNormPair p q) (x y : E) :
    p (x + y) ≤ p x + p y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hle⟩ := hd.exists_dual_left (x + y) hε
  have hx : ⟪x, v⟫_ℝ ≤ p x :=
    (hd.inner_le x v).trans (mul_le_of_le_one_right (hd.nonneg_left x) hv)
  have hy : ⟪y, v⟫_ℝ ≤ p y :=
    (hd.inner_le y v).trans (mul_le_of_le_one_right (hd.nonneg_left y) hv)
  rw [inner_add_left] at hle
  linarith

/-- Triangle inequality for the right norm of a dual-norm pair. -/
theorem isDualNormPair_add_le_right (hd : TauCeti.IsDualNormPair p q) (u v : E) :
    q (u + v) ≤ q u + q v :=
  isDualNormPair_add_le_left hd.symm u v

/-- Subadditivity of subtraction for the left norm of a dual-norm pair. -/
theorem isDualNormPair_sub_le_left (hd : TauCeti.IsDualNormPair p q) (x y : E) :
    p (x - y) ≤ p x + p y := by
  rw [sub_eq_add_neg]
  exact (isDualNormPair_add_le_left hd x (-y)).trans_eq (by rw [hd.neg_left])

/-- Subadditivity of subtraction for the right norm of a dual-norm pair. -/
theorem isDualNormPair_sub_le_right (hd : TauCeti.IsDualNormPair p q) (u v : E) :
    q (u - v) ≤ q u + q v :=
  isDualNormPair_sub_le_left hd.symm u v

/-- Reverse triangle inequality `q u - q (u - v) ≤ q v` for the right norm of a dual-norm pair. -/
theorem isDualNormPair_reverse_triangle_right (hd : TauCeti.IsDualNormPair p q) (u v : E) :
    q u - q (u - v) ≤ q v := by
  have h := isDualNormPair_add_le_right hd v (u - v)
  rw [add_sub_cancel] at h
  linarith

/-- Symmetry `q (u - v) = q (v - u)` for the right norm of a dual-norm pair. -/
theorem isDualNormPair_sub_comm_right (hd : TauCeti.IsDualNormPair p q) (u v : E) :
    q (u - v) = q (v - u) := by
  rw [← neg_sub, hd.neg_right]

/-- Symmetric Cauchy–Schwarz inequality `|⟪x, v⟫_ℝ| ≤ p x * q v` for a dual-norm pair. -/
theorem isDualNormPair_abs_inner_le (hd : TauCeti.IsDualNormPair p q) (x v : E) :
    |⟪x, v⟫_ℝ| ≤ p x * q v := by
  refine abs_le.2 ⟨?_, hd.inner_le x v⟩
  have hneg := hd.inner_le (-x) v
  rw [inner_neg_left, hd.neg_left] at hneg
  linarith

/-- Positive definiteness `p x = 0 ↔ x = 0` for the left norm of a dual-norm pair on any real
inner product space. -/
theorem isDualNormPair_eq_zero_iff_left (hd : TauCeti.IsDualNormPair p q) {x : E} :
    p x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hd.map_zero_left⟩
  have h := hd.inner_le x x
  rw [hx, zero_mul, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h (sq_nonneg ‖x‖)))

/-- Positive definiteness `q v = 0 ↔ v = 0` for the right norm of a dual-norm pair on any real
inner product space. -/
theorem isDualNormPair_eq_zero_iff_right (hd : TauCeti.IsDualNormPair p q) {v : E} :
    q v = 0 ↔ v = 0 :=
  isDualNormPair_eq_zero_iff_left hd.symm

/-- If `q v ≤ ρ * ‖v‖` for all `v`, then `q` is continuous with respect to the ambient Hilbert
topology. -/
theorem isDualNormPair_continuous_right_of_le_norm (hd : TauCeti.IsDualNormPair p q)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖) : Continuous q := by
  have hlip : LipschitzWith ⟨ρ, hρ⟩ q := by
    refine lipschitzWith_iff_dist_le_mul.2 fun u v ↦ ?_
    change |q u - q v| ≤ ρ * dist u v
    rw [abs_le]
    have h1 : q u - q v ≤ q (u - v) := by
      have h := isDualNormPair_add_le_right hd (u - v) v
      rw [sub_add_cancel] at h
      linarith
    have h2 : q v - q u ≤ q (u - v) := by
      have h := isDualNormPair_add_le_right hd (v - u) u
      rw [sub_add_cancel, isDualNormPair_sub_comm_right hd v u] at h
      linarith
    have h3 : q (u - v) ≤ ρ * dist u v := by
      rw [dist_eq_norm]
      exact hcompat (u - v)
    exact ⟨by linarith, by linarith⟩
  exact hlip.continuous

end DualNormProps

/-! ### Exact and inexact Linear Minimization Oracles -/

section LMO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `d` is an exact Linear Minimization Oracle (LMO) solution for `m` under norm `p` if `p d ≤ 1`
and `⟪m, d⟫_ℝ ≤ ⟪m, u⟫_ℝ` for all `u` with `p u ≤ 1`. -/
def IsExactLMO (p : E → ℝ) (m d : E) : Prop :=
  p d ≤ 1 ∧ ∀ u : E, p u ≤ 1 → ⟪m, d⟫_ℝ ≤ ⟪m, u⟫_ℝ

/-- Defining formula of `IsExactLMO`. -/
theorem isExactLMO_def (p : E → ℝ) (m d : E) :
    IsExactLMO p m d ↔ p d ≤ 1 ∧ ∀ u : E, p u ≤ 1 → ⟪m, d⟫_ℝ ≤ ⟪m, u⟫_ℝ :=
  Iff.rfl

/-- `simp`-normal unfolding of `IsExactLMO`. -/
@[simp, grind =]
theorem isExactLMO_iff {p : E → ℝ} {m d : E} :
    IsExactLMO p m d ↔ p d ≤ 1 ∧ ∀ u : E, p u ≤ 1 → ⟪m, d⟫_ℝ ≤ ⟪m, u⟫_ℝ :=
  Iff.rfl

/-- Dual-norm characterization of an exact LMO solution in any real inner product space:
`IsExactLMO p m d ↔ p d ≤ 1 ∧ ⟪m, d⟫_ℝ = -q m`. -/
theorem isExactLMO_iff_inner_eq {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q) {m d : E} :
    IsExactLMO p m d ↔ p d ≤ 1 ∧ ⟪m, d⟫_ℝ = -q m := by
  have hlower : ∀ u : E, p u ≤ 1 → -q m ≤ ⟪m, u⟫_ℝ := fun u hpu ↦ by
    have h1 := hd.inner_le u (-m)
    have hcomm : ⟪u, m⟫_ℝ = ⟪m, u⟫_ℝ := real_inner_comm m u
    rw [inner_neg_right, hcomm, hd.neg_right] at h1
    have h2 : p u * q m ≤ q m := mul_le_of_le_one_left (hd.nonneg_right m) hpu
    linarith
  refine ⟨fun ⟨hpd, hmin⟩ ↦ ⟨hpd, le_antisymm ?_ (hlower d hpd)⟩, fun ⟨hpd, heq⟩ ↦
    ⟨hpd, fun u hpu ↦ heq.symm ▸ hlower u hpu⟩⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hpu, hu⟩ := hd.exists_dual_right (-m) hε
  have hcomm : ⟪u, m⟫_ℝ = ⟪m, u⟫_ℝ := real_inner_comm m u
  rw [inner_neg_right, hcomm, hd.neg_right] at hu
  linarith [hmin u hpu]

/-- Existence of an exact LMO solution on any finite-dimensional real inner product space when `p`
is continuous. -/
theorem exists_isExactLMO [FiniteDimensional ℝ E] {p q : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hp_cont : Continuous p) (m : E) :
    ∃ d : E, IsExactLMO p m d := by
  let B : Set E := {u : E | p u ≤ 1}
  have hB_closed : IsClosed B := isClosed_Iic.preimage hp_cont
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ u ∈ B, ‖u‖ ≤ R := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact ⟨0, fun u _ ↦ by simp [Subsingleton.elim u 0]⟩
    · have hs_ne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
        (isCompact_sphere (0 : E) 1).exists_isMinOn hs_ne hp_cont.continuousOn
      have hx₀_ne : x₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨x₀, hx₀_mem⟩
      have hx₀_pos : 0 < p x₀ :=
        lt_of_le_of_ne (hd.nonneg_left x₀)
          (Ne.symm fun h ↦ hx₀_ne ((isDualNormPair_eq_zero_iff_left hd).1 h))
      refine ⟨(p x₀)⁻¹, fun u hu ↦ ?_⟩
      by_cases hu0 : u = 0
      · simp [hu0, inv_nonneg.2 hx₀_pos.le]
      · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
        have hv_mem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by simp [norm_smul, hu0]
        have hmin : p x₀ ≤ p (‖u‖⁻¹ • u) := hx₀_min hv_mem
        rw [hd.smul_left, abs_of_nonneg (inv_nonneg.2 hnorm_pos.le)] at hmin
        have hle_inv : p x₀ ≤ ‖u‖⁻¹ :=
          hmin.trans (mul_le_of_le_one_right (inv_nonneg.2 hnorm_pos.le) hu)
        exact (le_inv_comm₀ hx₀_pos hnorm_pos).1 hle_inv
  have hB_bdd : Bornology.IsBounded B :=
    (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, fun u hu ↦ by
      simpa [dist_zero_right] using hR u hu⟩
  have hB_compact : IsCompact B := Metric.isCompact_iff_isClosed_bounded.2 ⟨hB_closed, hB_bdd⟩
  have hB_ne : B.Nonempty := ⟨0, by simp [B, hd.map_zero_left]⟩
  have hinner_cont : Continuous (fun u : E ↦ ⟪m, u⟫_ℝ) := continuous_const.inner continuous_id
  obtain ⟨d, hd_mem, hd_min⟩ := hB_compact.exists_isMinOn hB_ne hinner_cont.continuousOn
  exact ⟨d, hd_mem, fun u hu ↦ hd_min hu⟩

/-- `dHat` is a `δ`-inexact Linear Minimization Oracle (LMO) solution for `m` under norm `p` if
`0 ≤ δ` and there exists an exact LMO solution `d` with `p (dHat - d) ≤ δ`. -/
def IsInexactLMO (p : E → ℝ) (m dHat : E) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∃ d : E, IsExactLMO p m d ∧ p (dHat - d) ≤ δ

/-- Defining formula of `IsInexactLMO`. -/
theorem isInexactLMO_def (p : E → ℝ) (m dHat : E) (δ : ℝ) :
    IsInexactLMO p m dHat δ ↔ 0 ≤ δ ∧ ∃ d : E, IsExactLMO p m d ∧ p (dHat - d) ≤ δ :=
  Iff.rfl

/-- `simp`-normal unfolding of `IsInexactLMO`. -/
@[simp, grind =]
theorem isInexactLMO_iff {p : E → ℝ} {m dHat : E} {δ : ℝ} :
    IsInexactLMO p m dHat δ ↔ 0 ≤ δ ∧ ∃ d : E, IsExactLMO p m d ∧ p (dHat - d) ≤ δ :=
  Iff.rfl

/-- Nonnegativity of the error parameter `δ` in `IsInexactLMO`. -/
theorem IsInexactLMO.nonneg {p : E → ℝ} {m dHat : E} {δ : ℝ}
    (h : IsInexactLMO p m dHat δ) : 0 ≤ δ :=
  h.1

/-- Every exact LMO solution is a `0`-inexact LMO solution. -/
theorem IsExactLMO.isInexactLMO_zero {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q)
    {m d : E} (h : IsExactLMO p m d) : IsInexactLMO p m d 0 :=
  ⟨le_rfl, d, h, by rw [sub_self, hd.map_zero_left]⟩

/-- Monotonicity of `IsInexactLMO` in the error tolerance `δ`. -/
theorem IsInexactLMO.mono {p : E → ℝ} {m dHat : E} {δ₁ δ₂ : ℝ}
    (h : IsInexactLMO p m dHat δ₁) (hδ : δ₁ ≤ δ₂) : IsInexactLMO p m dHat δ₂ := by
  obtain ⟨h0, d, hd, hp⟩ := h
  exact ⟨h0.trans hδ, d, hd, hp.trans hδ⟩

/-- Norm bound `p dHat ≤ 1 + δ` for a `δ`-inexact LMO output. -/
theorem IsInexactLMO.norm_le {p q : E → ℝ} {m dHat : E} {δ : ℝ}
    (h : IsInexactLMO p m dHat δ) (hd : TauCeti.IsDualNormPair p q) :
    p dHat ≤ 1 + δ := by
  obtain ⟨_, d, hd_lmo, hdiff⟩ := h
  calc p dHat = p ((dHat - d) + d) := by rw [sub_add_cancel]
    _ ≤ p (dHat - d) + p d := isDualNormPair_add_le_left hd (dHat - d) d
    _ ≤ δ + 1 := add_le_add hdiff hd_lmo.1
    _ = 1 + δ := add_comm δ 1

/-- Inner-product descent bound `⟪m, dHat⟫_ℝ ≤ -q m * (1 - δ)` for a `δ`-inexact LMO output. -/
theorem IsInexactLMO.inner_le {p q : E → ℝ} {m dHat : E} {δ : ℝ}
    (h : IsInexactLMO p m dHat δ) (hd : TauCeti.IsDualNormPair p q) :
    ⟪m, dHat⟫_ℝ ≤ -q m * (1 - δ) := by
  obtain ⟨_, d, hd_lmo, hdiff⟩ := h
  have hmd : ⟪m, d⟫_ℝ = -q m := ((isExactLMO_iff_inner_eq hd).1 hd_lmo).2
  have herr : ⟪m, dHat - d⟫_ℝ ≤ δ * q m := by
    rw [real_inner_comm]
    exact (hd.inner_le (dHat - d) m).trans (mul_le_mul_of_nonneg_right hdiff (hd.nonneg_right m))
  have hsplit : ⟪m, dHat⟫_ℝ = ⟪m, d⟫_ℝ + ⟪m, dHat - d⟫_ℝ := by
    rw [← inner_add_right, add_sub_cancel]
  linarith

end LMO

/-! ### Gradient Lipschitz smoothness and per-iteration descent lemmas -/

section GradientLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `f : E → ℝ` has `L`-Lipschitz gradient `g : E → E` with respect to dual-norm pair `(p, q)` if
`0 ≤ L`, `f` has Fréchet derivative `innerSL ℝ (g x)` everywhere, and
`q (g x - g y) ≤ L * p (x - y)` for all `x, y : E`. -/
def IsGradientLipschitz (p q : E → ℝ) (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x y : E, q (g x - g y) ≤ L * p (x - y)

/-- Defining formula of `IsGradientLipschitz`. -/
theorem isGradientLipschitz_def (p q : E → ℝ) (L : ℝ) (f : E → ℝ) (g : E → E) :
    IsGradientLipschitz p q L f g ↔
      0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : E, q (g x - g y) ≤ L * p (x - y) :=
  Iff.rfl

/-- `simp`-normal unfolding of `IsGradientLipschitz`. -/
@[simp, grind =]
theorem isGradientLipschitz_iff {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E} :
    IsGradientLipschitz p q L f g ↔
      0 ≤ L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : E, q (g x - g y) ≤ L * p (x - y) :=
  Iff.rfl

/-- Nonnegativity of the smoothness constant `L` in `IsGradientLipschitz`. -/
theorem IsGradientLipschitz.nonneg {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsGradientLipschitz p q L f g) : 0 ≤ L :=
  h.1

/-- Differentiability and continuity of `f` under `IsGradientLipschitz`. -/
theorem IsGradientLipschitz.continuous {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : IsGradientLipschitz p q L f g) : Continuous f :=
  Differentiable.continuous fun x ↦ (h.2.1 x).differentiableAt

/-- **Quadratic descent lemma** for general-norm gradient Lipschitz smoothness:
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * p (y - x) ^ 2`. -/
theorem IsGradientLipschitz.descent_le {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsGradientLipschitz p q L f g) (hd : TauCeti.IsDualNormPair p q) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * p (y - x) ^ 2 := by
  let v : E := y - x
  let φ : ℝ → ℝ := fun t ↦ f (x + t • v)
  let φ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • v), v⟫_ℝ
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using (((hasFDerivAt_id t).smul_const v).hasDerivAt).const_add x
    simpa [φ, φ', Function.comp_def, innerSL_apply_apply] using
      (hf.2.1 (x + t • v)).comp_hasDerivAt t hline
  have hL : 0 ≤ L := hf.1
  have hpv : 0 ≤ p v := hd.nonneg_left v
  let C : NNReal := ⟨L * p v ^ 2, by positivity⟩
  have hLip : LipschitzWith C φ' := by
    refine lipschitzWith_iff_dist_le_mul.2 fun s t ↦ ?_
    simp only [Real.dist_eq, φ', ← inner_sub_left]
    calc |⟪g (x + s • v) - g (x + t • v), v⟫_ℝ|
        ≤ q (g (x + s • v) - g (x + t • v)) * p v :=
          isDualNormPair_abs_inner_le hd.symm _ v
      _ ≤ (L * p ((x + s • v) - (x + t • v))) * p v :=
          mul_le_mul_of_nonneg_right (hf.2.2 _ _) hpv
      _ = L * p v ^ 2 * |s - t| := by
          rw [show (x + s • v) - (x + t • v) = (s - t) • v by module, hd.smul_left]
          ring
  have hint : ∫ t in (0 : ℝ)..1, φ' t = f y - f x := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ t)
      (hLip.continuous.intervalIntegrable 0 1)
    simpa [φ, v] using hftc
  have hmono : ∫ t in (0 : ℝ)..1, (φ' t - ⟪g x, v⟫_ℝ) ≤
      ∫ t in (0 : ℝ)..1, (L * p v ^ 2) * t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hLip.continuous.sub continuous_const).intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht ↦ ?_
    simp only [φ', ← inner_sub_left]
    calc ⟪g (x + t • v) - g x, v⟫_ℝ
        ≤ q (g (x + t • v) - g x) * p v := hd.symm.inner_le _ v
      _ ≤ (L * p ((x + t • v) - x)) * p v :=
          mul_le_mul_of_nonneg_right (hf.2.2 _ _) hpv
      _ = L * p v ^ 2 * t := by
          rw [add_sub_cancel_left, hd.smul_left, abs_of_nonneg ht.1]
          ring
  have hsub : ∫ t in (0 : ℝ)..1, (φ' t - ⟪g x, v⟫_ℝ) = f y - f x - ⟪g x, v⟫_ℝ := by
    rw [intervalIntegral.integral_sub (hLip.continuous.intervalIntegrable 0 1)
      intervalIntegrable_const, hint, intervalIntegral.integral_const, sub_zero, one_smul]
  have hid : ∫ t in (0 : ℝ)..1, t = 2⁻¹ * (1 : ℝ) ^ 2 - 2⁻¹ * (0 : ℝ) ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ 2⁻¹ * t ^ 2)
      (fun t _ ↦ by
        convert (((hasFDerivAt_id t).mul (hasFDerivAt_id t)).const_mul (2⁻¹ : ℝ)).hasDerivAt
          using 1
        · ext y; simp only [Pi.mul_apply, id_eq, sq]
        · simp only [add_apply, smul_apply,
            ContinuousLinearMap.id_apply, smul_eq_mul, id_eq]
          ring)
      (continuous_id'.intervalIntegrable 0 1)
  have hrhs : ∫ t in (0 : ℝ)..1, (L * p v ^ 2) * t = (L / 2) * p v ^ 2 := by
    rw [intervalIntegral.integral_const_mul, hid]
    ring
  rw [hsub, hrhs] at hmono
  linarith

/-- **Per-iteration deterministic descent inequality** for `x + γ • dHat` (`0 ≤ γ`) using a
`δ`-inexact LMO output `dHat` for `g x`:
`f (x + γ • dHat) ≤ f x - γ * q (g x) * (1 - δ) + (L / 2) * γ ^ 2 * (1 + δ) ^ 2`. -/
theorem IsGradientLipschitz.inexactStep_descent {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    {x dHat : E} {δ γ : ℝ} (hf : IsGradientLipschitz p q L f g)
    (hd : TauCeti.IsDualNormPair p q) (hlmo : IsInexactLMO p (g x) dHat δ)
    (hγ : 0 ≤ γ) :
    f (x + γ • dHat) ≤ f x - γ * q (g x) * (1 - δ) + (L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
  have hdesc := hf.descent_le hd x (x + γ • dHat)
  rw [add_sub_cancel_left, inner_smul_right, hd.smul_left, abs_of_nonneg hγ] at hdesc
  have hinner : γ * ⟪g x, dHat⟫_ℝ ≤ -(γ * q (g x) * (1 - δ)) := by
    nlinarith [hlmo.inner_le hd]
  have hnorm_sq : (γ * p dHat) ^ 2 ≤ γ ^ 2 * (1 + δ) ^ 2 := by
    have hp_nn : 0 ≤ γ * p dHat := mul_nonneg hγ (hd.nonneg_left dHat)
    have hp_le : γ * p dHat ≤ γ * (1 + δ) := mul_le_mul_of_nonneg_left (hlmo.norm_le hd) hγ
    calc (γ * p dHat) ^ 2 ≤ (γ * (1 + δ)) ^ 2 := sq_le_sq' (by linarith) hp_le
      _ = γ ^ 2 * (1 + δ) ^ 2 := by ring
  have hquad : (L / 2) * (γ * p dHat) ^ 2 ≤ (L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hnorm_sq (by linarith [hf.nonneg])
  linarith

/-- **Inexact Descent Lemma** for a momentum-driven step `x + γ • dHat` (`0 ≤ γ`) where `dHat` is
a `δ`-inexact LMO output for a momentum vector `mNext`:
`f (x + γ • dHat) ≤ f x - γ * q mNext * (1 - δ) + γ * (1 + δ) * q (g (x + γ • dHat) - mNext)
+ (3 * L / 2) * γ ^ 2 * (1 + δ) ^ 2`. -/
theorem IsGradientLipschitz.inexactMomentumStep_descent
    {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    {x mNext dHat : E} {δ γ : ℝ} (hf : IsGradientLipschitz p q L f g)
    (hd : TauCeti.IsDualNormPair p q) (hlmo : IsInexactLMO p mNext dHat δ) (hγ : 0 ≤ γ) :
    f (x + γ • dHat) ≤
      f x - γ * q mNext * (1 - δ) + γ * (1 + δ) * q (g (x + γ • dHat) - mNext) +
        (3 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
  let xNext : E := x + γ • dHat
  have hdesc := hf.descent_le hd x xNext
  have hx_diff : xNext - x = γ • dHat := add_sub_cancel_left x (γ • dHat)
  rw [hx_diff, inner_smul_right, hd.smul_left, abs_of_nonneg hγ] at hdesc
  have hp_le : p dHat ≤ 1 + δ := hlmo.norm_le hd
  have hp_nn : 0 ≤ p dHat := hd.nonneg_left dHat
  have h1δ_nn : 0 ≤ 1 + δ := hp_nn.trans hp_le
  have hlmo_in : ⟪mNext, dHat⟫_ℝ ≤ -q mNext * (1 - δ) := hlmo.inner_le hd
  have hsplit : ⟪g x, dHat⟫_ℝ =
      ⟪mNext, dHat⟫_ℝ + ⟪g x - g xNext, dHat⟫_ℝ + ⟪g xNext - mNext, dHat⟫_ℝ := by
    rw [← inner_add_left, ← inner_add_left]
    congr 1
    abel
  have hdrift : ⟪g x - g xNext, dHat⟫_ℝ ≤ L * γ * (1 + δ) ^ 2 := by
    calc ⟪g x - g xNext, dHat⟫_ℝ
        ≤ q (g x - g xNext) * p dHat := hd.symm.inner_le _ dHat
      _ ≤ (L * p (x - xNext)) * p dHat :=
          mul_le_mul_of_nonneg_right (hf.2.2 x xNext) hp_nn
      _ = L * γ * p dHat ^ 2 := by
          have hneg_diff : x - xNext = -(γ • dHat) := by simp [xNext]
          rw [hneg_diff, hd.neg_left, hd.smul_left, abs_of_nonneg hγ]
          ring
      _ ≤ L * γ * (1 + δ) ^ 2 := by
          have hsq : p dHat ^ 2 ≤ (1 + δ) ^ 2 := sq_le_sq' (by linarith) hp_le
          exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hf.nonneg hγ)
  have hmerr : ⟪g xNext - mNext, dHat⟫_ℝ ≤ (1 + δ) * q (g xNext - mNext) := by
    calc ⟪g xNext - mNext, dHat⟫_ℝ
        ≤ q (g xNext - mNext) * p dHat := hd.symm.inner_le _ dHat
      _ ≤ q (g xNext - mNext) * (1 + δ) :=
          mul_le_mul_of_nonneg_left hp_le (hd.nonneg_right _)
      _ = (1 + δ) * q (g xNext - mNext) := mul_comm _ _
  have hquad : (L / 2) * (γ * p dHat) ^ 2 ≤ (L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
    have hsq : (γ * p dHat) ^ 2 ≤ (γ * (1 + δ)) ^ 2 :=
      sq_le_sq' (by nlinarith) (mul_le_mul_of_nonneg_left hp_le hγ)
    calc (L / 2) * (γ * p dHat) ^ 2 ≤ (L / 2) * (γ * (1 + δ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by linarith [hf.nonneg])
      _ = (L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by ring
  have hγ_in : γ * ⟪g x, dHat⟫_ℝ ≤
      -γ * q mNext * (1 - δ) + L * γ ^ 2 * (1 + δ) ^ 2 +
        γ * (1 + δ) * q (g xNext - mNext) := by
    rw [hsplit, left_distrib, left_distrib]
    have h1 : γ * ⟪mNext, dHat⟫_ℝ ≤ -γ * q mNext * (1 - δ) := by nlinarith
    have h2 : γ * ⟪g x - g xNext, dHat⟫_ℝ ≤ L * γ ^ 2 * (1 + δ) ^ 2 := by nlinarith
    have h3 : γ * ⟪g xNext - mNext, dHat⟫_ℝ ≤ γ * (1 + δ) * q (g xNext - mNext) := by nlinarith
    linarith
  linarith

/-- Reverse-triangle gradient-norm corollary of `inexactMomentumStep_descent` for `δ ≤ 1`:
`γ * (1 - δ) * q (g (x + γ • dHat)) ≤ f x - f (x + γ • dHat)
+ 2 * γ * q (g (x + γ • dHat) - mNext) + (3 * L / 2) * γ ^ 2 * (1 + δ) ^ 2`. -/
theorem IsGradientLipschitz.inexactMomentumStep_grad_norm_le
    {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    {x mNext dHat : E} {δ γ : ℝ} (hf : IsGradientLipschitz p q L f g)
    (hd : TauCeti.IsDualNormPair p q) (hlmo : IsInexactLMO p mNext dHat δ)
    (hγ : 0 ≤ γ) (hδ : δ ≤ 1) :
    γ * (1 - δ) * q (g (x + γ • dHat)) ≤
      f x - f (x + γ • dHat) + 2 * γ * q (g (x + γ • dHat) - mNext) +
        (3 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
  have hstep := hf.inexactMomentumStep_descent (x := x) hd hlmo hγ
  have hrev := isDualNormPair_reverse_triangle_right hd (g (x + γ • dHat)) mNext
  have hcoef : 0 ≤ γ * (1 - δ) := mul_nonneg hγ (sub_nonneg.2 hδ)
  have hmul : γ * (1 - δ) * (q (g (x + γ • dHat)) - q (g (x + γ • dHat) - mNext)) ≤
      γ * (1 - δ) * q mNext := mul_le_mul_of_nonneg_left hrev hcoef
  linarith

/-- Direct pre-step momentum-lag bound avoiding intermediate `g (x + γ • dHat)` splitting:
for `0 ≤ γ` and `δ ≤ 1`,
`γ * (1 - δ) * q (g (x + γ • dHat)) ≤ f x - f (x + γ • dHat) + 2 * γ * q (mNext - g x)
+ L * γ ^ 2 * ((3 + 2 * δ - δ ^ 2) / 2)`. -/
theorem IsGradientLipschitz.inexactMomentumStep_grad_norm_sharp_le
    {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    {x mNext dHat : E} {δ γ : ℝ} (hf : IsGradientLipschitz p q L f g)
    (hd : TauCeti.IsDualNormPair p q) (hlmo : IsInexactLMO p mNext dHat δ)
    (hγ : 0 ≤ γ) (hδ : δ ≤ 1) :
    γ * (1 - δ) * q (g (x + γ • dHat)) ≤
      f x - f (x + γ • dHat) + 2 * γ * q (mNext - g x) +
        L * γ ^ 2 * ((3 + 2 * δ - δ ^ 2) / 2) := by
  let xNext : E := x + γ • dHat
  have hdesc := hf.descent_le hd x xNext
  rw [add_sub_cancel_left, inner_smul_right, hd.smul_left, abs_of_nonneg hγ] at hdesc
  have hp_le : p dHat ≤ 1 + δ := hlmo.norm_le hd
  have hp_nn : 0 ≤ p dHat := hd.nonneg_left dHat
  have hsplit : ⟪g x, dHat⟫_ℝ = ⟪mNext, dHat⟫_ℝ + ⟪g x - mNext, dHat⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hmerr : ⟪g x - mNext, dHat⟫_ℝ ≤ (1 + δ) * q (mNext - g x) := by
    calc ⟪g x - mNext, dHat⟫_ℝ
        ≤ q (g x - mNext) * p dHat := hd.symm.inner_le _ dHat
      _ ≤ q (g x - mNext) * (1 + δ) :=
          mul_le_mul_of_nonneg_left hp_le (hd.nonneg_right _)
      _ = (1 + δ) * q (mNext - g x) := by
          rw [isDualNormPair_sub_comm_right hd (g x) mNext, mul_comm]
  have hquad : (L / 2) * (γ * p dHat) ^ 2 ≤ (L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
    have hsq : (γ * p dHat) ^ 2 ≤ (γ * (1 + δ)) ^ 2 :=
      sq_le_sq' (by nlinarith) (mul_le_mul_of_nonneg_left hp_le hγ)
    calc (L / 2) * (γ * p dHat) ^ 2 ≤ (L / 2) * (γ * (1 + δ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by linarith [hf.nonneg])
      _ = (L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by ring
  have htri : q (g xNext) ≤ q mNext + q (mNext - g x) + L * γ * (1 + δ) := by
    have h1 := isDualNormPair_add_le_right hd mNext (g xNext - mNext)
    rw [add_sub_cancel] at h1
    have h2 := isDualNormPair_add_le_right hd (g xNext - g x) (g x - mNext)
    rw [sub_add_sub_cancel] at h2
    have h3 : q (g xNext - g x) ≤ L * γ * (1 + δ) := by
      calc q (g xNext - g x) ≤ L * p (xNext - x) := hf.2.2 xNext x
        _ = L * (γ * p dHat) := by
            rw [add_sub_cancel_left, hd.smul_left, abs_of_nonneg hγ]
        _ ≤ L * (γ * (1 + δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_le hγ) hf.nonneg
        _ = L * γ * (1 + δ) := by ring
    rw [isDualNormPair_sub_comm_right hd (g x) mNext] at h2
    linarith
  have hcoef : 0 ≤ γ * (1 - δ) := mul_nonneg hγ (sub_nonneg.2 hδ)
  have hmul := mul_le_mul_of_nonneg_left htri hcoef
  have hinner_m : γ * ⟪mNext, dHat⟫_ℝ ≤ -γ * (1 - δ) * q mNext := by
    nlinarith [hlmo.inner_le hd]
  have hinner_e : γ * ⟪g x - mNext, dHat⟫_ℝ ≤ γ * (1 + δ) * q (mNext - g x) := by
    nlinarith
  rw [hsplit, left_distrib] at hdesc
  nlinarith

end GradientLipschitz

/-! ### Stochastic first-order oracle and momentum-error unrolling -/

section StochasticPrimitives

/-- Unbiased bounded-variance stochastic first-order gradient oracle with respect to a
discrete-time filtration `ℱ` on `(Ω, μ)`: `0 ≤ σ`, and for every iteration `k`, the gradient
noise `ξ k ω := gStoch k ω - g (x k ω)` is strongly `ℱ (k + 1)`-measurable, square-integrable,
conditionally zero-mean given `ℱ k`, and has conditional squared Hilbert norm at most `σ ^ 2`
almost everywhere. -/
def IsStochasticGradientOracle {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (g : E → E)
    (x gStoch : ℕ → Ω → E) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gStoch k ω - g (x k ω))) ∧
    (∀ k, MemLp (fun ω ↦ gStoch k ω - g (x k ω)) 2 μ) ∧
    (∀ k, μ[fun ω ↦ gStoch k ω - g (x k ω) | ℱ k] =ᵐ[μ] 0) ∧
    (∀ k, μ[fun ω ↦ ‖gStoch k ω - g (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)

/-- Defining formula of `IsStochasticGradientOracle`. -/
theorem isStochasticGradientOracle_def {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (g : E → E)
    (x gStoch : ℕ → Ω → E) (σ : ℝ) :
    IsStochasticGradientOracle μ ℱ g x gStoch σ ↔
      0 ≤ σ ∧
        (∀ k, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gStoch k ω - g (x k ω))) ∧
        (∀ k, MemLp (fun ω ↦ gStoch k ω - g (x k ω)) 2 μ) ∧
        (∀ k, μ[fun ω ↦ gStoch k ω - g (x k ω) | ℱ k] =ᵐ[μ] 0) ∧
        (∀ k, μ[fun ω ↦ ‖gStoch k ω - g (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :=
  Iff.rfl

/-- `simp`-normal unfolding of `IsStochasticGradientOracle`. -/
@[simp, grind =]
theorem isStochasticGradientOracle_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {g : E → E}
    {x gStoch : ℕ → Ω → E} {σ : ℝ} :
    IsStochasticGradientOracle μ ℱ g x gStoch σ ↔
      0 ≤ σ ∧
        (∀ k, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gStoch k ω - g (x k ω))) ∧
        (∀ k, MemLp (fun ω ↦ gStoch k ω - g (x k ω)) 2 μ) ∧
        (∀ k, μ[fun ω ↦ gStoch k ω - g (x k ω) | ℱ k] =ᵐ[μ] 0) ∧
        (∀ k, μ[fun ω ↦ ‖gStoch k ω - g (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :=
  Iff.rfl

/-- Nonnegativity of `σ` in `IsStochasticGradientOracle`. -/
theorem IsStochasticGradientOracle.nonneg {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {g : E → E}
    {x gStoch : ℕ → Ω → E} {σ : ℝ}
    (h : IsStochasticGradientOracle μ ℱ g x gStoch σ) : 0 ≤ σ :=
  h.1

/-- On a finite-measure space, the noise sequence of `IsStochasticGradientOracle` forms a
`MeasureTheory.IsMartingaleDifference` sequence. -/
theorem IsStochasticGradientOracle.isMartingaleDifference
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {g : E → E}
    {x gStoch : ℕ → Ω → E} {σ : ℝ}
    (h : IsStochasticGradientOracle μ ℱ g x gStoch σ) :
    MeasureTheory.IsMartingaleDifference (fun k ω ↦ gStoch k ω - g (x k ω)) ℱ μ :=
  MeasureTheory.isMartingaleDifference_iff.2
    ⟨h.2.1, fun k ↦ (h.2.2.1 k).integrable one_le_two, h.2.2.2.1⟩

/-- Unconditional second-moment bound `∫ ω, ‖gStoch k ω - g (x k ω)‖ ^ 2 ∂μ ≤ σ ^ 2` via the
tower property on a probability space. -/
theorem IsStochasticGradientOracle.integral_norm_sq_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {g : E → E}
    {x gStoch : ℕ → Ω → E} {σ : ℝ}
    (h : IsStochasticGradientOracle μ ℱ g x gStoch σ) (k : ℕ) :
    ∫ ω, ‖gStoch k ω - g (x k ω)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have hsq_int : Integrable (fun ω ↦ ‖gStoch k ω - g (x k ω)‖ ^ 2) μ :=
    (h.2.2.1 k).integrable_norm_pow (by norm_num)
  rw [← integral_condExp (ℱ.le k)]
  refine (integral_mono_ae integrable_condExp (integrable_const (σ ^ 2))
    (h.2.2.2.2 k)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private lemma sq_integral_le_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Integrable Y μ) (hY_sq : Integrable (fun ω ↦ Y ω ^ 2) μ) :
    (∫ ω, Y ω ∂μ) ^ 2 ≤ ∫ ω, Y ω ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, Y ω ∂μ
  have h_nonneg : ∀ ω, (0 : ℝ) ≤ Y ω ^ 2 - 2 * c * Y ω + c ^ 2 := fun ω ↦ by
    have hsq : Y ω ^ 2 - 2 * c * Y ω + c ^ 2 = (Y ω - c) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  have h_le : (0 : ℝ) ≤ ∫ ω, (Y ω ^ 2 - 2 * c * Y ω + c ^ 2) ∂μ :=
    integral_nonneg h_nonneg
  have h1 : ∫ ω, (Y ω ^ 2 - 2 * c * Y ω + c ^ 2) ∂μ =
      ∫ ω, (Y ω ^ 2 - 2 * c * Y ω) ∂μ + ∫ _ : Ω, c ^ 2 ∂μ :=
    integral_add (hY_sq.sub (hY.const_mul (2 * c))) (integrable_const (c ^ 2))
  have h2 : ∫ ω, (Y ω ^ 2 - 2 * c * Y ω) ∂μ =
      ∫ ω, Y ω ^ 2 ∂μ - ∫ ω, 2 * c * Y ω ∂μ :=
    integral_sub hY_sq (hY.const_mul (2 * c))
  rw [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul] at h_le
  change (0 : ℝ) ≤ (∫ ω, Y ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at h_le
  linarith

/-- Dual-norm first-moment bound `∫ ω, q (gStoch k ω - g (x k ω)) ∂μ ≤ ρ * σ` under norm
compatibility `q ≤ ρ * ‖·‖`. -/
theorem IsStochasticGradientOracle.integral_dualNorm_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {p q : E → ℝ}
    {g : E → E} {x gStoch : ℕ → Ω → E} {σ ρ : ℝ}
    (h : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 ≤ ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (k : ℕ) :
    ∫ ω, q (gStoch k ω - g (x k ω)) ∂μ ≤ ρ * σ := by
  let ξ : Ω → E := fun ω ↦ gStoch k ω - g (x k ω)
  have hξ_L2 : MemLp ξ 2 μ := h.2.2.1 k
  have hξ_norm_int : Integrable (fun ω ↦ ‖ξ ω‖) μ := (hξ_L2.integrable one_le_two).norm
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) μ := hξ_L2.integrable_norm_pow (by norm_num)
  have hq_cont : Continuous q := isDualNormPair_continuous_right_of_le_norm hd hρ hcompat
  have hξ_sm : StronglyMeasurable ξ := (h.2.1 k).mono (ℱ.le (k + 1))
  have hq_sm : StronglyMeasurable (fun ω ↦ q (ξ ω)) := hq_cont.comp_stronglyMeasurable hξ_sm
  have hq_int : Integrable (fun ω ↦ q (ξ ω)) μ := by
    refine (hξ_norm_int.const_mul ρ).mono' hq_sm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hd.nonneg_right (ξ ω))]
    exact hcompat (ξ ω)
  have h1 : ∫ ω, q (ξ ω) ∂μ ≤ ρ * ∫ ω, ‖ξ ω‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hq_int (hξ_norm_int.const_mul ρ) fun ω ↦ hcompat (ξ ω)
  have h2 : ∫ ω, ‖ξ ω‖ ∂μ ≤ σ := by
    have hsq := (sq_integral_le_integral_sq μ (fun ω ↦ ‖ξ ω‖)
      hξ_norm_int hξ_sq_int).trans (h.integral_norm_sq_le k)
    calc ∫ ω, ‖ξ ω‖ ∂μ = Real.sqrt ((∫ ω, ‖ξ ω‖ ∂μ) ^ 2) :=
          (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm
      _ ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = σ := Real.sqrt_sq h.nonneg
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hρ)

/-- Expected dual-norm bound for a deterministic linear combination of stochastic gradient noises:
`∫ ω, q (∑ i ∈ Finset.range T, c i • (gStoch i ω - g (x i ω))) ∂μ
≤ ρ * σ * Real.sqrt (∑ i ∈ Finset.range T, c i ^ 2)`. -/
theorem IsStochasticGradientOracle.integral_dualNorm_sum_smul_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {p q : E → ℝ}
    {g : E → E} {x gStoch : ℕ → Ω → E} {σ ρ : ℝ}
    (h : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 ≤ ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (c : ℕ → ℝ) (T : ℕ) :
    ∫ ω, q (∑ i ∈ Finset.range T, c i • (gStoch i ω - g (x i ω))) ∂μ ≤
      ρ * σ * Real.sqrt (∑ i ∈ Finset.range T, c i ^ 2) := by
  let ξ : ℕ → Ω → E := fun i ω ↦ gStoch i ω - g (x i ω)
  let w : ℕ → Ω → ℝ := fun i _ ↦ c i
  have hmd : MeasureTheory.IsMartingaleDifference ξ ℱ μ := h.isMartingaleDifference
  have hw_adapt : StronglyAdapted ℱ w := fun _ ↦ stronglyMeasurable_const
  have hw_L2 : ∀ i, MemLp (fun ω ↦ w i ω • ξ i ω) 2 μ :=
    fun i ↦ (h.2.2.1 i).const_smul (c i)
  have hpyth := hmd.integral_norm_weightedNoiseSum_sq_eq hw_adapt hw_L2 T
  let V : Ω → E := MeasureTheory.weightedNoiseSum w ξ T
  have hV_eq : V = fun ω ↦ ∑ i ∈ Finset.range T, c i • ξ i ω := by
    ext ω
    exact MeasureTheory.weightedNoiseSum_def w ξ T ω
  have hV_L2 : MemLp V 2 μ := MeasureTheory.memLp_weightedNoiseSum hw_L2 T
  have hV_norm_int : Integrable (fun ω ↦ ‖V ω‖) μ := (hV_L2.integrable one_le_two).norm
  have hV_sq_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV_L2.integrable_norm_pow (by norm_num)
  have hq_cont : Continuous q := isDualNormPair_continuous_right_of_le_norm hd hρ hcompat
  have hq_int : Integrable (fun ω ↦ q (V ω)) μ := by
    refine (hV_norm_int.const_mul ρ).mono'
      (hq_cont.comp_aestronglyMeasurable hV_L2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hd.nonneg_right (V ω))]
    exact hcompat (V ω)
  have h1 : ∫ ω, q (V ω) ∂μ ≤ ρ * ∫ ω, ‖V ω‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hq_int (hV_norm_int.const_mul ρ) fun ω ↦ hcompat (V ω)
  have hsq_bound : ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤ σ ^ 2 * ∑ i ∈ Finset.range T, c i ^ 2 := by
    rw [hpyth, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ∫ ω, w i ω ^ 2 * ‖ξ i ω‖ ^ 2 ∂μ
        = c i ^ 2 * ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ := integral_const_mul (c i ^ 2) _
      _ ≤ c i ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_left (h.integral_norm_sq_le i) (sq_nonneg _)
      _ = σ ^ 2 * c i ^ 2 := mul_comm _ _
  have h2 : ∫ ω, ‖V ω‖ ∂μ ≤ σ * Real.sqrt (∑ i ∈ Finset.range T, c i ^ 2) := by
    have hjensen := (sq_integral_le_integral_sq μ (fun ω ↦ ‖V ω‖)
      hV_norm_int hV_sq_int).trans hsq_bound
    calc ∫ ω, ‖V ω‖ ∂μ = Real.sqrt ((∫ ω, ‖V ω‖ ∂μ) ^ 2) :=
          (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm
      _ ≤ Real.sqrt (σ ^ 2 * ∑ i ∈ Finset.range T, c i ^ 2) := Real.sqrt_le_sqrt hjensen
      _ = σ * Real.sqrt (∑ i ∈ Finset.range T, c i ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq h.nonneg]
  calc ∫ ω, q (∑ i ∈ Finset.range T, c i • (gStoch i ω - g (x i ω))) ∂μ
      = ∫ ω, q (V ω) ∂μ := by rw [hV_eq]
    _ ≤ ρ * (σ * Real.sqrt (∑ i ∈ Finset.range T, c i ^ 2)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hρ)
    _ = ρ * σ * Real.sqrt (∑ i ∈ Finset.range T, c i ^ 2) := by ring

/-- Exact algebraic unrolling of the momentum deviation recursion
`m (k + 1) = (1 - α k) • m k + α k • gStoch k` into initial error, weighted stochastic noise,
and weighted gradient drift. -/
theorem momentum_error_unroll {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m gStoch gTrue : ℕ → E) (α : ℕ → ℝ)
    (hm : ∀ k, m (k + 1) = (1 - α k) • m k + α k • gStoch k) (k : ℕ) :
    m (k + 1) - gTrue k =
      (∏ i ∈ Finset.range (k + 1), (1 - α i)) • (m 0 - gTrue 0) +
        (∑ i ∈ Finset.range (k + 1),
          ((∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - α j)) * α i) • (gStoch i - gTrue i)) +
        (∑ i ∈ Finset.Ico 1 (k + 1),
          (∏ j ∈ Finset.Ico i (k + 1), (1 - α j)) • (gTrue (i - 1) - gTrue i)) := by
  induction k with
  | zero =>
    rw [show 0 + 1 = 1 from rfl, Finset.range_one, Finset.prod_singleton, Finset.sum_singleton,
      Finset.Ico_self, Finset.prod_empty, Finset.sum_empty, one_mul, add_zero, hm 0]
    module
  | succ k ih =>
    have hstep : m (k + 2) - gTrue (k + 1) =
        (1 - α (k + 1)) • (m (k + 1) - gTrue k) +
          α (k + 1) • (gStoch (k + 1) - gTrue (k + 1)) +
          (1 - α (k + 1)) • (gTrue k - gTrue (k + 1)) := by
      rw [hm (k + 1)]
      module
    rw [hstep, ih, smul_add, smul_add]
    have hinit : (1 - α (k + 1)) • ((∏ i ∈ Finset.range (k + 1), (1 - α i)) • (m 0 - gTrue 0)) =
        (∏ i ∈ Finset.range (k + 2), (1 - α i)) • (m 0 - gTrue 0) := by
      rw [Finset.prod_range_succ (fun i ↦ 1 - α i) (k + 1), mul_comm, mul_smul]
    have hnoise : (1 - α (k + 1)) • (∑ i ∈ Finset.range (k + 1),
          ((∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - α j)) * α i) • (gStoch i - gTrue i)) +
          α (k + 1) • (gStoch (k + 1) - gTrue (k + 1)) =
        ∑ i ∈ Finset.range (k + 2),
          ((∏ j ∈ Finset.Ico (i + 1) (k + 2), (1 - α j)) * α i) • (gStoch i - gTrue i) := by
      rw [Finset.sum_range_succ _ (k + 1), Finset.Ico_self, Finset.prod_empty, one_mul,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i + 1 ≤ k + 1 := Finset.mem_range.1 hi
      rw [smul_smul, Finset.prod_Ico_succ_top hik]
      congr 1
      ring
    have hdrift : (1 - α (k + 1)) • (∑ i ∈ Finset.Ico 1 (k + 1),
          (∏ j ∈ Finset.Ico i (k + 1), (1 - α j)) • (gTrue (i - 1) - gTrue i)) +
          (1 - α (k + 1)) • (gTrue k - gTrue (k + 1)) =
        ∑ i ∈ Finset.Ico 1 (k + 2),
          (∏ j ∈ Finset.Ico i (k + 2), (1 - α j)) • (gTrue (i - 1) - gTrue i) := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), Nat.add_sub_cancel,
        Nat.Ico_succ_singleton, Finset.prod_singleton, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k + 1 := (Finset.mem_Ico.1 hi).2.le
      rw [smul_smul, Finset.prod_Ico_succ_top hik, mul_comm]
    rw [hinit, ← hnoise, ← hdrift]
    abel

end StochasticPrimitives

end Papers.arxiv_2510_19933
