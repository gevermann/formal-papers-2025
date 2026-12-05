module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, C. Yalçın Kaya,
   "Probability Density Estimation via Optimal Control", arXiv:2510.00835 (v1),
   https://arxiv.org/abs/2510.00835. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00835.Discretization
public import Papers.arxiv_2510_00835.VariationalAdjoint

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Two-Point Boundary-Value Problem and Order Reduction for Density Estimation

Two-point boundary-value formulation `(tpbvp1)–(tpbvp2)` with interior derivative jumps,
equivalence with the first-order multi-stage reformulation, derivation from the optimal control
and variational optimality conditions, regularity and jump behavior of the estimated density,
exact formula and asymptotic scaling for the normalization multiplier `γ`, and first-order
autonomous reduction for `w = 0`, based on Section 4 (lines 344–454) of
Markus Hegland and C. Yalçın Kaya, *Probability Density Estimation via Optimal Control*
(`arXiv:2510.00835v1`, `densities.tex`).

## Main declarations

- **One-sided derivatives**: `leftDeriv`, `leftDeriv_def`, `rightDeriv`, `rightDeriv_def`,
  `derivWithin_Icc_left_eq_rightDeriv`, `derivWithin_Icc_right_eq_leftDeriv`,
  `derivWithin_Icc_eq_deriv_of_mem_Ioo`.
- **Two-point boundary-value problem**: `IsTPBVPSolution`, `isTPBVPSolution_def`,
  `isTPBVPSolution_iff`, `isTPBVPSolution_iff_exists_isFirstOrderTPBVPSolution`.
- **Necessary conditions of optimality**:
  `isTPBVPSolution_of_isOCPSolution`,
  `isTPBVPSolution_of_isHalfScaledConstrainedProblemPSolution`,
  `isTPBVPSolution_repaired_of_isConstrainedProblemPSolution`,
  `isTPBVPSolution_repaired_of_isProblemPSolution`.
- **Smoothness and jumps of the density estimator**:
  `continuousOn_estimatedDensity_of_isTPBVPSolution`,
  `contDiffOn_estimatedDensity_stage_of_isTPBVPSolution`,
  `not_differentiableAt_estimatedDensity_of_isTPBVPSolution`,
  `tendsto_jump_atTop_alpha`, `tendsto_jump_nhdsGT_zero_alpha`.
- **Multiplier identity and asymptotics**:
  `gamma_eq_of_isTPBVPSolution`, `tendsto_relativeGammaError`.
- **Order reduction and witness**: `orderReductionConst`,
  `orderReductionConst_def`, `orderReductionConst_zero`, `orderReductionConst_succ`,
  `reduced_ode_of_isTPBVPSolution`, `isTPBVPSolution_iff_reduced_of_nondegenerate`,
  `isTPBVPSolution_zero`.

## Source correspondence

- `densities.tex` (`arXiv:2510.00835v1`, Section 4, lines 344–454):
  - `\label{tpbvp1}`–`\label{tpbvp2}` (`IsTPBVPSolution`,
    `isTPBVPSolution_iff_exists_isFirstOrderTPBVPSolution`),
  - `\label{theo:tpbvp}` (`isTPBVPSolution_of_isOCPSolution`,
    `isTPBVPSolution_of_isHalfScaledConstrainedProblemPSolution`,
    `isTPBVPSolution_repaired_of_isConstrainedProblemPSolution`,
    `isTPBVPSolution_repaired_of_isProblemPSolution`),
  - `\label{rem:jump}` (`continuousOn_estimatedDensity_of_isTPBVPSolution`,
    `contDiffOn_estimatedDensity_stage_of_isTPBVPSolution`,
    `not_differentiableAt_estimatedDensity_of_isTPBVPSolution`,
    `tendsto_jump_atTop_alpha`, `tendsto_jump_nhdsGT_zero_alpha`),
  - `\label{cor:gamma}` (`gamma_eq_of_isTPBVPSolution`),
  - `\label{rem:gamma}` (`tendsto_relativeGammaError`),
  - `\label{theo:reduction}` (`orderReductionConst`, `reduced_ode_of_isTPBVPSolution`,
    `isTPBVPSolution_iff_reduced_of_nondegenerate`).

## Formalization notes

Formalization notes on `densities.tex` (`arXiv:2510.00835v1`,
Section 4, lines 348–453):
- Theorem 1 inherits the `α` vs `α / 2` scaling discrepancy between
  Problems `(P)` and `(OCP)`: literal constrained `(P)` solves the TPBVP with parameter `2 * α`
  (jump `-1 / (2 * α)`), and unconstrained `(P)` satisfies `β² ∫₀¹ (v - w) = 0` with normalized
  coefficient `((n / (2 * α)) / ∫₀¹ exp(v))` multiplying `exp(v)`.
- Remark 3 (`\label{rem:gamma}`, line 401) asserts that `|∫₀¹ (v - w)| ≤ M` implies
  `|γ - n / α| ≤ ε` for large `n`. By `\label{id:gamma}`, `|γ - n / α| = β² |∫₀¹ (v - w)|`
  remains `O(1)` when `β ≠ 0`; the quantity converging to `1` as `n → ∞` is the relative ratio
  `α * γ / n` (`tendsto_relativeGammaError`).
- Theorem 2 (`\label{theo:reduction}`, lines 410–423) states that `\label{tpbvp2}` can be
  replaced by the squared first-order equation `\label{reduced}`. The forward implication holds
  unconditionally (`reduced_ode_of_isTPBVPSolution`), whereas the converse requires both the jump
  sign `v̇(t_j⁺) = v̇(t_j⁻) - 1 / α` (squaring obscures the sign) and dense non-vanishing of
  `v̇` on each `(t_i, t_{i+1})` with `C²` interior regularity
  (`isTPBVPSolution_iff_reduced_of_nondegenerate`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00835

open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators Topology

/-! ### 1. One-Sided Derivatives and Closed-Interval Restrictions -/

/-- Left-hand derivative `v̇(t⁻) = derivWithin v (Set.Iic t) t`. -/
@[expose] def leftDeriv (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin v (Set.Iic t) t

theorem leftDeriv_def (v : ℝ → ℝ) (t : ℝ) :
    leftDeriv v t = derivWithin v (Set.Iic t) t := rfl

/-- Right-hand derivative `v̇(t⁺) = derivWithin v (Set.Ici t) t`. -/
@[expose] def rightDeriv (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin v (Set.Ici t) t

theorem rightDeriv_def (v : ℝ → ℝ) (t : ℝ) :
    rightDeriv v t = derivWithin v (Set.Ici t) t := rfl

/-- When `a < b`, the closed-interval derivative at `a` equals `rightDeriv v a`. -/
theorem derivWithin_Icc_left_eq_rightDeriv (v : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    derivWithin v (Set.Icc a b) a = rightDeriv v a := by
  have hset : Set.Icc a b ∩ Set.Iio b = Set.Ici a ∩ Set.Iio b := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ici]; constructor <;>
      intro ⟨h1, h2⟩ <;> exact ⟨by first | exact h1.1 | exact ⟨h1, h2.le⟩, h2⟩
  rw [rightDeriv_def, ← derivWithin_inter (Iio_mem_nhds hab), hset,
    derivWithin_inter (Iio_mem_nhds hab)]

/-- When `a < b`, the closed-interval derivative at `b` equals `leftDeriv v b`. -/
theorem derivWithin_Icc_right_eq_leftDeriv (v : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    derivWithin v (Set.Icc a b) b = leftDeriv v b := by
  have hset : Set.Icc a b ∩ Set.Ioi a = Set.Iic b ∩ Set.Ioi a := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iic]; constructor <;>
      intro ⟨h1, h2⟩ <;> exact ⟨by first | exact h1.2 | exact ⟨h2.le, h1⟩, h2⟩
  rw [leftDeriv_def, ← derivWithin_inter (Ioi_mem_nhds hab), hset,
    derivWithin_inter (Ioi_mem_nhds hab)]

/-- At any interior point `t ∈ (a, b)`, `derivWithin v (Set.Icc a b) t` equals `deriv v t`. -/
theorem derivWithin_Icc_eq_deriv_of_mem_Ioo (v : ℝ → ℝ) {a b t : ℝ} (ht : t ∈ Set.Ioo a b) :
    derivWithin v (Set.Icc a b) t = deriv v t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

private lemma rightDeriv_add_const (v : ℝ → ℝ) (c t : ℝ) :
    rightDeriv (fun s ↦ v s + c) t = rightDeriv v t := by
  simp only [rightDeriv_def, derivWithin_add_const]

private lemma leftDeriv_add_const (v : ℝ → ℝ) (c t : ℝ) :
    leftDeriv (fun s ↦ v s + c) t = leftDeriv v t := by
  simp only [leftDeriv_def, derivWithin_add_const]

private lemma rightDeriv_eq_deriv_of_hasDerivAt {v : ℝ → ℝ} {d t : ℝ} (hv : HasDerivAt v d t) :
    rightDeriv v t = d := by
  rw [rightDeriv_def]
  exact hv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)

private lemma hasDerivWithinAt_Iic_of_Icc {v : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hv : HasDerivWithinAt v d (Set.Icc a b) b) :
    HasDerivWithinAt v d (Set.Iic b) b := by
  refine hv.mono_of_mem_nhdsWithin ?_
  have hmem : Set.Ioi a ∈ 𝓝[Set.Iic b] b := nhdsWithin_le_nhds (Ioi_mem_nhds hab)
  filter_upwards [self_mem_nhdsWithin, hmem] with x hle hgt
  exact ⟨hgt.le, hle⟩

private lemma hasDerivWithinAt_Ici_of_Icc {v : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hv : HasDerivWithinAt v d (Set.Icc a b) a) :
    HasDerivWithinAt v d (Set.Ici a) a := by
  refine hv.mono_of_mem_nhdsWithin ?_
  have hmem : Set.Iio b ∈ 𝓝[Set.Ici a] a := nhdsWithin_le_nhds (Iio_mem_nhds hab)
  filter_upwards [self_mem_nhdsWithin, hmem] with x hge hlt
  exact ⟨hge, hlt.le⟩

/-! ### 2. Two-Point Boundary-Value Problem (`\label{tpbvp1}`–`\label{tpbvp2}`) -/

/-- Two-point boundary-value problem `(tpbvp1)–(tpbvp2)` with interior jump conditions at sample
points `g.samplePt j`. -/
@[expose] def IsTPBVPSolution {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w z v : ℝ → ℝ)
    (γ : ℝ) : Prop :=
  ContinuousOn z (Set.Icc 0 1) ∧ ContinuousOn v (Set.Icc 0 1) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (Real.exp (v t)) (Set.Icc 0 1) t) ∧
  z 0 = 0 ∧ z 1 = 1 ∧
  (∀ i : Fin (n + 1), ContDiffOn ℝ 1 v (Set.Icc (g.pts i.castSucc) (g.pts i.succ))) ∧
  (∀ i : Fin (n + 1), ∀ t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ),
    HasDerivAt (deriv v) (β ^ 2 * (v t - w t) + γ * Real.exp (v t)) t) ∧
  rightDeriv v 0 = 0 ∧ leftDeriv v 1 = 0 ∧
  ∀ j : Fin n, rightDeriv v (g.samplePt j) = leftDeriv v (g.samplePt j) - 1 / α

theorem isTPBVPSolution_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w z v : ℝ → ℝ) (γ : ℝ) :
    IsTPBVPSolution g α β w z v γ =
      (ContinuousOn z (Set.Icc 0 1) ∧ ContinuousOn v (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (Real.exp (v t)) (Set.Icc 0 1) t) ∧
      z 0 = 0 ∧ z 1 = 1 ∧
      (∀ i : Fin (n + 1), ContDiffOn ℝ 1 v (Set.Icc (g.pts i.castSucc) (g.pts i.succ))) ∧
      (∀ i : Fin (n + 1), ∀ t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ),
        HasDerivAt (deriv v) (β ^ 2 * (v t - w t) + γ * Real.exp (v t)) t) ∧
      rightDeriv v 0 = 0 ∧ leftDeriv v 1 = 0 ∧
      ∀ j : Fin n, rightDeriv v (g.samplePt j) = leftDeriv v (g.samplePt j) - 1 / α) := rfl

@[simp, grind =] theorem isTPBVPSolution_iff {n : ℕ} {g : SampleGrid n} {α β : ℝ}
    {w z v : ℝ → ℝ} {γ : ℝ} :
    IsTPBVPSolution g α β w z v γ ↔
      ContinuousOn z (Set.Icc 0 1) ∧ ContinuousOn v (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (Real.exp (v t)) (Set.Icc 0 1) t) ∧
      z 0 = 0 ∧ z 1 = 1 ∧
      (∀ i : Fin (n + 1), ContDiffOn ℝ 1 v (Set.Icc (g.pts i.castSucc) (g.pts i.succ))) ∧
      (∀ i : Fin (n + 1), ∀ t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ),
        HasDerivAt (deriv v) (β ^ 2 * (v t - w t) + γ * Real.exp (v t)) t) ∧
      rightDeriv v 0 = 0 ∧ leftDeriv v 1 = 0 ∧
      ∀ j : Fin n, rightDeriv v (g.samplePt j) = leftDeriv v (g.samplePt j) - 1 / α := Iff.rfl

private lemma isTPBVPSolution_congr_z {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w z₁ z₂ v : ℝ → ℝ} (hsol : IsTPBVPSolution g α β w z₁ v γ)
    (hz : Set.EqOn z₁ z₂ (Set.Icc (0 : ℝ) 1)) :
    IsTPBVPSolution g α β w z₂ v γ := by
  rcases isTPBVPSolution_iff.1 hsol with
    ⟨hz1_cont, hv_cont, hz1_deriv, hz1_0, hz1_1, hvC1, hv_ode, hv0, hv1, hjmp⟩
  refine isTPBVPSolution_iff.2 ⟨hz1_cont.congr fun t ht ↦ (hz ht).symm, hv_cont,
    fun t ht ↦ (hz1_deriv t ht).congr (fun s hs ↦ (hz hs).symm) (hz ht).symm,
    (hz (Set.left_mem_Icc.2 zero_le_one)).symm.trans hz1_0,
    (hz (Set.right_mem_Icc.2 zero_le_one)).symm.trans hz1_1, hvC1, hv_ode, hv0, hv1, hjmp⟩

private lemma stage_Icc_subset_unit_tpbvp {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) :
    Set.Icc (g.pts i.castSucc) (g.pts i.succ) ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2

/-- Equivalence between the second-order TPBVP `IsTPBVPSolution` and the first-order multi-stage
TPBVP `IsFirstOrderTPBVPSolution` when `w` is continuous on `[0, 1]`. -/
theorem isTPBVPSolution_iff_exists_isFirstOrderTPBVPSolution {n : ℕ} {g : SampleGrid n}
    {α β : ℝ} {w z v : ℝ → ℝ} {γ : ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    IsTPBVPSolution g α β w z v γ ↔
      ∃ y₃Stage : Fin (n + 1) → ℝ → ℝ, IsFirstOrderTPBVPSolution g α β w z v y₃Stage γ := by
  constructor
  · intro hsol
    rcases isTPBVPSolution_iff.1 hsol with
      ⟨hz_cont, hv_cont, hz_deriv, hz0, hz1, hvC1, hv_ode, hv0, hv1, hjmp⟩
    let y₃Stage : Fin (n + 1) → ℝ → ℝ := fun i ↦
      derivWithin v (Set.Icc (g.pts i.castSucc) (g.pts i.succ))
    refine ⟨y₃Stage, (isFirstOrderTPBVPSolution_def g α β w z v y₃Stage γ).2
      ⟨hz_cont, hv_cont, fun i ↦ (hvC1 i).continuousOn_derivWithin
        (uniqueDiffOn_Icc (g.strictMono i.castSucc_lt_succ)) le_rfl,
      hz_deriv, hz0, hz1, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i t ht
      exact ((hvC1 i).differentiableOn one_ne_zero t ht).hasDerivWithinAt
    · intro i t ht
      have hsub := stage_Icc_subset_unit_tpbvp g i
      refine TauCeti.hasDerivWithinAt_Icc_of_continuousOn
        ((hvC1 i).continuousOn_derivWithin
          (uniqueDiffOn_Icc (g.strictMono i.castSucc_lt_succ)) le_rfl)
        (continuousOn_rhsF (hv_cont.mono hsub) (hw.mono hsub)) (fun s hs ↦ ?_) ht
      have heq : deriv v =ᶠ[𝓝 s] y₃Stage i := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact (derivWithin_Icc_eq_deriv_of_mem_Ioo v hr).symm
      rw [rhsF_def]
      exact (hv_ode i s hs).congr_of_eventuallyEq heq.symm
    · have hlt : g.pts (0 : Fin (n + 1)).castSucc < g.pts (0 : Fin (n + 1)).succ :=
        g.strictMono (0 : Fin (n + 1)).castSucc_lt_succ
      dsimp only [y₃Stage]
      have h0 : g.pts (0 : Fin (n + 1)).castSucc = 0 := by rw [Fin.castSucc_zero, g.pts_zero_eq]
      rw [← h0, derivWithin_Icc_left_eq_rightDeriv v hlt, h0, hv0]
    · have hlt : g.pts (Fin.last n).castSucc < g.pts (Fin.last n).succ :=
        g.strictMono (Fin.last n).castSucc_lt_succ
      dsimp only [y₃Stage]
      have h1 : g.pts (Fin.last n).succ = 1 := by rw [Fin.succ_last, g.pts_last_eq]
      rw [← h1, derivWithin_Icc_right_eq_leftDeriv v hlt, h1, hv1]
    · intro j
      have hj1 : g.pts j.succ.castSucc < g.pts j.succ.succ :=
        g.strictMono j.succ.castSucc_lt_succ
      have hj0 : g.pts j.castSucc.castSucc < g.pts j.castSucc.succ :=
        g.strictMono j.castSucc.castSucc_lt_succ
      dsimp only [y₃Stage]
      nth_rw 1 [g.samplePt_def]
      rw [derivWithin_Icc_left_eq_rightDeriv v hj1, ← g.samplePt_def, hjmp j]
      nth_rw 2 [g.samplePt_eq_pts_castSucc_succ]
      rw [derivWithin_Icc_right_eq_leftDeriv v hj0, ← g.samplePt_eq_pts_castSucc_succ]
  · rintro ⟨y₃Stage, hsol⟩
    rcases (isFirstOrderTPBVPSolution_def g α β w z v y₃Stage γ).1 hsol with
      ⟨hz_cont, hv_cont, hy₃_cont, hz_deriv, hz0, hz1, hv_deriv, hy₃_deriv, hy₃0, hy₃1, hjmp⟩
    have hy₃_eq : ∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ),
        derivWithin v (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) t = y₃Stage i t :=
      fun i t ht ↦ (hv_deriv i t ht).derivWithin
        (uniqueDiffOn_Icc (g.strictMono i.castSucc_lt_succ) t ht)
    refine isTPBVPSolution_iff.2 ⟨hz_cont, hv_cont, hz_deriv, hz0, hz1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      let J : ℕ → ℝ → ℝ := fun k ↦ if k = 0 then v else y₃Stage i
      refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (fun _ _ ↦ rfl) (fun j hj ↦ ?_)
        (fun j hj x hx ↦ ?_)
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
        · exact hv_cont.mono (stage_Icc_subset_unit_tpbvp g i)
        · exact hy₃_cont i
      · have hj0 : j = 0 := by omega
        subst hj0
        exact (hv_deriv i x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    · intro i t ht
      have heq : deriv v =ᶠ[𝓝 t] y₃Stage i := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
        rw [← hy₃_eq i r (Set.Ioo_subset_Icc_self hr), derivWithin_Icc_eq_deriv_of_mem_Ioo v hr]
      have hd := ((hy₃_deriv i t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq heq
      simpa only [rhsF_def] using hd
    · have hlt : g.pts (0 : Fin (n + 1)).castSucc < g.pts (0 : Fin (n + 1)).succ :=
        g.strictMono (0 : Fin (n + 1)).castSucc_lt_succ
      have h0 : g.pts (0 : Fin (n + 1)).castSucc = 0 := by rw [Fin.castSucc_zero, g.pts_zero_eq]
      rw [← h0, ← derivWithin_Icc_left_eq_rightDeriv v hlt,
        hy₃_eq 0 _ (Set.left_mem_Icc.2 hlt.le), h0, hy₃0]
    · have hlt : g.pts (Fin.last n).castSucc < g.pts (Fin.last n).succ :=
        g.strictMono (Fin.last n).castSucc_lt_succ
      have h1 : g.pts (Fin.last n).succ = 1 := by rw [Fin.succ_last, g.pts_last_eq]
      rw [← h1, ← derivWithin_Icc_right_eq_leftDeriv v hlt,
        hy₃_eq (Fin.last n) _ (Set.right_mem_Icc.2 hlt.le), h1, hy₃1]
    · intro j
      have hj1 : g.pts j.succ.castSucc < g.pts j.succ.succ :=
        g.strictMono j.succ.castSucc_lt_succ
      have hj0 : g.pts j.castSucc.castSucc < g.pts j.castSucc.succ :=
        g.strictMono j.castSucc.castSucc_lt_succ
      have hr : rightDeriv v (g.samplePt j) = y₃Stage j.succ (g.samplePt j) := by
        nth_rw 1 [g.samplePt_def]
        rw [← derivWithin_Icc_left_eq_rightDeriv v hj1,
          hy₃_eq j.succ _ (Set.left_mem_Icc.2 hj1.le), g.samplePt_def]
      have hl : leftDeriv v (g.samplePt j) = y₃Stage j.castSucc (g.samplePt j) := by
        nth_rw 1 [g.samplePt_eq_pts_castSucc_succ]
        rw [← derivWithin_Icc_right_eq_leftDeriv v hj0,
          hy₃_eq j.castSucc _ (Set.right_mem_Icc.2 hj0.le), g.samplePt_eq_pts_castSucc_succ]
      rw [hr, hl, hjmp j]

/-! ### 3. Necessary Condition of Optimality -/

/-- **Necessary Condition of Optimality (`\label{theo:tpbvp}`, OCP form)**: every optimal
trajectory `(x₁, x₂, u)` for Problem `(OCP)` satisfies
`IsTPBVPSolution g α β w (evalAt x₁) (evalAt x₂) γ` for some `γ : ℝ`. -/
theorem isTPBVPSolution_of_isOCPSolution {n : ℕ} {g : SampleGrid n} {α : ℝ} (hα : 0 < α)
    {β : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1))
    {x₁ x₂ : DensityW1Inf} {u : DensityLInf} (hsol : IsOCPSolution g α β w x₁ x₂ u) :
    ∃ γ : ℝ, IsTPBVPSolution g α β w (evalAt x₁) (evalAt x₂) γ := by
  obtain ⟨γ, lam₂, -, hadj, -⟩ := exists_normalAdjoint_of_isOCPSolution g hα β hw hsol
  rcases isGeneralAdjointSystem_iff.1 hadj with ⟨hadm, _, _, hode, hbc, hjmp, hctrl⟩
  rcases (isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm with ⟨hx1_int, _, hgrad_x2⟩
  let y₃Stage : Fin (n + 1) → ℝ → ℝ := fun i t ↦ -evalAt (lam₂ i) (g.stageCoord i t)
  refine ⟨γ, (isTPBVPSolution_iff_exists_isFirstOrderTPBVPSolution hw).2 ⟨y₃Stage, ?_⟩⟩
  refine (isFirstOrderTPBVPSolution_def g α β w (evalAt x₁) (evalAt x₂) y₃Stage γ).2
    ⟨continuousOn_evalAt x₁, continuousOn_evalAt x₂, fun i ↦ ?_, ?_,
      (isOCPAdmissible_def x₁ x₂ u ▸ hadm).2.1, (isOCPAdmissible_def x₁ x₂ u ▸ hadm).2.2.1,
      ?_, ?_, ?_, ?_, ?_⟩
  · have hsc : Continuous (g.stageCoord i) := by
      rw [show g.stageCoord i = fun t ↦ (t - g.pts i.castSucc) / g.stageDuration i from
        funext (g.stageCoord_def i)]
      fun_prop
    exact ((continuous_evalAt (lam₂ i)).comp hsc).neg.continuousOn
  · intro t ht
    have hcont : Continuous (fun τ ↦ Real.exp (evalAt x₂ τ)) :=
      Real.continuous_exp.comp (continuous_evalAt x₂)
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter volume (nhds t))
      hcont.continuousAt
    exact hd.hasDerivWithinAt.congr (fun s hs ↦ hx1_int s hs) (hx1_int t ht)
  · intro i t ht
    have hsc : Continuous (g.stageCoord i) := by
      rw [show g.stageCoord i = fun t ↦ (t - g.pts i.castSucc) / g.stageDuration i from
        funext (g.stageCoord_def i)]
      fun_prop
    have hy3_cont : Continuous (y₃Stage i) := ((continuous_evalAt (lam₂ i)).comp hsc).neg
    have hsub_01 := stage_Icc_subset_unit_tpbvp g i
    have hdiff : Set.EqOn (fun r ↦ evalAt x₂ (g.pts i.castSucc) +
        ∫ τ in g.pts i.castSucc..r, y₃Stage i τ) (evalAt x₂)
        (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) := fun r hr ↦ by
      have hftc_r : evalAt x₂ r - evalAt x₂ (g.pts i.castSucc) =
          ∫ τ in g.pts i.castSucc..r, y₃Stage i τ := by
        rw [← integral_gradient_eq_evalAt_sub x₂ (hsub_01 (Set.left_mem_Icc.2
          (g.strictMono i.castSucc_lt_succ).le)) (hsub_01 hr)]
        refine intervalIntegral.integral_congr_ae ?_
        have hctrl' : ∀ᵐ τ ∂volume.restrict (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)),
            (1 : ℝ) * u τ = -concatStages g lam₂ τ :=
          ae_restrict_of_ae_restrict_of_subset
            (Set.Ioo_subset_Ioo (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2) hctrl
        have hae_ioc : ∀ᵐ τ ∂volume.restrict (Set.Ioc (g.pts i.castSucc) (g.pts i.succ)),
            TauCeti.W1p.gradient x₂ τ = y₃Stage i τ := by
          rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
          filter_upwards [hctrl', ae_restrict_mem measurableSet_Ioo] with τ hτ hτ_mem
          rw [one_mul] at hτ
          rw [hgrad_x2, hτ, concatStages_eq_evalAt_of_mem_Ioo g lam₂ hτ_mem]
        have hae_r := ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hr.2) hae_ioc
        rw [ae_restrict_iff' measurableSet_Ioc] at hae_r
        filter_upwards [hae_r] with τ hτ hτ_mem
        exact hτ (Set.uIoc_of_le hr.1 ▸ hτ_mem)
      linarith
    have hd := (intervalIntegral.integral_hasDerivAt_right
      (hy3_cont.intervalIntegrable (g.pts i.castSucc) t)
      (hy3_cont.stronglyMeasurableAtFilter volume (nhds t)) hy3_cont.continuousAt).const_add
        (evalAt x₂ (g.pts i.castSucc))
    exact hd.hasDerivWithinAt.congr hdiff.symm (hdiff ht).symm
  · intro i t ht
    let G : ℝ → ℝ := fun s ↦ -g.stageDuration i * (β ^ 2 *
      (evalAt x₂ (g.stageTime i s) - w (g.stageTime i s)) +
      γ * Real.exp (evalAt x₂ (g.stageTime i s)))
    have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
      have hst : ContinuousOn (fun s ↦ evalAt x₂ (g.stageTime i s)) (Set.Icc 0 1) :=
        (continuousOn_evalAt x₂).comp (g.continuous_stageTime i).continuousOn
          fun s hs ↦ g.stageTime_mem_Icc_unit i hs
      have hwt : ContinuousOn (fun s ↦ w (g.stageTime i s)) (Set.Icc 0 1) :=
        hw.comp (g.continuous_stageTime i).continuousOn fun s hs ↦ g.stageTime_mem_Icc_unit i hs
      exact (((hst.sub hwt).const_mul (β ^ 2)).add
        ((Real.continuous_exp.comp_continuousOn hst).const_mul γ)).const_mul _
    let Gext : ℝ → ℝ := fun s ↦ G (Set.projIcc 0 1 zero_le_one s : ℝ)
    have hGext_cont : Continuous Gext :=
      hG_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (Set.projIcc 0 1 zero_le_one s).2
    have hlam_eq : Set.EqOn (fun s ↦ evalAt (lam₂ i) 0 + ∫ r in (0 : ℝ)..s, Gext r)
        (evalAt (lam₂ i)) (Set.Icc (0 : ℝ) 1) := fun s hs ↦ by
      have hftc := integral_gradient_eq_evalAt_sub (lam₂ i) (Set.left_mem_Icc.2 zero_le_one) hs
      have hint_eq : ∫ r in (0 : ℝ)..s, TauCeti.W1p.gradient (lam₂ i) r =
          ∫ r in (0 : ℝ)..s, Gext r := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae_unit : ∀ᵐ r ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
            TauCeti.W1p.gradient (lam₂ i) r = G r := by
          filter_upwards [hode i] with r hr
          simpa only [G, one_mul] using hr
        have hae_ioc : ∀ᵐ r ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
            TauCeti.W1p.gradient (lam₂ i) r = G r := by
          rwa [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        have hae_s := ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs.2) hae_ioc
        rw [ae_restrict_iff' measurableSet_Ioc] at hae_s
        filter_upwards [hae_s] with r hr hr_mem
        have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self
          ((Set.Ioc_subset_Ioc_right hs.2) (Set.uIoc_of_le hs.1 ▸ hr_mem))
        rw [hr (Set.uIoc_of_le hs.1 ▸ hr_mem)]
        simp only [Gext, Set.projIcc_of_mem zero_le_one hr01]
      linarith
    have hsub_01 := stage_Icc_subset_unit_tpbvp g i
    have hy3_cont_stage : ContinuousOn (y₃Stage i) (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) := by
      have hsc : Continuous (g.stageCoord i) := by
        rw [show g.stageCoord i = fun r ↦ (r - g.pts i.castSucc) / g.stageDuration i from
          funext (g.stageCoord_def i)]
        fun_prop
      exact ((continuous_evalAt (lam₂ i)).comp hsc).neg.continuousOn
    refine TauCeti.hasDerivWithinAt_Icc_of_continuousOn hy3_cont_stage
      (continuousOn_rhsF (continuousOn_evalAt x₂ |>.mono hsub_01) (hw.mono hsub_01))
      (fun r hr ↦ ?_) ht
    have hs_mem : g.stageCoord i r ∈ Set.Ioo (0 : ℝ) 1 := (g.stageCoord_mem_Ioo_iff i r).2 hr
    have hd_lam_ext := (intervalIntegral.integral_hasDerivAt_right
      (hGext_cont.intervalIntegrable 0 (g.stageCoord i r))
      (hGext_cont.stronglyMeasurableAtFilter volume (nhds (g.stageCoord i r)))
      hGext_cont.continuousAt).const_add (evalAt (lam₂ i) 0)
    have hnhds : (fun s ↦ evalAt (lam₂ i) 0 + ∫ x in (0 : ℝ)..s, Gext x) =ᶠ[𝓝 (g.stageCoord i r)]
        evalAt (lam₂ i) := by
      filter_upwards [Icc_mem_nhds hs_mem.1 hs_mem.2] with s hs
      exact hlam_eq hs
    have hd_lam : HasDerivAt (evalAt (lam₂ i)) (G (g.stageCoord i r)) (g.stageCoord i r) := by
      have hd' := hd_lam_ext.congr_of_eventuallyEq hnhds.symm
      simpa only [Gext, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hs_mem)] using hd'
    have hcomp := (hd_lam.comp r (g.hasDerivAt_stageCoord i r)).neg
    refine hcomp.congr_deriv ?_
    dsimp only [G]
    rw [g.stageTime_stageCoord, rhsF_def]
    have hτ := g.stageDuration_ne_zero i
    field_simp [hτ]
  · dsimp only [y₃Stage]
    have hsc0 : g.stageCoord 0 0 = 0 := by
      simpa only [Fin.castSucc_zero, g.pts_zero_eq] using g.stageCoord_left (0 : Fin (n + 1))
    rw [hsc0, hbc.1, neg_zero]
  · dsimp only [y₃Stage]
    rw [← g.pts_last_eq, ← Fin.succ_last, g.stageCoord_right, hbc.2, neg_zero]
  · intro j
    dsimp only [y₃Stage]
    have h0 : g.stageCoord j.succ (g.samplePt j) = 0 := by
      rw [g.samplePt_def, g.stageCoord_left]
    have h1 : g.stageCoord j.castSucc (g.samplePt j) = 1 := by
      rw [g.samplePt_eq_pts_castSucc_succ, g.stageCoord_right]
    have hj := hjmp j
    rw [h0, h1]
    simp only [one_div] at hj ⊢
    linarith

/-- **Necessary Condition of Optimality (`\label{theo:tpbvp}`, half-scaled constrained `(P)`
form)**: every minimizer `v` of `halfScaledProblemPObjective` subject to `∫₀¹ exp(v) = 1`
satisfies `IsTPBVPSolution g α β w z (evalAt v) γ` with `z(t) = ∫₀ᵗ exp(evalAt v)`. -/
theorem isTPBVPSolution_of_isHalfScaledConstrainedProblemPSolution {n : ℕ} (hn : 0 < n)
    {g : SampleGrid n} {α : ℝ} (hα : 0 < α) {β : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) {v : DensityW1Inf}
    (hsol : IsHalfScaledConstrainedProblemPSolution g α β w v) :
    ∃ γ : ℝ, IsTPBVPSolution g α β w
      (fun t ↦ ∫ τ in (0 : ℝ)..t, Real.exp (evalAt v τ)) (evalAt v) γ := by
  rw [isHalfScaledConstrainedProblemPSolution_def] at hsol
  rcases hsol with ⟨hv_unit, hv_min⟩
  obtain ⟨x₁, hadm⟩ := exists_x1_isOCPAdmissible_of_hasUnitExpIntegral hv_unit
  have hx1_eq := ((isOCPAdmissible_iff_evalAt x₁ v (TauCeti.W1p.gradient v)).1 hadm).1
  have hocp : IsOCPSolution g α β w x₁ v (TauCeti.W1p.gradient v) := by
    rw [isOCPSolution_def]
    refine ⟨hadm, fun y₁ y₂ q hy_adm ↦ ?_⟩
    rcases (isOCPAdmissible_iff_evalAt y₁ y₂ q).1 hy_adm with ⟨_, hy₂_unit, hq⟩
    rw [← hq,
      ocpObjective_eq_halfScaled_problemPObjective hn.ne' g hα.ne' β hw hv_unit,
      ocpObjective_eq_halfScaled_problemPObjective hn.ne' g hα.ne' β hw hy₂_unit]
    exact mul_le_mul_of_nonneg_left (hv_min y₂ hy₂_unit) (div_pos (Nat.cast_pos.2 hn) hα).le
  obtain ⟨γ, htp⟩ := isTPBVPSolution_of_isOCPSolution hα hw hocp
  exact ⟨γ, isTPBVPSolution_congr_z htp hx1_eq⟩

/-- **Necessary Condition of Optimality (`\label{theo:tpbvp}`, literal constrained `(P)` form)**:
every minimizer `v` of `problemPObjective` subject to `∫₀¹ exp(v) = 1` satisfies
`IsTPBVPSolution g (2 * α) β w z (evalAt v) γ` with jump `-1 / (2 * α)`. -/
theorem isTPBVPSolution_repaired_of_isConstrainedProblemPSolution {n : ℕ} (hn : 0 < n)
    {g : SampleGrid n} {α : ℝ} (hα : 0 < α) {β : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) {v : DensityW1Inf}
    (hsol : IsConstrainedProblemPSolution g α β w v) :
    ∃ γ : ℝ, IsTPBVPSolution g (2 * α) β w
      (fun t ↦ ∫ τ in (0 : ℝ)..t, Real.exp (evalAt v τ)) (evalAt v) γ := by
  rw [isConstrainedProblemPSolution_def] at hsol
  rcases hsol with ⟨hv_unit, hv_min⟩
  have hhalf : IsHalfScaledConstrainedProblemPSolution g (2 * α) β w v := by
    rw [isHalfScaledConstrainedProblemPSolution_def]
    exact ⟨hv_unit, fun u hu ↦ by
      simpa only [halfScaledProblemPObjective_eq_problemPObjective,
        mul_div_cancel_left₀ α two_ne_zero] using hv_min u hu⟩
  exact isTPBVPSolution_of_isHalfScaledConstrainedProblemPSolution hn (by linarith) hw hhalf

private lemma problemPObjective_shift_const {n : ℕ} (hn : n ≠ 0) (g : SampleGrid n) (α β : ℝ)
    (w : ℝ → ℝ) (u : DensityW1Inf) (c : ℝ) :
    problemPObjective g α β (fun t ↦ w t - c) u =
      problemPObjective g α β w (u + TauCeti.W1p.const c) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmean : -(1 / (n : ℝ)) * ∑ i : Fin n, evalAt (u + TauCeti.W1p.const c) (g.samplePt i) =
      -(1 / (n : ℝ)) * (∑ i : Fin n, evalAt u (g.samplePt i)) - c := by
    simp only [evalAt_add, evalAt_const, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn']; ring
  have hlog : Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt (u + TauCeti.W1p.const c) t)) =
      Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt u t)) + c := by
    have hpos := intervalIntegral_exp_pos u
    simp only [evalAt_add, evalAt_const, Real.exp_add, intervalIntegral.integral_mul_const]
    rw [Real.log_mul hpos.ne' (Real.exp_ne_zero c), Real.log_exp]
  have hsq : (fun t ↦ (evalAt (u + TauCeti.W1p.const c) t - w t) ^ 2) =
      fun t ↦ (evalAt u t - (w t - c)) ^ 2 := by
    ext t; simp only [evalAt_add, evalAt_const]; ring
  rw [problemPObjective_def, problemPObjective_def, hmean, hlog, hsq,
    TauCeti.W1p.gradient_add_const]
  ring

/-- **Necessary Condition of Optimality (`\label{theo:tpbvp}`, unconstrained `(P)` form)**: every
unconstrained minimizer `v` of `problemPObjective` satisfies `β² ∫₀¹ (v - w) = 0` and the shifted
Euler–Lagrange BVP with jump `-1 / (2 * α)` and normalized multiplier
`(n / (2 * α)) / ∫₀¹ exp(v)`. -/
theorem isTPBVPSolution_repaired_of_isProblemPSolution {n : ℕ} (hn : 0 < n)
    {g : SampleGrid n} {α : ℝ} (hα : 0 < α) {β : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) {v : DensityW1Inf}
    (hsol : IsProblemPSolution g α β w v) :
    (β ^ 2 * ∫ t in (0 : ℝ)..1, (evalAt v t - w t) = 0) ∧
    (∀ i : Fin (n + 1),
      ContDiffOn ℝ 1 (evalAt v) (Set.Icc (g.pts i.castSucc) (g.pts i.succ))) ∧
    (∀ i : Fin (n + 1), ∀ t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ),
      HasDerivAt (deriv (evalAt v))
        (β ^ 2 * (evalAt v t - w t) +
          (((n : ℝ) / (2 * α)) / ∫ τ in (0 : ℝ)..1, Real.exp (evalAt v τ)) *
            Real.exp (evalAt v t)) t) ∧
    rightDeriv (evalAt v) 0 = 0 ∧
    leftDeriv (evalAt v) 1 = 0 ∧
    ∀ j : Fin n,
      rightDeriv (evalAt v) (g.samplePt j) =
        leftDeriv (evalAt v) (g.samplePt j) - 1 / (2 * α) := by
  have hmean : β ^ 2 * ∫ t in (0 : ℝ)..1, (evalAt v t - w t) = 0 := by
    by_cases hβ : β = 0
    · simp [hβ]
    · set I : ℝ := ∫ t in (0 : ℝ)..1, (evalAt v t - w t)
      have hle := (isProblemPSolution_def g α β w v ▸ hsol) (v + TauCeti.W1p.const (-I))
      rw [problemPObjective_add_const hn.ne' g α β hw v (-I)] at hle
      have hcoeff : 0 < α * β ^ 2 / (n : ℝ) := by positivity
      have hquad : 0 ≤ 2 * (-I) * I + (-I) ^ 2 :=
        nonneg_of_mul_nonneg_right (by linarith) hcoeff
      have hI : I = 0 := (sq_nonpos_iff I).1 (by linarith)
      simp [hI]
  let Iexp : ℝ := ∫ τ in (0 : ℝ)..1, Real.exp (evalAt v τ)
  have hIexp_pos : 0 < Iexp := intervalIntegral_exp_pos v
  let c : ℝ := Real.log Iexp
  let v₀ : DensityW1Inf := v - TauCeti.W1p.const c
  let w₀ : ℝ → ℝ := fun t ↦ w t - c
  have hw₀ : ContinuousOn w₀ (Set.Icc 0 1) := hw.sub continuousOn_const
  have hv₀_eval : evalAt v₀ = fun t ↦ evalAt v t - c := by
    ext t; simp only [v₀, evalAt_sub, evalAt_const]
  have hv₀_unit : HasUnitExpIntegral (evalAt v₀) := by
    rw [hv₀_eval]
    exact hasUnitExpIntegral_sub_log_integral (intervalIntegrable_exp_evalAt v)
  have hv₀_sol : IsConstrainedProblemPSolution g α β w₀ v₀ := by
    rw [isConstrainedProblemPSolution_def]
    refine ⟨hv₀_unit, fun u _ ↦ ?_⟩
    rw [problemPObjective_shift_const hn.ne' g α β w v₀ c,
      problemPObjective_shift_const hn.ne' g α β w u c]
    have hv_eq : v₀ + TauCeti.W1p.const c = v := sub_add_cancel v _
    rw [hv_eq]
    exact (isProblemPSolution_def g α β w v ▸ hsol) (u + TauCeti.W1p.const c)
  obtain ⟨γ₀, htp₀⟩ := isTPBVPSolution_repaired_of_isConstrainedProblemPSolution hn hα hw₀ hv₀_sol
  have hγ₀ : γ₀ = (n : ℝ) / (2 * α) := by
    obtain ⟨_, hy₀⟩ := (isTPBVPSolution_iff_exists_isFirstOrderTPBVPSolution hw₀).1 htp₀
    have h1 := gamma_eq_of_isFirstOrderTPBVPSolution hy₀ hw₀
    have hsub_eq : (fun τ ↦ evalAt v₀ τ - w₀ τ) = fun τ ↦ evalAt v τ - w τ := by
      ext τ; rw [hv₀_eval]; simp only [w₀]; ring
    rw [hsub_eq, hmean, sub_zero] at h1
    exact h1
  rcases isTPBVPSolution_iff.1 htp₀ with ⟨_, _, _, _, _, hv₀C1, hv₀_ode, hv₀0, hv₀1, hv₀_jmp⟩
  have hv_eq : evalAt v = fun t ↦ evalAt v₀ t + c := by
    ext t; rw [hv₀_eval]; ring
  have hderiv_eq : deriv (evalAt v) = deriv (evalAt v₀) := by
    ext s; rw [hv_eq, deriv_add_const]
  refine ⟨hmean, fun i ↦ ?_, fun i t ht ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
  · rw [hv_eq]
    exact (hv₀C1 i).add contDiffOn_const
  · rw [hderiv_eq]
    have hd := hv₀_ode i t ht
    refine hd.congr_deriv ?_
    rw [hγ₀, hv₀_eval]
    have hexp : Real.exp (evalAt v t - c) = Real.exp (evalAt v t) / Iexp := by
      rw [Real.exp_sub, Real.exp_log hIexp_pos]
    simp only [w₀, hexp]
    ring
  · rw [hv_eq, rightDeriv_add_const, hv₀0]
  · rw [hv_eq, leftDeriv_add_const, hv₀1]
  · rw [hv_eq, rightDeriv_add_const, leftDeriv_add_const, hv₀_jmp j]

/-! ### 4. Smoothness and Jumps of the Density Estimator -/

/-- Along any solution of `(tpbvp1)–(tpbvp2)`, the density estimator `estimatedDensity v` is
continuous on `[0, 1]`. -/
theorem continuousOn_estimatedDensity_of_isTPBVPSolution {n : ℕ} {g : SampleGrid n}
    {α β γ : ℝ} {w z v : ℝ → ℝ} (hsol : IsTPBVPSolution g α β w z v γ) :
    ContinuousOn (estimatedDensity v) (Set.Icc 0 1) :=
  continuousOn_estimatedDensity (isTPBVPSolution_iff.1 hsol).2.1

/-- Along any solution of `(tpbvp1)–(tpbvp2)`, the density estimator `estimatedDensity v` is `C¹`
on each closed stage `[t_i, t_{i+1}]`. -/
theorem contDiffOn_estimatedDensity_stage_of_isTPBVPSolution {n : ℕ} {g : SampleGrid n}
    {α β γ : ℝ} {w z v : ℝ → ℝ} (hsol : IsTPBVPSolution g α β w z v γ) (i : Fin (n + 1)) :
    ContDiffOn ℝ 1 (estimatedDensity v) (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) := by
  have hvC1 := (isTPBVPSolution_iff.1 hsol).2.2.2.2.2.1 i
  have hfun : estimatedDensity v =
      fun t ↦ Real.exp (v t) / ∫ τ in (0 : ℝ)..1, Real.exp (v τ) :=
    funext (estimatedDensity_def v)
  rw [hfun]
  exact (Real.contDiff_exp.comp_contDiffOn hvC1).div_const _

/-- When `α ≠ 0`, `estimatedDensity v` is not differentiable at any interior sample point
`g.samplePt j`. -/
theorem not_differentiableAt_estimatedDensity_of_isTPBVPSolution {n : ℕ} {g : SampleGrid n}
    {α β γ : ℝ} {w z v : ℝ → ℝ} (hsol : IsTPBVPSolution g α β w z v γ)
    (hα : α ≠ 0) (j : Fin n) :
    ¬ DifferentiableAt ℝ (estimatedDensity v) (g.samplePt j) := by
  rcases isTPBVPSolution_iff.1 hsol with
    ⟨hz_cont, hv_cont, hz_deriv, hz0, hz1, hvC1, _, _, _, hjmp⟩
  have hint_exp : IntervalIntegrable (fun τ ↦ Real.exp (v τ)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn hv_cont).intervalIntegrable_of_Icc zero_le_one
  have hunit : HasUnitExpIntegral v := by
    rw [hasUnitExpIntegral_iff, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hz_cont (fun t ht ↦ (hz_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)) hint_exp, hz1, hz0, sub_zero]
  have hdens : estimatedDensity v = fun t ↦ Real.exp (v t) :=
    funext (estimatedDensity_eq_exp_of_hasUnitExpIntegral hunit)
  rw [hdens]
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hleft_v : HasDerivWithinAt v (leftDeriv v (g.samplePt j)) (Set.Iic (g.samplePt j))
      (g.samplePt j) := by
    have hlt : g.pts j.castSucc.castSucc < g.pts j.castSucc.succ :=
      g.strictMono j.castSucc.castSucc_lt_succ
    have hv_diff : HasDerivWithinAt v
        (derivWithin v (Set.Icc (g.pts j.castSucc.castSucc) (g.pts j.castSucc.succ))
          (g.samplePt j))
        (Set.Icc (g.pts j.castSucc.castSucc) (g.pts j.castSucc.succ)) (g.samplePt j) :=
      ((hvC1 j.castSucc).differentiableOn one_ne_zero (g.samplePt j) (by
        rw [g.samplePt_eq_pts_castSucc_succ]; exact Set.right_mem_Icc.2 hlt.le)).hasDerivWithinAt
    rw [g.samplePt_eq_pts_castSucc_succ, derivWithin_Icc_right_eq_leftDeriv v hlt] at hv_diff
    rw [g.samplePt_eq_pts_castSucc_succ]
    exact hasDerivWithinAt_Iic_of_Icc hlt hv_diff
  have hright_v : HasDerivWithinAt v (rightDeriv v (g.samplePt j)) (Set.Ici (g.samplePt j))
      (g.samplePt j) := by
    have hlt : g.pts j.succ.castSucc < g.pts j.succ.succ :=
      g.strictMono j.succ.castSucc_lt_succ
    have hv_diff : HasDerivWithinAt v
        (derivWithin v (Set.Icc (g.pts j.succ.castSucc) (g.pts j.succ.succ)) (g.samplePt j))
        (Set.Icc (g.pts j.succ.castSucc) (g.pts j.succ.succ)) (g.samplePt j) :=
      ((hvC1 j.succ).differentiableOn one_ne_zero (g.samplePt j)
        (by rw [g.samplePt_def]; exact Set.left_mem_Icc.2 hlt.le)).hasDerivWithinAt
    rw [g.samplePt_def, derivWithin_Icc_left_eq_rightDeriv v hlt] at hv_diff
    rw [g.samplePt_def]
    exact hasDerivWithinAt_Ici_of_Icc hlt hv_diff
  have hleft_exp : HasDerivWithinAt (fun t ↦ Real.exp (v t))
      (Real.exp (v (g.samplePt j)) * leftDeriv v (g.samplePt j)) (Set.Iic (g.samplePt j))
      (g.samplePt j) :=
    (Real.hasDerivAt_exp (v (g.samplePt j))).comp_hasDerivWithinAt (g.samplePt j) hleft_v
  have hright_exp : HasDerivWithinAt (fun t ↦ Real.exp (v t))
      (Real.exp (v (g.samplePt j)) * rightDeriv v (g.samplePt j)) (Set.Ici (g.samplePt j))
      (g.samplePt j) :=
    (Real.hasDerivAt_exp (v (g.samplePt j))).comp_hasDerivWithinAt (g.samplePt j) hright_v
  have heq_l : deriv (fun t ↦ Real.exp (v t)) (g.samplePt j) =
      Real.exp (v (g.samplePt j)) * leftDeriv v (g.samplePt j) := by
    rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
      hleft_exp.derivWithin (uniqueDiffWithinAt_Iic _)]
  have heq_r : deriv (fun t ↦ Real.exp (v t)) (g.samplePt j) =
      Real.exp (v (g.samplePt j)) * rightDeriv v (g.samplePt j) := by
    rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
      hright_exp.derivWithin (uniqueDiffWithinAt_Ici _)]
  have heq_deriv : rightDeriv v (g.samplePt j) = leftDeriv v (g.samplePt j) :=
    mul_left_cancel₀ (Real.exp_ne_zero _) (heq_r.symm.trans heq_l)
  have hj := hjmp j
  rw [heq_deriv] at hj
  exact one_div_ne_zero hα (by linarith)

/-- As `α → ∞`, the control/slope jump magnitude `1 / α` tends to `0`. -/
theorem tendsto_jump_atTop_alpha :
    Filter.Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) Filter.atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_inv_atTop_zero

/-- As `α → 0⁺`, the jump magnitude `1 / α` tends to `+∞`. -/
theorem tendsto_jump_nhdsGT_zero_alpha :
    Filter.Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) (𝓝[>] 0) Filter.atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero

/-! ### 5. Multiplier Identity and Asymptotics -/

/-- **Parameter Identity**: along any solution of `(tpbvp1)–(tpbvp2)` with
`w` continuous on `[0, 1]`, `γ = n / α - β² ∫₀¹ (v(τ) - w(τ)) dτ`. -/
theorem gamma_eq_of_isTPBVPSolution {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w z v : ℝ → ℝ} (hsol : IsTPBVPSolution g α β w z v γ)
    (hw : ContinuousOn w (Set.Icc 0 1)) :
    γ = (n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (v τ - w τ) := by
  obtain ⟨_, hy⟩ := (isTPBVPSolution_iff_exists_isFirstOrderTPBVPSolution hw).1 hsol
  exact gamma_eq_of_isFirstOrderTPBVPSolution hy hw

/-- **Asymptotic Relative Ratio**: if `|∫₀¹ (v_n - w_n)|` remains uniformly
bounded for large `n`, then the relative ratio `α * γ_n / n` converges to `1` as `n → ∞`. -/
theorem tendsto_relativeGammaError {g : (n : ℕ) → SampleGrid n} {α β : ℝ} (hα : 0 < α)
    {w z v : ℕ → ℝ → ℝ} {γ : ℕ → ℝ}
    (hsol : ∀ n : ℕ, IsTPBVPSolution (g n) α β (w n) (z n) (v n) (γ n))
    (hw : ∀ n : ℕ, ContinuousOn (w n) (Set.Icc 0 1))
    (hbound : ∃ N : ℕ, ∃ M : ℝ, ∀ n ≥ N, |∫ τ in (0 : ℝ)..1, (v n τ - w n τ)| ≤ M) :
    Filter.Tendsto (fun n : ℕ ↦ α * γ n / (n : ℝ)) Filter.atTop (𝓝 1) := by
  obtain ⟨N, M, hM⟩ := hbound
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (|α| * β ^ 2 * M) / (n : ℝ)) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := |α| * β ^ 2 * M)).mul
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' ?_ ?_ hzero)
  · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hγ := gamma_eq_of_isTPBVPSolution (hsol n) (hw n)
    have hdiff : α * γ n / (n : ℝ) - 1 =
        -(α * β ^ 2 * (∫ τ in (0 : ℝ)..1, (v n τ - w n τ))) / (n : ℝ) := by
      rw [hγ]
      have hα_ne : α ≠ 0 := hα.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hα_ne, hn_ne]
      ring
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg β), abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM n hnN) (mul_nonneg (abs_nonneg α) (sq_nonneg β)))
      hn_pos.le

/-! ### 6. Order Reduction and Non-Vacuity Witness -/

/-- Recursive integration constants `C_i` for the reduced first-order equation in
`\label{theo:reduction}`. -/
@[expose] def orderReductionConst {n : ℕ} (g : SampleGrid n) (α β γ : ℝ) (v : ℝ → ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.induction (-β ^ 2 * (v 0) ^ 2 - 2 * γ * Real.exp (v 0))
    (fun j prev ↦ prev - (2 / α) * leftDeriv v (g.samplePt j) + 1 / α ^ 2)

theorem orderReductionConst_def {n : ℕ} (g : SampleGrid n) (α β γ : ℝ) (v : ℝ → ℝ)
    (i : Fin (n + 1)) :
    orderReductionConst g α β γ v i =
      Fin.induction (-β ^ 2 * (v 0) ^ 2 - 2 * γ * Real.exp (v 0))
        (fun j prev ↦ prev - (2 / α) * leftDeriv v (g.samplePt j) + 1 / α ^ 2) i := rfl

@[simp, grind =] theorem orderReductionConst_zero {n : ℕ} (g : SampleGrid n) (α β γ : ℝ)
    (v : ℝ → ℝ) :
    orderReductionConst g α β γ v 0 = -β ^ 2 * (v 0) ^ 2 - 2 * γ * Real.exp (v 0) := rfl

@[simp, grind =] theorem orderReductionConst_succ {n : ℕ} (g : SampleGrid n) (α β γ : ℝ)
    (v : ℝ → ℝ) (j : Fin n) :
    orderReductionConst g α β γ v j.succ =
      orderReductionConst g α β γ v j.castSucc -
        (2 / α) * leftDeriv v (g.samplePt j) + 1 / α ^ 2 := by
  rw [orderReductionConst_def, orderReductionConst_def]
  exact Fin.induction_succ (motive := fun _ ↦ ℝ)
    (-β ^ 2 * (v 0) ^ 2 - 2 * γ * Real.exp (v 0))
    (fun k prev ↦ prev - (2 / α) * leftDeriv v (g.samplePt k) + 1 / α ^ 2) j

private lemma stage_first_integral_const {n : ℕ} {g : SampleGrid n} {β γ : ℝ}
    {w v : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = 0)
    (hvC1 : ∀ i : Fin (n + 1), ContDiffOn ℝ 1 v (Set.Icc (g.pts i.castSucc) (g.pts i.succ)))
    (hv_ode : ∀ i : Fin (n + 1), ∀ t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ),
      HasDerivAt (deriv v) (β ^ 2 * (v t - w t) + γ * Real.exp (v t)) t)
    (i : Fin (n + 1)) :
    ∀ t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ),
      (derivWithin v (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) t) ^ 2 -
        β ^ 2 * (v t) ^ 2 - 2 * γ * Real.exp (v t) =
      (rightDeriv v (g.pts i.castSucc)) ^ 2 -
        β ^ 2 * (v (g.pts i.castSucc)) ^ 2 - 2 * γ * Real.exp (v (g.pts i.castSucc)) := by
  intro t ht
  have hlt := g.strictMono i.castSucc_lt_succ
  let sIcc := Set.Icc (g.pts i.castSucc) (g.pts i.succ)
  let y₃ := derivWithin v sIcc
  let F : ℝ → ℝ := fun r ↦ (y₃ r) ^ 2 - β ^ 2 * (v r) ^ 2 - 2 * γ * Real.exp (v r)
  have hy₃_cont : ContinuousOn y₃ sIcc :=
    (hvC1 i).continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hv_cont : ContinuousOn v sIcc := (hvC1 i).continuousOn
  have hF_cont : ContinuousOn F sIcc :=
    ((hy₃_cont.pow 2).sub ((hv_cont.pow 2).const_mul (β ^ 2))).sub
      ((Real.continuous_exp.comp_continuousOn hv_cont).const_mul (2 * γ))
  have hF_deriv : ∀ r ∈ Set.Ioo (g.pts i.castSucc) t, HasDerivAt F 0 r := fun r hr ↦ by
    have hr_stage : r ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ) := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hr_01 : r ∈ Set.Icc (0 : ℝ) 1 :=
      stage_Icc_subset_unit_tpbvp g i (Set.Ioo_subset_Icc_self hr_stage)
    have hv_r : HasDerivAt v (y₃ r) r :=
      (((hvC1 i).differentiableOn one_ne_zero r
        (Set.Ioo_subset_Icc_self hr_stage)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds hr_stage.1 hr_stage.2)
    have heq : y₃ =ᶠ[𝓝 r] deriv v := by
      filter_upwards [isOpen_Ioo.mem_nhds hr_stage] with s hs
      exact derivWithin_Icc_eq_deriv_of_mem_Ioo v hs
    have hy₃_r : HasDerivAt y₃ (β ^ 2 * v r + γ * Real.exp (v r)) r := by
      have hd := (hv_ode i r hr_stage).congr_of_eventuallyEq heq
      rwa [hw r hr_01, sub_zero] at hd
    have h1 := hy₃_r.fun_pow 2
    have h2 := (hv_r.fun_pow 2).const_mul (β ^ 2)
    have h3 := hv_r.exp.const_mul (2 * γ)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hF_cont.mono (Set.Icc_subset_Icc_right ht.2)) hF_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  have hF_eq : F t = F (g.pts i.castSucc) := by linarith
  dsimp only [F, y₃, sIcc] at hF_eq
  rwa [derivWithin_Icc_left_eq_rightDeriv v hlt] at hF_eq

/-- **Order Reduction (`\label{theo:reduction}`, forward direction)**: when `w = 0` on `[0, 1]`,
any solution of `(tpbvp1)–(tpbvp2)` satisfies the reduced-order equation `\label{reduced}` on each
half-open stage `[t_i, t_{i+1})` together with `leftDeriv v 1 = 0`. -/
theorem reduced_ode_of_isTPBVPSolution {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w z v : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = 0)
    (hsol : IsTPBVPSolution g α β w z v γ) :
    (∀ i : Fin (n + 1), ∀ t ∈ Set.Ico (g.pts i.castSucc) (g.pts i.succ),
      (rightDeriv v t) ^ 2 =
        β ^ 2 * (v t) ^ 2 + 2 * γ * Real.exp (v t) + orderReductionConst g α β γ v i) ∧
    leftDeriv v 1 = 0 := by
  rcases isTPBVPSolution_iff.1 hsol with ⟨_, _, _, _, _, hvC1, hv_ode, hv0, hv1, hjmp⟩
  have hconst : ∀ i : Fin (n + 1),
      (rightDeriv v (g.pts i.castSucc)) ^ 2 -
        β ^ 2 * (v (g.pts i.castSucc)) ^ 2 - 2 * γ * Real.exp (v (g.pts i.castSucc)) =
      orderReductionConst g α β γ v i := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [Fin.castSucc_zero, g.pts_zero_eq, hv0, orderReductionConst_zero]
      ring
    | succ j ih =>
      have hlt_j := g.strictMono j.castSucc.castSucc_lt_succ
      have hstage := stage_first_integral_const hw hvC1 hv_ode j.castSucc (g.pts j.castSucc.succ)
        (Set.right_mem_Icc.2 hlt_j.le)
      rw [derivWithin_Icc_right_eq_leftDeriv v hlt_j] at hstage
      have hleft_sq : (leftDeriv v (g.samplePt j)) ^ 2 =
          β ^ 2 * (v (g.samplePt j)) ^ 2 + 2 * γ * Real.exp (v (g.samplePt j)) +
            orderReductionConst g α β γ v j.castSucc := by
        rw [g.samplePt_eq_pts_castSucc_succ]; linarith
      have hj_eq : g.pts j.succ.castSucc = g.samplePt j := (g.samplePt_def j).symm
      rw [hj_eq, hjmp j, orderReductionConst_succ]
      have hexp : (leftDeriv v (g.samplePt j) - 1 / α) ^ 2 =
          (leftDeriv v (g.samplePt j)) ^ 2 -
            (2 / α) * leftDeriv v (g.samplePt j) + 1 / α ^ 2 := by ring
      rw [hexp, hleft_sq]
      ring
  refine ⟨fun i t ht ↦ ?_, hv1⟩
  have hlt := g.strictMono i.castSucc_lt_succ
  have hstage := stage_first_integral_const hw hvC1 hv_ode i t (Set.Ico_subset_Icc_self ht)
  have hr_eq : rightDeriv v t =
      derivWithin v (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact (derivWithin_Icc_left_eq_rightDeriv v hlt).symm
    · have hdiff : DifferentiableAt ℝ v t :=
        ((hvC1 i).differentiableOn one_ne_zero t (Set.Ico_subset_Icc_self ht)).differentiableAt
          (Icc_mem_nhds hgt ht.2)
      rw [derivWithin_Icc_eq_deriv_of_mem_Ioo v ⟨hgt, ht.2⟩,
        rightDeriv_eq_deriv_of_hasDerivAt hdiff.hasDerivAt]
  rw [hr_eq]
  linarith [hconst i]

/-- **Order Reduction (`\label{theo:reduction}`, sharp repaired equivalence)**: when `w = 0` on
`[0, 1]`, under interior `C²` regularity, closed-stage `C¹` regularity, prescribed jump signs at
sample points, and dense non-vanishing of `deriv v` on each open stage `(t_i, t_{i+1})`,
`IsTPBVPSolution` is equivalent to the reduced-order system `\label{reduced}` with
`leftDeriv v 1 = 0`. -/
theorem isTPBVPSolution_iff_reduced_of_nondegenerate {n : ℕ} {g : SampleGrid n} {α β : ℝ}
    {w z v : ℝ → ℝ} {γ : ℝ} (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = 0)
    (hz_cont : ContinuousOn z (Set.Icc 0 1)) (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hz_ode : (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (Real.exp (v t)) (Set.Icc 0 1) t) ∧
      z 0 = 0 ∧ z 1 = 1)
    (hvC1 : ∀ i : Fin (n + 1), ContDiffOn ℝ 1 v (Set.Icc (g.pts i.castSucc) (g.pts i.succ)))
    (hvC2 : ∀ i : Fin (n + 1), ContDiffOn ℝ 2 v (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)))
    (hjump : ∀ j : Fin n, rightDeriv v (g.samplePt j) = leftDeriv v (g.samplePt j) - 1 / α)
    (hdense : ∀ i : Fin (n + 1), Set.Ioo (g.pts i.castSucc) (g.pts i.succ) ⊆
      closure {t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ) | deriv v t ≠ 0}) :
    IsTPBVPSolution g α β w z v γ ↔
      (∀ i : Fin (n + 1), ∀ t ∈ Set.Ico (g.pts i.castSucc) (g.pts i.succ),
        (rightDeriv v t) ^ 2 =
          β ^ 2 * (v t) ^ 2 + 2 * γ * Real.exp (v t) + orderReductionConst g α β γ v i) ∧
      leftDeriv v 1 = 0 := by
  constructor
  · exact reduced_ode_of_isTPBVPSolution hw
  · rintro ⟨hred, hv1⟩
    refine isTPBVPSolution_iff.2 ⟨hz_cont, hv_cont, hz_ode.1, hz_ode.2.1, hz_ode.2.2,
      hvC1, fun i t ht ↦ ?_, ?_, hv1, hjump⟩
    · have hd1 : ContDiffOn ℝ 1 (deriv v) (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)) :=
        (hvC2 i).deriv_of_isOpen isOpen_Ioo (by norm_num)
      have hres_cont : ContinuousOn
          (fun r ↦ deriv (deriv v) r - (β ^ 2 * v r + γ * Real.exp (v r)))
          (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)) := by
        have hd2_cont := hd1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
        have hv_stage := hv_cont.mono ((stage_Icc_subset_unit_tpbvp g i).trans'
          Set.Ioo_subset_Icc_self)
        exact hd2_cont.sub ((hv_stage.const_mul (β ^ 2)).add
          ((Real.continuous_exp.comp_continuousOn hv_stage).const_mul γ))
      let D : Set ℝ := {s ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ) | deriv v s ≠ 0}
      have hD_zero : ∀ s ∈ D,
          deriv (deriv v) s - (β ^ 2 * v s + γ * Real.exp (v s)) = 0 := by
        rintro s ⟨hs, hne⟩
        have hv_s : HasDerivAt v (deriv v s) s :=
          ((hvC1 i).differentiableOn one_ne_zero s (Set.Ioo_subset_Icc_self hs)).differentiableAt
            (Icc_mem_nhds hs.1 hs.2) |>.hasDerivAt
        have hdv_s : HasDerivAt (deriv v) (deriv (deriv v) s) s :=
          (hd1.differentiableOn one_ne_zero s hs).differentiableAt
            (isOpen_Ioo.mem_nhds hs) |>.hasDerivAt
        have hlhs : HasDerivAt (fun r ↦ (deriv v r) ^ 2)
            (2 * deriv v s * deriv (deriv v) s) s := by
          refine (hdv_s.fun_pow 2).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        have hrhs : HasDerivAt
            (fun r ↦ β ^ 2 * (v r) ^ 2 + 2 * γ * Real.exp (v r) +
              orderReductionConst g α β γ v i)
            (2 * deriv v s * (β ^ 2 * v s + γ * Real.exp (v s))) s := by
          have hsq := (hv_s.fun_pow 2).const_mul (β ^ 2)
          have hexp := hv_s.exp.const_mul (2 * γ)
          refine ((hsq.add hexp).add_const _).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        have heq_on : (fun r ↦ β ^ 2 * (v r) ^ 2 + 2 * γ * Real.exp (v r) +
              orderReductionConst g α β γ v i) =ᶠ[𝓝 s] fun r ↦ (deriv v r) ^ 2 := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
          have hv_r : HasDerivAt v (deriv v r) r :=
            ((hvC1 i).differentiableOn one_ne_zero r
              (Set.Ioo_subset_Icc_self hr)).differentiableAt
              (Icc_mem_nhds hr.1 hr.2) |>.hasDerivAt
          rw [← rightDeriv_eq_deriv_of_hasDerivAt hv_r]
          exact (hred i r (Set.Ioo_subset_Ico_self hr)).symm
        have hderiv_eq := hlhs.unique (hrhs.congr_of_eventuallyEq heq_on.symm)
        have hprod : 2 * deriv v s * (deriv (deriv v) s - (β ^ 2 * v s + γ * Real.exp (v s))) = 0 :=
          by linarith
        exact (mul_eq_zero.1 hprod).resolve_left (mul_ne_zero two_ne_zero hne)
      have hres_zero : deriv (deriv v) t - (β ^ 2 * v t + γ * Real.exp (v t)) = 0 := by
        have hne_bot : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense i ht)
        have hlim1 : Filter.Tendsto
            (fun r ↦ deriv (deriv v) r - (β ^ 2 * v r + γ * Real.exp (v r)))
            (𝓝[D] t) (𝓝 (deriv (deriv v) t - (β ^ 2 * v t + γ * Real.exp (v t)))) :=
          (hres_cont.continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Filter.Tendsto
            (fun r ↦ deriv (deriv v) r - (β ^ 2 * v r + γ * Real.exp (v r)))
            (𝓝[D] t) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hD_zero s hs).symm)
        exact tendsto_nhds_unique hlim1 hlim0
      have hdv_t : HasDerivAt (deriv v) (deriv (deriv v) t) t :=
        (hd1.differentiableOn one_ne_zero t ht).differentiableAt
          (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt
      have ht_01 : t ∈ Set.Icc (0 : ℝ) 1 :=
        stage_Icc_subset_unit_tpbvp g i (Set.Ioo_subset_Icc_self ht)
      rw [hw t ht_01, sub_zero]
      exact hdv_t.congr_deriv (by linarith)
    · have h0_mem : (0 : ℝ) ∈ Set.Ico (g.pts (0 : Fin (n + 1)).castSucc)
          (g.pts (0 : Fin (n + 1)).succ) := by
        rw [Fin.castSucc_zero, g.pts_zero_eq]
        exact ⟨le_rfl, g.pts_zero_eq ▸ g.strictMono (0 : Fin (n + 1)).castSucc_lt_succ⟩
      have hsq := hred 0 0 h0_mem
      rw [orderReductionConst_zero] at hsq
      exact sq_eq_zero_iff.1 (by linarith)

/-- Concrete non-vacuity witness for `IsTPBVPSolution` (`n = 0`, `α = 1`, `β = 0`, `w = 0`,
`z = id`, `v = 0`, `γ = 0`). -/
theorem isTPBVPSolution_zero :
    IsTPBVPSolution (SampleGrid.uniform 0) 1 0 0 id 0 0 := by
  exact (isTPBVPSolution_iff_exists_isFirstOrderTPBVPSolution continuousOn_const).2
    ⟨fun _ _ ↦ 0, isFirstOrderTPBVPSolution_zero⟩

end Papers.arxiv_2510_00835
