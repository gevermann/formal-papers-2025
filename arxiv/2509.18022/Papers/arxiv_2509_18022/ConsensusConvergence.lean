module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, "Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion", arXiv:2509.18022 (v1),
https://arxiv.org/abs/2509.18022v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18022/README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2509_18022.ConsensusTracking

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Matrix-Exponential Solution, Quantitative Decay, and Asymptotic Consensus Tracking

Formalization of closed-form matrix-exponential solutions for linear error ODEs `E'(t) = -K E(t)`,
quantitative quadratic exponential decay on compact intervals, uniform quadratic coercivity of
positive-definite gain families, infinite-horizon leader-follower consensus tracking under Hurwitz,
coercive, and positive-definite gain matrices, and an unconditional non-degenerate three-agent
global-in-time DNDI consensus witness for Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman
Renganathan, *Cooperative missile guidance design using Distributed Nonlinear Dynamic Inversion*
(`arXiv:2509.18022v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_18022.eq_exp_neg_smul_mulVec_of_hasDerivAt_on_Icc`,
  `Papers.arxiv_2509_18022.eq_exp_neg_smul_mulVec_of_hasDerivAt`:
  exact matrix-exponential closed-form solution on `[0, T]` and globally on `ℝ`.
- `Papers.arxiv_2509_18022.dotProduct_self_le_exp_of_hasDerivAt_on_Icc`,
  `Papers.arxiv_2509_18022.exists_pos_coercive_of_posDef`:
  quantitative quadratic exponential decay on compact intervals and uniform positive coercivity
  of finite families of positive-definite gain matrices.
- `Papers.arxiv_2509_18022.achievesConsensusTracking_of_tendsto_consensusTrackingError`,
  `Papers.arxiv_2509_18022.achievesConsensusTracking_of_isHurwitzStable`,
  `Papers.arxiv_2509_18022.achievesConsensusTracking_of_coercive`,
  `Papers.arxiv_2509_18022.achievesConsensusTracking_of_posDef`:
  infinite-horizon leader-follower consensus tracking from vanishing consensus errors and under
  Hurwitz, uniformly coercive, and positive-definite gain matrices.
- `Papers.arxiv_2509_18022.three_agent_global_dndi_consensus_witness`:
  unconditional non-degenerate global-in-time witness on a sparse connected three-agent path graph
  with single-node leader pinning and a time-varying leader trajectory.

## Source correspondence

- Section 2.1 of `main.tex` (Consensus tracking of multi-agent
  systems):
  `Papers.arxiv_2509_18022.achievesConsensusTracking_of_tendsto_consensusTrackingError`,
  `Papers.arxiv_2509_18022.achievesConsensusTracking_of_isHurwitzStable`,
  `Papers.arxiv_2509_18022.achievesConsensusTracking_of_coercive`,
  `Papers.arxiv_2509_18022.achievesConsensusTracking_of_posDef`.
- Section 4 of `main.tex` (`\eqref{ly4}`, `\eqref{cont_cons_di}`):
  `Papers.arxiv_2509_18022.eq_exp_neg_smul_mulVec_of_hasDerivAt_on_Icc`,
  `Papers.arxiv_2509_18022.eq_exp_neg_smul_mulVec_of_hasDerivAt`,
  `Papers.arxiv_2509_18022.dotProduct_self_le_exp_of_hasDerivAt_on_Icc`,
  `Papers.arxiv_2509_18022.exists_pos_coercive_of_posDef`,
  `Papers.arxiv_2509_18022.three_agent_global_dndi_consensus_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_18022

open Filter Matrix
open scoped Matrix Topology

/-! ### 5. Matrix-Exponential Solution, Quantitative Decay, and Asymptotic Consensus Tracking -/

section ExponentialAndConvergence

section MatrixODE

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma hasDerivAt_exp_smul_mulVec_zero
    {K : Matrix κ κ ℝ} {E : ℝ → κ → ℝ} {s : ℝ}
    (hEs : HasDerivAt E (-(K *ᵥ E s)) s) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (τ • K) *ᵥ E τ) 0 s := by
  rw [hasDerivAt_pi]
  intro r
  open scoped Matrix.Norms.Operator in
  let entryCLM (a b : κ) : Matrix κ κ ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  open scoped Matrix.Norms.Operator in
  have hM_entry : ∀ b : κ, HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • K) r b)
      ((NormedSpace.exp (s • K) * K) r b) s := fun b ↦
    (entryCLM r b).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (𝕂 := ℝ) K s)
  have hE_coord : ∀ b : κ, HasDerivAt (fun τ ↦ E τ b) (-(K *ᵥ E s) b) s :=
    fun b ↦ (hasDerivAt_pi.mp hEs) b
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
    (hM_entry b).fun_mul (hE_coord b)
  refine hsum.congr_deriv ?_
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
    mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
  have hswap : (∑ x : κ, ∑ x_1 : κ, NormedSpace.exp (s • K) r x_1 * K x_1 x * E s x) =
      ∑ x : κ, NormedSpace.exp (s • K) r x * ∑ x_1 : κ, K x x_1 * E s x_1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
  rw [hswap, add_neg_cancel]

/-- **Exact matrix-exponential solution on `[0, T]`**: if `0 ≤ T` and `E : ℝ → κ → ℝ` satisfies
`E'(t) = -K E(t)` at every `t ∈ Set.Icc 0 T`, then `E(t) = exp(-t • K) *ᵥ E(0)` for all
`t ∈ Set.Icc 0 T`. -/
theorem eq_exp_neg_smul_mulVec_of_hasDerivAt_on_Icc
    {K : Matrix κ κ ℝ} {E : ℝ → κ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (-(K *ᵥ E t)) t) :
    ∀ t ∈ Set.Icc 0 T, E t = NormedSpace.exp (-t • K) *ᵥ E 0 := by
  let g : ℝ → κ → ℝ := fun s ↦ NormedSpace.exp (s • K) *ᵥ E s
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  intro t ht
  have hnorm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hasDerivAt_exp_smul_mulVec_zero (hE s hs)).hasDerivWithinAt)
      (fun _ _ ↦ by rw [norm_zero]) h0_mem ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  have hg0 : g 0 = E 0 := by
    dsimp only [g]
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [hg0] at hnorm
  calc E t = (NormedSpace.exp (-(t • K)) * NormedSpace.exp (t • K)) *ᵥ E t := by
        rw [Matrix.exp_neg_mul_exp, Matrix.one_mulVec]
    _ = NormedSpace.exp (-t • K) *ᵥ g t := by rw [neg_smul, Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (-t • K) *ᵥ E 0 := by rw [hnorm]

/-- **Global matrix-exponential solution on `ℝ`**: if `E : ℝ → κ → ℝ` satisfies `E'(t) = -K E(t)`
for all `t : ℝ`, then `E(t) = exp(-t • K) *ᵥ E(0)` for all `t : ℝ`. -/
theorem eq_exp_neg_smul_mulVec_of_hasDerivAt
    {K : Matrix κ κ ℝ} {E : ℝ → κ → ℝ}
    (hE : ∀ t, HasDerivAt E (-(K *ᵥ E t)) t) (t : ℝ) :
    E t = NormedSpace.exp (-t • K) *ᵥ E 0 := by
  let g : ℝ → κ → ℝ := fun s ↦ NormedSpace.exp (s • K) *ᵥ E s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ hasDerivAt_exp_smul_mulVec_zero (hE s)
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = E 0 := by
    dsimp only [g]
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [hg0] at hconst
  calc E t = (NormedSpace.exp (-(t • K)) * NormedSpace.exp (t • K)) *ᵥ E t := by
        rw [Matrix.exp_neg_mul_exp, Matrix.one_mulVec]
    _ = NormedSpace.exp (-t • K) *ᵥ g t := by rw [neg_smul, Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (-t • K) *ᵥ E 0 := by rw [hconst]

omit [DecidableEq κ] in
/-- **Quantitative quadratic exponential decay on `[0, T]`**: if `0 ≤ T`, `K` satisfies the
quadratic lower bound `∀ v, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)`, and `E'(t) = -K E(t)` on
`Set.Icc 0 T`, then `E t ⬝ᵥ E t ≤ Real.exp (-(2 * μ * t)) * (E 0 ⬝ᵥ E 0)` for all
`t ∈ Set.Icc 0 T`. -/
theorem dotProduct_self_le_exp_of_hasDerivAt_on_Icc
    {K : Matrix κ κ ℝ} {E : ℝ → κ → ℝ} {μ T : ℝ} (hT : 0 ≤ T)
    (hK : ∀ v : κ → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v))
    (hE : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (-(K *ᵥ E t)) t) :
    ∀ t ∈ Set.Icc 0 T, E t ⬝ᵥ E t ≤ Real.exp (-(2 * μ * t)) * (E 0 ⬝ᵥ E 0) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * s) * (E s ⬝ᵥ E s)
  have hg_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt g (2 * Real.exp (2 * μ * s) * (μ * (E s ⬝ᵥ E s) - E s ⬝ᵥ (K *ᵥ E s))) s := by
    intro s hs
    have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * μ * τ))
        (Real.exp (2 * μ * s) * (2 * μ)) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ (2 * μ) * τ) (2 * μ) s := by
        have hid := (hasDerivAt_id s).const_mul (2 * μ)
        rwa [mul_one] at hid
      exact (Real.hasDerivAt_exp (2 * μ * s)).comp s hlin
    have hE_coord : ∀ r : κ, HasDerivAt (fun τ ↦ E τ r) (-(K *ᵥ E s) r) s :=
      fun r ↦ (hasDerivAt_pi.mp (hE s hs)) r
    have hdot : HasDerivAt (fun τ ↦ E τ ⬝ᵥ E τ) (-2 * (E s ⬝ᵥ (K *ᵥ E s))) s := by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
        (hE_coord r).fun_mul (hE_coord r)
      refine hsum.congr_deriv ?_
      change (∑ r : κ, (-(K *ᵥ E s) r * E s r + E s r * -(K *ᵥ E s) r)) =
        -2 * ∑ r : κ, E s r * (K *ᵥ E s) r
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    exact (hexp.fun_mul hdot).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hg_deriv s hs').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hK (E s)))
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  intro t ht
  have hle : g t ≤ g 0 := hg_anti h0_mem ht ht.1
  have hg0 : g 0 = E 0 ⬝ᵥ E 0 := by
    dsimp only [g]
    rw [mul_zero, Real.exp_zero, one_mul]
  rw [hg0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(2 * μ * t))).le
  have hcancel : Real.exp (-(2 * μ * t)) * g t = E t ⬝ᵥ E t := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

end MatrixODE

section CoercivityOfPosDef

variable {ι κ : Type*} [Fintype κ]

private lemma exists_pos_coercive_single {M : Matrix κ κ ℝ} (hM : M.PosDef) :
    ∃ μ > 0, ∀ v : κ → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  by_cases hκ : Nonempty κ
  · obtain ⟨r₀⟩ := hκ
    let S : Set (κ → ℝ) := Metric.sphere 0 1
    let q : (κ → ℝ) → ℝ := fun w ↦ (w ⬝ᵥ (M *ᵥ w)) / (w ⬝ᵥ w)
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := ⟨Pi.single r₀ 1, by simp [S, Pi.norm_single]⟩
    have hw_ne : ∀ w ∈ S, w ≠ 0 := by
      intro w hw h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hw
      exact zero_ne_one hw
    have hw_dot_pos : ∀ w ∈ S, 0 < w ⬝ᵥ w := fun w hw ↦
      lt_of_le_of_ne' (dotProduct_self_nonneg w) (dotProduct_self_eq_zero.not.mpr (hw_ne w hw))
    have hq_cont : ContinuousOn q S :=
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn.div
        (continuous_id.dotProduct continuous_id).continuousOn fun w hw ↦ (hw_dot_pos w hw).ne'
    obtain ⟨w₀, hw₀S, hw₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont
    have hM_pos : 0 < w₀ ⬝ᵥ (M *ᵥ w₀) := by
      have hp := hM.dotProduct_mulVec_pos (hw_ne w₀ hw₀S)
      rwa [star_trivial] at hp
    have hq_pos : 0 < q w₀ := div_pos hM_pos (hw_dot_pos w₀ hw₀S)
    refine ⟨q w₀, hq_pos, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hv_dot_pos : 0 < v ⬝ᵥ v :=
        lt_of_le_of_ne' (dotProduct_self_nonneg v) (dotProduct_self_eq_zero.not.mpr hv)
      let u : κ → ℝ := ‖v‖⁻¹ • v
      have huS : u ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']
      have hmin : q w₀ ≤ q u := hw₀_min huS
      have hqu : q u = (v ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ v) := by
        dsimp only [q, u]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_pos (inv_pos.mpr hnv)
            (inv_pos.mpr hnv)).ne']
      rwa [hqu, le_div_iff₀ hv_dot_pos] at hmin
  · rw [not_nonempty_iff] at hκ
    exact ⟨1, zero_lt_one, fun v ↦ by simp [Subsingleton.elim v 0]⟩

/-- Any finite family of positive-definite matrices `K : ι → Matrix κ κ ℝ` admits a uniform
strictly positive quadratic coercivity constant `μ > 0`. -/
theorem exists_pos_coercive_of_posDef [Finite ι] {K : ι → Matrix κ κ ℝ} (hK : ∀ i, (K i).PosDef) :
    ∃ μ > 0, ∀ i v, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K i *ᵥ v) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hι : (Finset.univ : Finset ι).Nonempty
  · choose μ_fn hμ_pos hμ_le using fun i ↦ exists_pos_coercive_single (hK i)
    refine ⟨Finset.univ.inf' hι μ_fn, (Finset.lt_inf'_iff hι).mpr fun i _ ↦ hμ_pos i,
      fun i v ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le μ_fn (Finset.mem_univ i))
      (dotProduct_self_nonneg v)).trans (hμ_le i v)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hι
    exact ⟨1, zero_lt_one, fun i ↦ hι.elim i⟩

end CoercivityOfPosDef

section NetworkConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Convergence of all local consensus tracking errors `E_j(t) → 0` as `t → +∞` implies
`AchievesConsensusTracking Y YL` on any connected pinned undirected weighted graph. -/
theorem achievesConsensusTracking_of_tendsto_consensusTrackingError
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {Y : ι → ℝ → κ → ℝ} {YL : ℝ → κ → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hE : ∀ j, Tendsto (fun t ↦ consensusTrackingError A β (fun l ↦ Y l t) (YL t) j)
      atTop (𝓝 0)) :
    AchievesConsensusTracking Y YL := by
  classical
  have hP := isUnit_pinnedLaplacian hA hconn hβ_nonneg hβ_pos
  rw [achievesConsensusTracking_iff]
  intro i
  have hsum : Tendsto
      (fun t ↦ ∑ j : ι, (pinnedLaplacian A β)⁻¹ i j •
        consensusTrackingError A β (fun l ↦ Y l t) (YL t) j)
      atTop (𝓝 0) := by
    have h0 : (0 : κ → ℝ) = ∑ _j : ι, (0 : κ → ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hj := (hE j).const_smul ((pinnedLaplacian A β)⁻¹ i j)
    rwa [smul_zero] at hj
  exact hsum.congr fun t ↦
    (sub_leader_eq_inv_pinnedLaplacian_smul hP (fun l ↦ Y l t) (YL t) i).symm

/-- **Infinite-horizon consensus tracking under Hurwitz gain matrices**: if `supportGraph A` is
connected with nonnegative pinning weights and at least one positive pin, `-K_i` is Hurwitz stable
for every follower `i`, and the consensus errors satisfy `E_i'(t) = -K_i E_i(t)` on `ℝ`, then
`AchievesConsensusTracking Y YL` holds. -/
theorem achievesConsensusTracking_of_isHurwitzStable
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix κ κ ℝ}
    {Y : ι → ℝ → κ → ℝ} {YL : ℝ → κ → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hK : ∀ i, (-K i).IsHurwitzStable)
    (hE : ∀ i t, HasDerivAt
      (fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i)
      (-(K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i)) t) :
    AchievesConsensusTracking Y YL := by
  refine achievesConsensusTracking_of_tendsto_consensusTrackingError hA hconn hβ_nonneg hβ_pos
    fun i ↦ (hK i).tendsto_atTop_zero fun t ↦ ?_
  rw [Matrix.neg_mulVec]
  exact hE i t

/-- **Infinite-horizon consensus tracking under uniformly coercive gain matrices**: if
`supportGraph A` is connected with nonnegative pinning weights and at least one positive pin, there
exists `μ > 0` with `μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K_i *ᵥ v)` for all `i` and `v`, and
`E_i'(t) = -K_i E_i(t)` holds on `ℝ`, then `AchievesConsensusTracking Y YL` holds. -/
theorem achievesConsensusTracking_of_coercive
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix κ κ ℝ}
    {Y : ι → ℝ → κ → ℝ} {YL : ℝ → κ → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hK : ∃ μ > 0, ∀ i v, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K i *ᵥ v))
    (hE : ∀ i t, HasDerivAt
      (fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i)
      (-(K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i)) t) :
    AchievesConsensusTracking Y YL := by
  obtain ⟨μ, hμ, hKμ⟩ := hK
  refine achievesConsensusTracking_of_tendsto_consensusTrackingError hA hconn hβ_nonneg hβ_pos
    fun i ↦ ?_
  let e : ℝ → κ → ℝ := fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i
  have hdot_lim : Tendsto (fun t : ℝ ↦ e t ⬝ᵥ e t) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * μ * t)) * (e 0 ⬝ᵥ e 0)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -(2 * μ) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * μ * t))) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp harg).congr fun t ↦ by
          change Real.exp (-(2 * μ) * t) = Real.exp (-(2 * μ * t))
          congr 1
          ring
      have hmul := hexp.mul_const (e 0 ⬝ᵥ e 0)
      rwa [zero_mul] at hmul
    refine squeeze_zero' (Eventually.of_forall fun t ↦ dotProduct_self_nonneg (e t)) ?_ hupper
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact dotProduct_self_le_exp_of_hasDerivAt_on_Icc ht (hKμ i) (fun s _ ↦ hE i s) t ⟨ht, le_rfl⟩
  rw [tendsto_pi_nhds]
  intro r
  have hsq_lim : Tendsto (fun t : ℝ ↦ (e t r) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ sq_nonneg (e t r)) (fun t ↦ ?_) hdot_lim
    change (e t r) ^ 2 ≤ ∑ l : κ, e t l * e t l
    rw [sq]
    exact Finset.single_le_sum (fun l _ ↦ mul_self_nonneg (e t l)) (Finset.mem_univ r)
  have habs_lim : Tendsto (fun t : ℝ ↦ |e t r|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs (e t r)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs_lim

/-- **Infinite-horizon consensus tracking under positive-definite gain matrices**: if
`supportGraph A` is connected with nonnegative pinning weights and at least one positive pin,
`(K i).PosDef` holds for every follower `i`, and `E_i'(t) = -K_i E_i(t)` holds on `ℝ`, then
`AchievesConsensusTracking Y YL` holds. -/
theorem achievesConsensusTracking_of_posDef
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix κ κ ℝ}
    {Y : ι → ℝ → κ → ℝ} {YL : ℝ → κ → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hK : ∀ i, (K i).PosDef)
    (hE : ∀ i t, HasDerivAt
      (fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i)
      (-(K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i)) t) :
    AchievesConsensusTracking Y YL :=
  achievesConsensusTracking_of_coercive hA hconn hβ_nonneg hβ_pos
    (exists_pos_coercive_of_posDef hK) hE

end NetworkConvergence

section NonVacuityWitness

/-- Unconditional non-degenerate global-in-time witness for the coupled network DNDI consensus
protocol on a sparse connected three-agent path graph (`0 — 1 — 2`) with single-node leader
pinning (`β = ![1, 0, 0]`), identity decoupling and gain matrices, a time-varying leader
trajectory `YL(t) = ![t, 1]`, and nonzero initial consensus tracking error in both channels. -/
theorem three_agent_global_dndi_consensus_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin 3 → ℝ)
      (K : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (fY : Fin 3 → Fin 2 → ℝ) (gY : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (Y : Fin 3 → ℝ → Fin 2 → ℝ) (U : Fin 3 → ℝ → Fin 2 → ℝ)
      (YL : ℝ → Fin 2 → ℝ) (dYL : Fin 2 → ℝ),
      IsUndirectedWeightedAdj A ∧ (supportGraph A).Connected ∧ ¬ (supportGraph A).Adj 0 2 ∧
      ((∀ i, 0 ≤ β i) ∧ 0 < β 0 ∧ β 1 = 0 ∧ β 2 = 0) ∧
      (∀ i, IsUnit (gY i)) ∧
      ((∀ i, (K i).PosDef) ∧ (∀ i, (-K i).IsHurwitzStable)) ∧
      (∀ t, HasDerivAt YL dYL t) ∧
      (consensusTrackingError A β (fun j ↦ Y j 0) (YL 0) 0 0 = -4 ∧
        consensusTrackingError A β (fun j ↦ Y j 0) (YL 0) 0 1 = 3) ∧
      (∀ t : ℝ, ∀ i : Fin 3,
        HasDerivAt (Y i) (fY i + gY i *ᵥ U i t) t ∧
        U i t = dndiControl A β K fY gY (fun j ↦ Y j t)
          (fun j ↦ fY j + gY j *ᵥ U j t) (YL t) dYL i ∧
        HasDerivAt (fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i)
          (-(K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i)) t) ∧
      AchievesConsensusTracking Y YL := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
  let β : Fin 3 → ℝ := ![1, 0, 0]
  let K : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let fY : Fin 3 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let gY : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let c : Fin 3 → ℝ := ![-2, 0, 2]
  let d : Fin 3 → ℝ := ![1, -1, 0]
  let Y : Fin 3 → ℝ → Fin 2 → ℝ :=
    fun i t ↦ ![t + c i * Real.exp (-t), 1 + d i * Real.exp (-t)]
  let U : Fin 3 → ℝ → Fin 2 → ℝ :=
    fun i t ↦ ![-c i * Real.exp (-t), -d i * Real.exp (-t)]
  let YL : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 1]
  let dYL : Fin 2 → ℝ := ![1, 0]
  have hA : IsUndirectedWeightedAdj A := by
    rw [isUndirectedWeightedAdj_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · intro i
      fin_cases i <;> simp [A]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [A]
  have hadj01 : (supportGraph A).Adj 0 1 := hA.adj_supportGraph_iff.mpr (by norm_num [A])
  have hadj12 : (supportGraph A).Adj 1 2 := hA.adj_supportGraph_iff.mpr (by norm_num [A])
  have hnot02 : ¬ (supportGraph A).Adj 0 2 := by
    rw [hA.adj_supportGraph_iff]
    norm_num [A]
  have hconn : (supportGraph A).Connected := by
    refine ⟨fun i j ↦ ?_⟩
    have hreach1 : ∀ k : Fin 3, (supportGraph A).Reachable k 1 := fun k ↦ by
      fin_cases k
      · exact hadj01.reachable
      · exact SimpleGraph.Reachable.refl 1
      · exact hadj12.symm.reachable
    exact (hreach1 i).trans (hreach1 j).symm
  have hβ_nn : ∀ i, 0 ≤ β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hβ_pos : ∃ i₀, 0 < β i₀ := ⟨0, by norm_num [β]⟩
  have hg : ∀ i, IsUnit (gY i) := fun _ ↦ isUnit_one
  have hK_pd : ∀ i, (K i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hK_hurw : ∀ i, (-K i).IsHurwitzStable := fun i ↦ by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv heig
    have hmap : (-K i).map (algebraMap ℝ ℂ) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [K]
    have hneg : (-v) = z • v := by
      rw [hmap, Matrix.neg_mulVec, Matrix.one_mulVec] at heig
      exact heig
    have hne : ∃ r : Fin 2, v r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨r, hr⟩ := hne
    have hz : z = -1 := by
      have hcoord := congrFun hneg r
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      exact mul_right_cancel₀ hr (by linear_combination -hcoord)
    rw [hz]
    norm_num
  have hYL_deriv : ∀ t, HasDerivAt YL dYL t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro r
    fin_cases r
    · exact hasDerivAt_id' t
    · exact hasDerivAt_const t (1 : ℝ)
  have hY_deriv : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (Y i) (fY i + gY i *ᵥ U i t) t := fun t i ↦ by
    rw [hasDerivAt_pi]
    intro r
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [mul_neg_one] using (hasDerivAt_id' t).neg.exp
    fin_cases r
    · have h0 := (hasDerivAt_id' t).add (hexp.const_mul (c i))
      refine h0.congr_deriv ?_
      simp [fY, gY, U]
    · have h1 := (hasDerivAt_const t (1 : ℝ)).add (hexp.const_mul (d i))
      refine h1.congr_deriv ?_
      simp [fY, gY, U]
  have hU_dndi : ∀ t : ℝ, ∀ i : Fin 3,
      U i t = dndiControl A β K fY gY (fun j ↦ Y j t)
        (fun j ↦ fY j + gY j *ᵥ U j t) (YL t) dYL i := fun t i ↦ by
    have hc : weightedDegree A i + β i ≠ 0 :=
      (weightedDegree_add_pinning_pos hA hconn hβ_nn hβ_pos i).ne'
    rw [dndiControl_iff_error_algebraic (U := fun j ↦ U j t) (hg i) hc,
      ← consensusTrackingError_def A β (fun j ↦ fY j + gY j *ᵥ U j t) dYL i,
      consensusTrackingError_eq_pinnedLaplacian_smul,
      consensusTrackingError_eq_pinnedLaplacian_smul]
    simp only [K, Matrix.one_mulVec]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← smul_add]
    have hcancel : (fY j + gY j *ᵥ U j t - dYL) + (Y j t - YL t) = 0 := by
      ext r
      fin_cases r <;> simp [fY, gY, U, Y, YL, dYL]
    rw [hcancel, smul_zero]
  have hE_deriv : ∀ i : Fin 3, ∀ t : ℝ,
      HasDerivAt (fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i)
        (-(K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i)) t := fun i t ↦
    hasDerivAt_consensusTrackingError_of_dndiControl (U := fun j ↦ U j t)
      (fun j ↦ hY_deriv t j) (hYL_deriv t) rfl (hU_dndi t i) (hg i)
      (weightedDegree_add_pinning_pos hA hconn hβ_nn hβ_pos i).ne'
  have hE0 : consensusTrackingError A β (fun j ↦ Y j 0) (YL 0) 0 0 = -4 ∧
      consensusTrackingError A β (fun j ↦ Y j 0) (YL 0) 0 1 = 3 := by
    constructor <;>
    · rw [consensusTrackingError_eq_sum]
      simp [A, β, Y, YL, c, d, Fin.sum_univ_three]
      norm_num
  have htrack : AchievesConsensusTracking Y YL :=
    achievesConsensusTracking_of_isHurwitzStable hA hconn hβ_nn hβ_pos hK_hurw hE_deriv
  exact ⟨A, β, K, fY, gY, Y, U, YL, dYL, hA, hconn, hnot02,
    ⟨hβ_nn, by norm_num [β], rfl, rfl⟩, hg, ⟨hK_pd, hK_hurw⟩, hYL_deriv, hE0,
    fun t i ↦ ⟨hY_deriv t i, hU_dndi t i, hE_deriv i t⟩, htrack⟩

end NonVacuityWitness

end ExponentialAndConvergence

end Papers.arxiv_2509_18022
