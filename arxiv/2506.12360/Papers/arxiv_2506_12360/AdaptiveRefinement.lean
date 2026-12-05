module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture",
   arXiv:2506.12360v1, https://arxiv.org/abs/2506.12360. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Crack Irreversibility Projection, Staggered Convergence, and $\xi$-Adaptive Mesh Refinement

This module formalizes under standard Lean axioms the irreversibility enforcement operators,
staggered alternating-minimization convergence analysis, and $\xi$-driven adaptive mesh refinement
(AMR) bounds and finite-termination guarantees for the three-field quasi-static anti-plane
phase-field fracture model of Fernando and Mallikarjunaiah (`arXiv:2506.12360v1`).

## Main declarations

* **Crack irreversibility clamping, threshold projection, and Sobolev truncation**:
  * `Papers.«arxiv-2506.12360».irrevClamp`, `Papers.«arxiv-2506.12360».irrevThresholdProj`,
    `Papers.«arxiv-2506.12360».damageField`, `Papers.«arxiv-2506.12360».irrevTrajectory`:
    pointwise irreversibility clamp, thresholded crack-set projection, damage duality $d = 1 - v$,
    and multi-step trajectories (`irrevTrajectory_antitone`, `irrevTrajectory_crack_persistence`,
    `irrevTrajectory_mem_Icc`).
  * `Papers.«arxiv-2506.12360».sobolevIrrevClamp`,
    `Papers.«arxiv-2506.12360».value_sobolevIrrevClamp_ae`,
    `Papers.«arxiv-2506.12360».value_sobolevIrrevClamp_bounds_ae`,
    `Papers.«arxiv-2506.12360».norm_gradient_sobolevIrrevClamp_const_le`,
    `Papers.«arxiv-2506.12360».norm_sobolevIrrevClamp_const_le`: genuine $H^1(\Omega)$ Stampacchia
    clamping on planar domains $\Omega \subseteq \mathbb{R}^2$ and Dirichlet energy non-increase.
* **Staggered stopping criteria and three-field alternating minimization**:
  * `Papers.«arxiv-2506.12360».relNormError`, `Papers.«arxiv-2506.12360».IsStaggeredConverged`,
    `Papers.«arxiv-2506.12360».IsStaggeredConverged.norm_sub_u_lt`,
    `Papers.«arxiv-2506.12360».IsStaggeredConverged.one_sub_tol_mul_norm_u_lt`,
    `Papers.«arxiv-2506.12360».IsStaggeredConverged.symm_of_lt_one`.
  * `Papers.«arxiv-2506.12360».IsThreeFieldAltMin`,
    `Papers.«arxiv-2506.12360».IsThreeFieldAltMin.step_chain_le`,
    `Papers.«arxiv-2506.12360».IsThreeFieldAltMin.antitone_energy`,
    `Papers.«arxiv-2506.12360».IsThreeFieldAltMin.exists_tendsto_energy`,
    `Papers.«arxiv-2506.12360».IsThreeFieldAltMin.summable_energy_drop`,
    `Papers.«arxiv-2506.12360».IsThreeFieldAltMin.tendsto_energy_drop_zero`,
    `Papers.«arxiv-2506.12360».at1ThreeFieldDensity`,
    `Papers.«arxiv-2506.12360».isThreeFieldAltMin_at1Model`.
* **$\xi$-driven adaptive mesh refinement (AMR) bounds and finite-sweep termination**:
  * `Papers.«arxiv-2506.12360».IsAMRFlagged`, `Papers.«arxiv-2506.12360».amrFlaggedElements`,
    `Papers.«arxiv-2506.12360».amrRefinementOccurred`,
    `Papers.«arxiv-2506.12360».amrNextCellSize`, `Papers.«arxiv-2506.12360».amrBisectCellSize`,
    `Papers.«arxiv-2506.12360».dyadicMeshSize`, `Papers.«arxiv-2506.12360».dyadicMeshSize_bounds`,
    `Papers.«arxiv-2506.12360».section45_dyadic_mesh_bounds`,
    `Papers.«arxiv-2506.12360».dyadicMeshSize_gt_min_iff`.
  * `Papers.«arxiv-2506.12360».amrLevelSweep`, `Papers.«arxiv-2506.12360».amrLevelTrajectory`,
    `Papers.«arxiv-2506.12360».card_cellRefinedSweeps_le`,
    `Papers.«arxiv-2506.12360».card_activeLevelSweeps_le`,
    `Papers.«arxiv-2506.12360».exists_levelSweep_flagged_empty`,
    `Papers.«arxiv-2506.12360».amrBisectTrajectory`, `Papers.«arxiv-2506.12360».amrNextTrajectory`,
    `Papers.«arxiv-2506.12360».exists_amrBisect_sweep_unflagged`,
    `Papers.«arxiv-2506.12360».exists_amrNext_sweep_unflagged`.

## Source correspondence

* `Paper-1-draft.tex`:
  * Section 2.2, Eq. `\eqref{min:ene:formulation}` (lines 309–315) & Eq.
    `\eqref{eq:CR_def_rephrased}` (lines 341–344), and Section 4 `\ref{rd}` (line 445): crack
    irreversibility $v(x, t_k) \le v(x, t_{k-1})$, duality with damage $d = 1 - v$, threshold
    projection below $\mathrm{TOL}$, and $H^1(\Omega)$ clamping (`irrevClamp`,
    `irrevThresholdProj`, `damageField`, `irrevTrajectory`, `sobolevIrrevClamp`).
  * Section 2.2, lines 324–328 & Eq. `\eqref{eq:xi_field_xi}` (lines 369–373), and Subsection 4.2,
    Algorithm 1 (lines 478–507): relative $L^2$ stopping criteria and three-field alternating
    minimization (`relNormError`, `IsStaggeredConverged`, `IsThreeFieldAltMin`,
    `at1ThreeFieldDensity`).
  * Subsection 4.2, Algorithm 1 (lines 509–522) and Subsection 4.5 (lines 700–703): $\xi$-based
    marking $\xi_e < \xi_{\mathrm{refine}} \wedge h > h_{\min}$, coarsening floor at $h_{\min}$,
    dyadic mesh bounds $2^{-10} \le h \le 2^{-6}$, and finite-sweep termination (`IsAMRFlagged`,
    `amrFlaggedElements`, `amrNextCellSize`, `amrBisectCellSize`, `dyadicMeshSize`,
    `amrLevelSweep`, `exists_levelSweep_flagged_empty`, `exists_amrBisect_sweep_unflagged`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12360

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Part 1: Crack Irreversibility Clamping, Threshold Projection, and Sobolev Truncation -/

section PointwiseIrreversibility

variable {α : Type*}

/-- Pointwise crack-irreversibility clamp restricting `v` to `[0, vPrev x]`. -/
def irrevClamp (vPrev v : α → ℝ) (x : α) : ℝ := min (max (v x) 0) (vPrev x)

/-- Definitional formula for `irrevClamp`. -/
theorem irrevClamp_def (vPrev v : α → ℝ) (x : α) :
    irrevClamp vPrev v x = min (max (v x) 0) (vPrev x) := by rfl

/-- Clamping beneath an identically zero previous phase field yields `0`. -/
@[simp, grind =] theorem irrevClamp_zero_left (v : α → ℝ) (x : α) : irrevClamp 0 v x = 0 := by
  rw [irrevClamp_def, Pi.zero_apply]
  exact min_eq_right (le_max_right (v x) 0)

/-- Clamping a zero candidate beneath a nonnegative previous phase field yields `0`. -/
@[simp, grind =] theorem irrevClamp_zero_right {vPrev : α → ℝ} {x : α} (h : 0 ≤ vPrev x) :
    irrevClamp vPrev 0 x = 0 := by
  rw [irrevClamp_def, Pi.zero_apply, max_self, min_eq_left h]

/-- Clamping a nonnegative phase field against itself is the identity. -/
@[simp, grind =] theorem irrevClamp_self_of_nonneg {v : α → ℝ} {x : α} (h : 0 ≤ v x) :
    irrevClamp v v x = v x := by
  rw [irrevClamp_def, max_eq_left h, min_self]

/-- The clamped phase field never exceeds `vPrev x`. -/
theorem irrevClamp_le_prev (vPrev v : α → ℝ) (x : α) : irrevClamp vPrev v x ≤ vPrev x :=
  min_le_right _ _

/-- When `0 ≤ vPrev x`, `irrevClamp vPrev v x` is nonnegative. -/
theorem irrevClamp_nonneg {vPrev : α → ℝ} (v : α → ℝ) {x : α} (h : 0 ≤ vPrev x) :
    0 ≤ irrevClamp vPrev v x := le_min (le_max_right (v x) 0) h

/-- When `v x ∈ [0, vPrev x]`, `irrevClamp` leaves `v x` unchanged. -/
theorem irrevClamp_eq_of_bounds {vPrev v : α → ℝ} {x : α} (h0 : 0 ≤ v x) (hle : v x ≤ vPrev x) :
    irrevClamp vPrev v x = v x := by
  rw [irrevClamp_def, max_eq_left h0, min_eq_left hle]

/-- Clamping against a nonnegative upper bound `vPrev` is idempotent. -/
@[simp, grind =] theorem irrevClamp_idem {vPrev : α → ℝ} (v : α → ℝ) {x : α} (h : 0 ≤ vPrev x) :
    irrevClamp vPrev (irrevClamp vPrev v) x = irrevClamp vPrev v x :=
  irrevClamp_eq_of_bounds (irrevClamp_nonneg v h) (irrevClamp_le_prev vPrev v x)

/-- Thresholded irreversibility projection snapping clamped values strictly below `tol` to `0`. -/
def irrevThresholdProj (tol : ℝ) (vPrev v : α → ℝ) (x : α) : ℝ :=
  if irrevClamp vPrev v x < tol then 0 else irrevClamp vPrev v x

/-- Definitional formula for `irrevThresholdProj`. -/
theorem irrevThresholdProj_def (tol : ℝ) (vPrev v : α → ℝ) (x : α) :
    irrevThresholdProj tol vPrev v x =
      if irrevClamp vPrev v x < tol then 0 else irrevClamp vPrev v x := by rfl

/-- Below the threshold `tol`, `irrevThresholdProj` evaluates to `0`. -/
theorem irrevThresholdProj_of_lt {tol : ℝ} {vPrev v : α → ℝ} {x : α}
    (h : irrevClamp vPrev v x < tol) : irrevThresholdProj tol vPrev v x = 0 := by
  simp [irrevThresholdProj_def, h]

/-- At or above the threshold `tol`, `irrevThresholdProj` agrees with `irrevClamp`. -/
theorem irrevThresholdProj_of_le {tol : ℝ} {vPrev v : α → ℝ} {x : α}
    (h : tol ≤ irrevClamp vPrev v x) :
    irrevThresholdProj tol vPrev v x = irrevClamp vPrev v x := by
  simp [irrevThresholdProj_def, not_lt.mpr h]

/-- A point already at `0` in `vPrev` remains `0` under `irrevThresholdProj` for any `tol`. -/
theorem irrevThresholdProj_eq_zero_of_prev_eq_zero (tol : ℝ) {vPrev : α → ℝ} (v : α → ℝ) {x : α}
    (h : vPrev x = 0) : irrevThresholdProj tol vPrev v x = 0 := by
  have hclamp : irrevClamp vPrev v x = 0 := by
    rw [irrevClamp_def, h]
    exact min_eq_right (le_max_right (v x) 0)
  rw [irrevThresholdProj_def, hclamp]
  split_ifs <;> rfl

/-- Projecting beneath the zero function always yields `0`. -/
@[simp, grind =] theorem irrevThresholdProj_zero_left (tol : ℝ) (v : α → ℝ) (x : α) :
    irrevThresholdProj tol 0 v x = 0 :=
  irrevThresholdProj_eq_zero_of_prev_eq_zero tol v rfl

/-- When `0 ≤ vPrev x`, `irrevThresholdProj` is bounded above by `irrevClamp`. -/
theorem irrevThresholdProj_le_clamp (tol : ℝ) {vPrev : α → ℝ} (v : α → ℝ) {x : α}
    (hPrev : 0 ≤ vPrev x) : irrevThresholdProj tol vPrev v x ≤ irrevClamp vPrev v x := by
  rw [irrevThresholdProj_def]
  split_ifs
  · exact irrevClamp_nonneg v hPrev
  · exact le_rfl

/-- Nonnegativity and non-healing bound `0 ≤ irrevThresholdProj tol vPrev v x ≤ vPrev x`. -/
theorem irrevThresholdProj_nonneg_and_le_prev (tol : ℝ) {vPrev : α → ℝ} (v : α → ℝ) {x : α}
    (hPrev : 0 ≤ vPrev x) :
    0 ≤ irrevThresholdProj tol vPrev v x ∧ irrevThresholdProj tol vPrev v x ≤ vPrev x := by
  refine ⟨?_, (irrevThresholdProj_le_clamp tol v hPrev).trans (irrevClamp_le_prev vPrev v x)⟩
  rw [irrevThresholdProj_def]
  split_ifs
  · exact le_rfl
  · exact irrevClamp_nonneg v hPrev

/-- Range preservation on `[0, 1]`: if `0 ≤ vPrev x ≤ 1`, then `irrevThresholdProj` stays in
`[0, vPrev x]`. -/
theorem irrevThresholdProj_range_preservation (tol : ℝ) {vPrev : α → ℝ} (v : α → ℝ) {x : α}
    (h : 0 ≤ vPrev x ∧ vPrev x ≤ 1) :
    0 ≤ irrevThresholdProj tol vPrev v x ∧ irrevThresholdProj tol vPrev v x ≤ vPrev x :=
  irrevThresholdProj_nonneg_and_le_prev tol v h.1

/-- Membership in `Set.Icc 0 1` is preserved by `irrevThresholdProj`. -/
theorem irrevThresholdProj_mem_Icc (tol : ℝ) {vPrev : α → ℝ} (v : α → ℝ) {x : α}
    (h : vPrev x ∈ Icc (0 : ℝ) 1) : irrevThresholdProj tol vPrev v x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, hle⟩ := irrevThresholdProj_nonneg_and_le_prev tol v h.1
  exact ⟨h0, hle.trans h.2⟩

/-- Crack-threshold dichotomy: every projected value is either `0` or at least `tol`. -/
theorem irrevThresholdProj_eq_zero_or_le (tol : ℝ) (vPrev v : α → ℝ) (x : α) :
    irrevThresholdProj tol vPrev v x = 0 ∨ tol ≤ irrevThresholdProj tol vPrev v x := by
  rw [irrevThresholdProj_def]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (not_lt.mp h)

/-- Damage variable `d(x) = 1 - v(x)` dual to the intactness phase-field profile `v(x)`. -/
def damageField (v : α → ℝ) (x : α) : ℝ := 1 - v x

/-- Definitional formula for `damageField`. -/
theorem damageField_def (v : α → ℝ) (x : α) : damageField v x = 1 - v x := by rfl

/-- Damage of an identically zero phase-field profile is `1` (fully fractured). -/
@[simp, grind =] theorem damageField_zero (x : α) : damageField (0 : α → ℝ) x = 1 := by
  rw [damageField_def, Pi.zero_apply, sub_zero]

/-- Applying `damageField` twice recovers the original phase-field profile. -/
@[simp, grind =] theorem damageField_involutive (v : α → ℝ) : damageField (damageField v) = v := by
  ext x
  rw [damageField_def, damageField_def, sub_sub_cancel]

/-- Monotonicity of `damageField` is equivalent to non-healing of the phase field. -/
@[simp, grind =] theorem damageField_le_damageField_iff (vPrev vNext : α → ℝ) (x : α) :
    damageField vPrev x ≤ damageField vNext x ↔ vNext x ≤ vPrev x := by
  rw [damageField_def, damageField_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ sub_le_sub_left h 1⟩

/-- Equivalence between non-healing `vNext x ≤ vPrev x` and `1 - vPrev x ≤ 1 - vNext x`. -/
theorem nonhealing_iff_damage_monotone (vPrev vNext : α → ℝ) (x : α) :
    vNext x ≤ vPrev x ↔ 1 - vPrev x ≤ 1 - vNext x :=
  ⟨fun h ↦ sub_le_sub_left h 1, fun h ↦ by linarith⟩

/-- Multi-step irreversible phase-field trajectory applying `irrevThresholdProj` at each step. -/
def irrevTrajectory (tol : ℝ) (v0 : α → ℝ) (rawStep : ℕ → α → ℝ) : ℕ → α → ℝ
  | 0 => v0
  | n + 1 => irrevThresholdProj tol (irrevTrajectory tol v0 rawStep n) (rawStep n)

/-- Definitional recursion formula for `irrevTrajectory`. -/
theorem irrevTrajectory_def (tol : ℝ) (v0 : α → ℝ) (rawStep : ℕ → α → ℝ) (n : ℕ) :
    irrevTrajectory tol v0 rawStep n =
      match n with
      | 0 => v0
      | k + 1 => irrevThresholdProj tol (irrevTrajectory tol v0 rawStep k) (rawStep k) := by
  cases n <;> rfl

/-- Initial state of `irrevTrajectory`. -/
@[simp, grind =] theorem irrevTrajectory_zero (tol : ℝ) (v0 : α → ℝ) (rawStep : ℕ → α → ℝ) :
    irrevTrajectory tol v0 rawStep 0 = v0 := by rfl

/-- Step recursion for `irrevTrajectory`. -/
@[simp, grind =] theorem irrevTrajectory_succ (tol : ℝ) (v0 : α → ℝ) (rawStep : ℕ → α → ℝ) (n : ℕ) :
    irrevTrajectory tol v0 rawStep (n + 1) =
      irrevThresholdProj tol (irrevTrajectory tol v0 rawStep n) (rawStep n) := by rfl

/-- If `0 ≤ v0 x`, then `irrevTrajectory` remains nonnegative at `x` for all load steps `n`. -/
theorem irrevTrajectory_nonneg (tol : ℝ) {v0 : α → ℝ} (rawStep : ℕ → α → ℝ) {x : α}
    (hv0 : 0 ≤ v0 x) (n : ℕ) : 0 ≤ irrevTrajectory tol v0 rawStep n x := by
  induction n with
  | zero => exact hv0
  | succ k ih => exact (irrevThresholdProj_nonneg_and_le_prev tol (rawStep k) ih).1

/-- One-step non-healing along `irrevTrajectory` whenever `0 ≤ v0 x`. -/
theorem irrevTrajectory_succ_le (tol : ℝ) {v0 : α → ℝ} (rawStep : ℕ → α → ℝ) {x : α}
    (hv0 : 0 ≤ v0 x) (n : ℕ) :
    irrevTrajectory tol v0 rawStep (n + 1) x ≤ irrevTrajectory tol v0 rawStep n x :=
  (irrevThresholdProj_nonneg_and_le_prev tol (rawStep n)
    (irrevTrajectory_nonneg tol rawStep hv0 n)).2

/-- Pointwise antitonicity of `irrevTrajectory` in the step index `n` when `0 ≤ v0 x`. -/
theorem irrevTrajectory_antitone (tol : ℝ) {v0 : α → ℝ} (rawStep : ℕ → α → ℝ) {x : α}
    (hv0 : 0 ≤ v0 x) : Antitone (fun n ↦ irrevTrajectory tol v0 rawStep n x) :=
  antitone_nat_of_succ_le (irrevTrajectory_succ_le tol rawStep hv0)

/-- Pointwise monotonicity of the associated damage trajectory when `0 ≤ v0 x`. -/
theorem irrevTrajectory_damage_monotone (tol : ℝ) {v0 : α → ℝ} (rawStep : ℕ → α → ℝ) {x : α}
    (hv0 : 0 ≤ v0 x) : Monotone (fun n ↦ damageField (irrevTrajectory tol v0 rawStep n) x) :=
  fun _ _ hmn ↦ (damageField_le_damageField_iff _ _ x).mpr
    (irrevTrajectory_antitone tol rawStep hv0 hmn)

/-- Permanent crack persistence: once `irrevTrajectory` reaches `0` at step `m`, it stays `0` for
every subsequent step `n ≥ m`. -/
theorem irrevTrajectory_crack_persistence (tol : ℝ) (v0 : α → ℝ) (rawStep : ℕ → α → ℝ) {x : α}
    {m n : ℕ} (hzero : irrevTrajectory tol v0 rawStep m x = 0) (hmn : m ≤ n) :
    irrevTrajectory tol v0 rawStep n x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simpa using hzero
  | succ k ih =>
    rw [Nat.add_succ, irrevTrajectory_succ]
    exact irrevThresholdProj_eq_zero_of_prev_eq_zero tol (rawStep (m + k))
      (ih (Nat.le_add_right m k))

/-- Range invariance `[0, 1]` along all steps of `irrevTrajectory` when `0 ≤ v0 x ≤ 1`. -/
theorem irrevTrajectory_mem_Icc (tol : ℝ) {v0 : α → ℝ} (rawStep : ℕ → α → ℝ) {x : α}
    (hv0 : 0 ≤ v0 x ∧ v0 x ≤ 1) (n : ℕ) :
    0 ≤ irrevTrajectory tol v0 rawStep n x ∧ irrevTrajectory tol v0 rawStep n x ≤ 1 :=
  ⟨irrevTrajectory_nonneg tol rawStep hv0.1 n,
    (irrevTrajectory_antitone tol rawStep hv0.1 (Nat.zero_le n)).trans hv0.2⟩

end PointwiseIrreversibility

section SobolevIrreversibility

/-- Genuine $H^1(\Omega)$ Stampacchia lattice clamp $\min(\max(v, 0), v_{\mathrm{prev}})$ on an
open planar domain $\Omega \subseteq \mathbb{R}^2$. -/
def sobolevIrrevClamp (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (vPrev v : TauCeti.W1p volume Ω 2) : TauCeti.W1p volume Ω 2 :=
  TauCeti.W1p.inf ENNReal.ofNat_ne_top (TauCeti.W1p.sup ENNReal.ofNat_ne_top v 0) vPrev

/-- Definitional formula for `sobolevIrrevClamp`. -/
theorem sobolevIrrevClamp_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (vPrev v : TauCeti.W1p volume Ω 2) :
    sobolevIrrevClamp Ω vPrev v =
      TauCeti.W1p.inf ENNReal.ofNat_ne_top (TauCeti.W1p.sup ENNReal.ofNat_ne_top v 0) vPrev := by
  rfl

/-- Almost everywhere on $\Omega$, the value of `sobolevIrrevClamp Ω vPrev v` agrees with the
pointwise clamp `min (max (W1p.value v x) 0) (W1p.value vPrev x)`. -/
theorem value_sobolevIrrevClamp_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (vPrev v : TauCeti.W1p volume Ω 2) :
    ⇑(TauCeti.W1p.value (sobolevIrrevClamp Ω vPrev v)) =ᵐ[volume.restrict Ω]
      fun x ↦ min (max (TauCeti.W1p.value v x) 0) (TauCeti.W1p.value vPrev x) := by
  rw [sobolevIrrevClamp_def]
  have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  filter_upwards [TauCeti.W1p.value_inf_ae ENNReal.ofNat_ne_top
      (TauCeti.W1p.sup ENNReal.ofNat_ne_top v 0) vPrev,
    TauCeti.W1p.value_sup_ae ENNReal.ofNat_ne_top v 0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    with x hinf hsup hz
  rw [hinf, hsup, h0, hz, Pi.zero_apply]

/-- Clamping beneath `0 ∈ H^1(Ω)` yields `0 ∈ H^1(Ω)`. -/
@[simp, grind =] theorem sobolevIrrevClamp_zero_left (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (v : TauCeti.W1p volume Ω 2) : sobolevIrrevClamp Ω 0 v = 0 := by
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  filter_upwards [value_sobolevIrrevClamp_ae Ω 0 v,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hval hz
  rw [hval, h0, hz, Pi.zero_apply]
  exact min_eq_right (le_max_right _ 0)

/-- Almost-everywhere range preservation for `sobolevIrrevClamp` when `0 ≤ vPrev ≤ 1` a.e. -/
theorem value_sobolevIrrevClamp_bounds_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {vPrev : TauCeti.W1p volume Ω 2} (v : TauCeti.W1p volume Ω 2)
    (hPrev : ∀ᵐ x ∂volume.restrict Ω,
      0 ≤ TauCeti.W1p.value vPrev x ∧ TauCeti.W1p.value vPrev x ≤ 1) :
    ∀ᵐ x ∂volume.restrict Ω,
      0 ≤ TauCeti.W1p.value (sobolevIrrevClamp Ω vPrev v) x ∧
        TauCeti.W1p.value (sobolevIrrevClamp Ω vPrev v) x ≤ TauCeti.W1p.value vPrev x ∧
        TauCeti.W1p.value (sobolevIrrevClamp Ω vPrev v) x ≤ 1 := by
  filter_upwards [value_sobolevIrrevClamp_ae Ω vPrev v, hPrev] with x hval ⟨h0, h1⟩
  rw [hval]
  exact ⟨le_min (le_max_right _ 0) h0, min_le_right _ _, (min_le_right _ _).trans h1⟩

/-- Pointwise a.e. weak-gradient contraction when clamping against `W1p.const c`. -/
theorem norm_gradient_sobolevIrrevClamp_const_ae_le (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (c : ℝ) (v : TauCeti.W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict Ω,
      ‖TauCeti.W1p.gradient (sobolevIrrevClamp Ω (TauCeti.W1p.const c) v) x‖ ≤
        ‖TauCeti.W1p.gradient v x‖ := by
  set w := TauCeti.W1p.sup ENNReal.ofNat_ne_top v 0
  have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have hgc : TauCeti.W1p.gradient (TauCeti.W1p.const c : TauCeti.W1p volume Ω 2) = 0 :=
    TauCeti.W1p.gradient_const c
  filter_upwards [TauCeti.W1p.gradient_inf_ae ENNReal.ofNat_ne_top w (TauCeti.W1p.const c),
    TauCeti.W1p.gradient_sup_ae ENNReal.ofNat_ne_top v 0,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hinf hsup hz
  rw [sobolevIrrevClamp_def, hinf, hgc]
  have hind2 : {y | TauCeti.W1p.value (TauCeti.W1p.const c : TauCeti.W1p volume Ω 2) y ≤
      TauCeti.W1p.value w y}.indicator
        (⇑(0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω))) x = 0 := by
    by_cases hm : TauCeti.W1p.value (TauCeti.W1p.const c : TauCeti.W1p volume Ω 2) x ≤
        TauCeti.W1p.value w x
    · rw [indicator_of_mem hm, hz, Pi.zero_apply]
    · rw [indicator_of_notMem hm]
  have hind1 : {y | TauCeti.W1p.value v y ≤
      TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) y}.indicator
        (⇑(TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2))) x = 0 := by
    rw [hg0]
    by_cases hm : TauCeti.W1p.value v x ≤ TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) x
    · rw [indicator_of_mem hm, hz, Pi.zero_apply]
    · rw [indicator_of_notMem hm]
  rw [hind2, add_zero]
  refine (norm_indicator_le_norm_self _ x).trans ?_
  rw [hsup, hind1, add_zero]
  exact norm_indicator_le_norm_self _ x

/-- Clamping against a constant Sobolev upper bound `W1p.const c` never increases the weak
Dirichlet $L^2$-gradient norm on a finite-measure planar domain $\Omega$. -/
theorem norm_gradient_sobolevIrrevClamp_const_le (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (c : ℝ) (v : TauCeti.W1p volume Ω 2) :
    ‖TauCeti.W1p.gradient (sobolevIrrevClamp Ω (TauCeti.W1p.const c) v)‖ ≤
      ‖TauCeti.W1p.gradient v‖ :=
  Lp.norm_le_norm_of_ae_le (norm_gradient_sobolevIrrevClamp_const_ae_le Ω c v)

/-- For `0 ≤ c`, `sobolevIrrevClamp` contracts the full $H^1(\Omega)$ jet norm. -/
theorem norm_sobolevIrrevClamp_const_le (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : ℝ} (hc : 0 ≤ c) (v : TauCeti.W1p volume Ω 2) :
    ‖sobolevIrrevClamp Ω (TauCeti.W1p.const c) v‖ ≤ ‖v‖ := by
  refine TauCeti.W1p.norm_le_of_value_gradient_le _ v ?_
    (norm_gradient_sobolevIrrevClamp_const_ae_le Ω c v)
  have hvc : TauCeti.W1p.value (TauCeti.W1p.const c : TauCeti.W1p volume Ω 2) =
      Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) c :=
    TauCeti.W1p.value_const c
  filter_upwards [value_sobolevIrrevClamp_ae Ω (TauCeti.W1p.const c) v,
    Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) c]
    with x hval hconst
  rw [hval, hvc, hconst, Function.const_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (le_min (le_max_right _ 0) hc)]
  rcases le_or_gt (TauCeti.W1p.value v x) 0 with hv | hv
  · rw [max_eq_right hv, min_eq_left hc]
    exact abs_nonneg _
  · rw [max_eq_left hv.le, abs_of_pos hv]
    exact min_le_left _ c

/-- Stability of the homogeneous subspace `w1p0Submodule` under `sobolevIrrevClamp`. -/
theorem sobolevIrrevClamp_mem_w1p0Submodule (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {vPrev v : TauCeti.W1p volume Ω 2}
    (hPrev : vPrev ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hv : v ∈ TauCeti.w1p0Submodule volume Ω 2) :
    sobolevIrrevClamp Ω vPrev v ∈ TauCeti.w1p0Submodule volume Ω 2 :=
  TauCeti.W1p.inf_mem_w1p0Submodule ENNReal.ofNat_ne_top
    (TauCeti.W1p.sup_mem_w1p0Submodule ENNReal.ofNat_ne_top hv (Submodule.zero_mem _)) hPrev

end SobolevIrreversibility

/-! ### Part 2: Staggered Stopping Criteria and Three-Field Alternating Minimization -/

section StaggeredStopping

variable {V U W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup U]
  [SeminormedAddCommGroup W]

/-- Relative norm residual `‖uCurr - uPrev‖ / ‖uCurr‖` between consecutive iterates. -/
def relNormError (uCurr uPrev : V) : ℝ := ‖uCurr - uPrev‖ / ‖uCurr‖

/-- Definitional formula for `relNormError`. -/
theorem relNormError_def (uCurr uPrev : V) : relNormError uCurr uPrev = ‖uCurr - uPrev‖ / ‖uCurr‖ :=
  by rfl

/-- The relative norm residual of any vector against itself is `0`. -/
@[simp, grind =] theorem relNormError_self (u : V) : relNormError u u = 0 := by
  simp [relNormError_def]

/-- The relative norm residual against `0` is `1` whenever `0 < ‖u‖`. -/
@[simp, grind =] theorem relNormError_zero_right {u : V} (hu : 0 < ‖u‖) : relNormError u 0 = 1 := by
  rw [relNormError_def, sub_zero, div_self hu.ne']

/-- Relative norm residuals are always nonnegative. -/
theorem relNormError_nonneg (uCurr uPrev : V) : 0 ≤ relNormError uCurr uPrev :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Joint staggered stopping criterion requiring positive current norms and relative residuals
strictly below `tol` in both fields. -/
def IsStaggeredConverged (tol : ℝ) (uCurr uPrev : U) (vCurr vPrev : W) : Prop :=
  0 < ‖uCurr‖ ∧ 0 < ‖vCurr‖ ∧ relNormError uCurr uPrev < tol ∧ relNormError vCurr vPrev < tol

/-- Definitional formula for `IsStaggeredConverged`. -/
theorem isStaggeredConverged_def (tol : ℝ) (uCurr uPrev : U) (vCurr vPrev : W) :
    IsStaggeredConverged tol uCurr uPrev vCurr vPrev ↔
      0 < ‖uCurr‖ ∧ 0 < ‖vCurr‖ ∧
        relNormError uCurr uPrev < tol ∧ relNormError vCurr vPrev < tol := by rfl

/-- Characterization of `IsStaggeredConverged`. -/
@[simp, grind =] theorem isStaggeredConverged_iff (tol : ℝ) (uCurr uPrev : U) (vCurr vPrev : W) :
    IsStaggeredConverged tol uCurr uPrev vCurr vPrev ↔
      0 < ‖uCurr‖ ∧ 0 < ‖vCurr‖ ∧
        relNormError uCurr uPrev < tol ∧ relNormError vCurr vPrev < tol := by rfl

/-- Any converged staggered state forces `0 < tol`. -/
theorem IsStaggeredConverged.tol_pos {tol : ℝ} {uCurr uPrev : U} {vCurr vPrev : W}
    (h : IsStaggeredConverged tol uCurr uPrev vCurr vPrev) : 0 < tol :=
  (relNormError_nonneg uCurr uPrev).trans_lt ((isStaggeredConverged_iff _ _ _ _ _).mp h).2.2.1

/-- Quantitative displacement increment bound `‖uCurr - uPrev‖ < tol * ‖uCurr‖`. -/
theorem IsStaggeredConverged.norm_sub_u_lt {tol : ℝ} {uCurr uPrev : U} {vCurr vPrev : W}
    (h : IsStaggeredConverged tol uCurr uPrev vCurr vPrev) : ‖uCurr - uPrev‖ < tol * ‖uCurr‖ := by
  rw [isStaggeredConverged_def, relNormError_def] at h
  exact (div_lt_iff₀ h.1).mp h.2.2.1

/-- Quantitative phase-field increment bound `‖vCurr - vPrev‖ < tol * ‖vCurr‖`. -/
theorem IsStaggeredConverged.norm_sub_v_lt {tol : ℝ} {uCurr uPrev : U} {vCurr vPrev : W}
    (h : IsStaggeredConverged tol uCurr uPrev vCurr vPrev) : ‖vCurr - vPrev‖ < tol * ‖vCurr‖ := by
  rw [isStaggeredConverged_def, relNormError_def] at h
  exact (div_lt_iff₀ h.2.1).mp h.2.2.2

/-- Reverse-triangle lower norm stability `(1 - tol) * ‖uCurr‖ < ‖uPrev‖`. -/
theorem IsStaggeredConverged.one_sub_tol_mul_norm_u_lt {tol : ℝ} {uCurr uPrev : U} {vCurr vPrev : W}
    (h : IsStaggeredConverged tol uCurr uPrev vCurr vPrev) : (1 - tol) * ‖uCurr‖ < ‖uPrev‖ := by
  linarith [norm_sub_norm_le uCurr uPrev, h.norm_sub_u_lt]

/-- Reverse-triangle lower norm stability `(1 - tol) * ‖vCurr‖ < ‖vPrev‖`. -/
theorem IsStaggeredConverged.one_sub_tol_mul_norm_v_lt {tol : ℝ} {uCurr uPrev : U} {vCurr vPrev : W}
    (h : IsStaggeredConverged tol uCurr uPrev vCurr vPrev) : (1 - tol) * ‖vCurr‖ < ‖vPrev‖ := by
  linarith [norm_sub_norm_le vCurr vPrev, h.norm_sub_v_lt]

/-- Upper norm stability `‖uPrev‖ < (1 + tol) * ‖uCurr‖` and `‖vPrev‖ < (1 + tol) * ‖vCurr‖`. -/
theorem IsStaggeredConverged.norm_prev_lt {tol : ℝ} {uCurr uPrev : U} {vCurr vPrev : W}
    (h : IsStaggeredConverged tol uCurr uPrev vCurr vPrev) :
    ‖uPrev‖ < (1 + tol) * ‖uCurr‖ ∧ ‖vPrev‖ < (1 + tol) * ‖vCurr‖ := by
  have hu : ‖uPrev‖ - ‖uCurr‖ ≤ ‖uCurr - uPrev‖ := norm_sub_rev uCurr uPrev ▸ norm_sub_norm_le _ _
  have hv : ‖vPrev‖ - ‖vCurr‖ ≤ ‖vCurr - vPrev‖ := norm_sub_rev vCurr vPrev ▸ norm_sub_norm_le _ _
  exact ⟨by linarith [h.norm_sub_u_lt], by linarith [h.norm_sub_v_lt]⟩

/-- Symmetric staggered convergence estimate: when `tol < 1`, swapping current and previous
iterates satisfies `IsStaggeredConverged (tol / (1 - tol))`. -/
theorem IsStaggeredConverged.symm_of_lt_one {tol : ℝ} {uCurr uPrev : U} {vCurr vPrev : W}
    (h : IsStaggeredConverged tol uCurr uPrev vCurr vPrev) (htol : tol < 1) :
    IsStaggeredConverged (tol / (1 - tol)) uPrev uCurr vPrev vCurr := by
  have h1 : 0 < 1 - tol := sub_pos.mpr htol
  have htol_pos : 0 < tol := h.tol_pos
  have hraw := (isStaggeredConverged_iff _ _ _ _ _).mp h
  have huPrev_pos : 0 < ‖uPrev‖ := (mul_pos h1 hraw.1).trans h.one_sub_tol_mul_norm_u_lt
  have hvPrev_pos : 0 < ‖vPrev‖ := (mul_pos h1 hraw.2.1).trans h.one_sub_tol_mul_norm_v_lt
  rw [isStaggeredConverged_def]
  refine ⟨huPrev_pos, hvPrev_pos, ?_, ?_⟩
  · rw [relNormError_def, norm_sub_rev, div_lt_iff₀ huPrev_pos, div_mul_eq_mul_div, lt_div_iff₀ h1]
    nlinarith [h.norm_sub_u_lt, h.one_sub_tol_mul_norm_u_lt]
  · rw [relNormError_def, norm_sub_rev, div_lt_iff₀ hvPrev_pos, div_mul_eq_mul_div, lt_div_iff₀ h1]
    nlinarith [h.norm_sub_v_lt, h.one_sub_tol_mul_norm_v_lt]

end StaggeredStopping

section ThreeFieldAltMin

variable {U V Ξ : Type*} {E : U → V → Ξ → ℝ} {AU : Set U} {AV : Set V} {AXi : Set Ξ}
  {uSeq : ℕ → U} {vSeq : ℕ → V} {xiSeq : ℕ → Ξ}

/-- Three-field alternating-minimization sequence predicate for `E : U → V → Ξ → ℝ` over
admissible sets `(AU, AV, AXi)`. -/
def IsThreeFieldAltMin (E : U → V → Ξ → ℝ) (AU : Set U) (AV : Set V) (AXi : Set Ξ)
    (uSeq : ℕ → U) (vSeq : ℕ → V) (xiSeq : ℕ → Ξ) : Prop :=
  (∀ k, uSeq k ∈ AU) ∧ (∀ k, vSeq k ∈ AV) ∧ (∀ k, xiSeq k ∈ AXi) ∧
  (∀ k, ∀ u ∈ AU, E (uSeq (k + 1)) (vSeq k) (xiSeq k) ≤ E u (vSeq k) (xiSeq k)) ∧
  (∀ k, ∀ v ∈ AV, E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq k) ≤ E (uSeq (k + 1)) v (xiSeq k)) ∧
  (∀ k, ∀ ξ ∈ AXi,
    E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1)) ≤ E (uSeq (k + 1)) (vSeq (k + 1)) ξ)

/-- Definitional formula for `IsThreeFieldAltMin`. -/
theorem isThreeFieldAltMin_def (E : U → V → Ξ → ℝ) (AU : Set U) (AV : Set V) (AXi : Set Ξ)
    (uSeq : ℕ → U) (vSeq : ℕ → V) (xiSeq : ℕ → Ξ) :
    IsThreeFieldAltMin E AU AV AXi uSeq vSeq xiSeq ↔
      (∀ k, uSeq k ∈ AU) ∧ (∀ k, vSeq k ∈ AV) ∧ (∀ k, xiSeq k ∈ AXi) ∧
      (∀ k, ∀ u ∈ AU, E (uSeq (k + 1)) (vSeq k) (xiSeq k) ≤ E u (vSeq k) (xiSeq k)) ∧
      (∀ k, ∀ v ∈ AV,
        E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq k) ≤ E (uSeq (k + 1)) v (xiSeq k)) ∧
      (∀ k, ∀ ξ ∈ AXi,
        E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1)) ≤
          E (uSeq (k + 1)) (vSeq (k + 1)) ξ) := by rfl

/-- Stepwise three-stage monotonicity across the `ξ`, `v`, and `u` sub-solves at iteration `k`. -/
theorem IsThreeFieldAltMin.step_chain_le
    (h : IsThreeFieldAltMin E AU AV AXi uSeq vSeq xiSeq) (k : ℕ) :
    E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1)) ≤
        E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq k) ∧
      E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq k) ≤ E (uSeq (k + 1)) (vSeq k) (xiSeq k) ∧
      E (uSeq (k + 1)) (vSeq k) (xiSeq k) ≤ E (uSeq k) (vSeq k) (xiSeq k) := by
  rw [isThreeFieldAltMin_def] at h
  exact ⟨h.2.2.2.2.2 k (xiSeq k) (h.2.2.1 k),
    h.2.2.2.2.1 k (vSeq k) (h.2.1 k),
    h.2.2.2.1 k (uSeq k) (h.1 k)⟩

/-- Full iteration energy descent `E u_{k+1} v_{k+1} ξ_{k+1} ≤ E u_k v_k ξ_k`. -/
theorem IsThreeFieldAltMin.energy_succ_le
    (h : IsThreeFieldAltMin E AU AV AXi uSeq vSeq xiSeq) (k : ℕ) :
    E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1)) ≤ E (uSeq k) (vSeq k) (xiSeq k) := by
  obtain ⟨hxi, hv, hu⟩ := h.step_chain_le k
  exact hxi.trans (hv.trans hu)

/-- Global antitonicity of the three-field staggered energy sequence. -/
theorem IsThreeFieldAltMin.antitone_energy (h : IsThreeFieldAltMin E AU AV AXi uSeq vSeq xiSeq) :
    Antitone (fun k ↦ E (uSeq k) (vSeq k) (xiSeq k)) :=
  antitone_nat_of_succ_le h.energy_succ_le

private theorem finset_sum_staggered_energy_drop (E : U → V → Ξ → ℝ)
    (uSeq : ℕ → U) (vSeq : ℕ → V) (xiSeq : ℕ → Ξ) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        (E (uSeq k) (vSeq k) (xiSeq k) - E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1))) =
      E (uSeq 0) (vSeq 0) (xiSeq 0) - E (uSeq N) (vSeq N) (xiSeq N) :=
  Finset.sum_range_sub' (fun k ↦ E (uSeq k) (vSeq k) (xiSeq k)) N

/-- When `E` is nonnegative on `AU × AV × AXi`, the staggered energy sequence converges
monotonically to its nonnegative infimum and its successive drops have exact telescoping sum. -/
theorem IsThreeFieldAltMin.hasSum_energy_drop_and_tendsto
    (h : IsThreeFieldAltMin E AU AV AXi uSeq vSeq xiSeq)
    (hE : ∀ u ∈ AU, ∀ v ∈ AV, ∀ ξ ∈ AXi, 0 ≤ E u v ξ) :
    let EInf := ⨅ k, E (uSeq k) (vSeq k) (xiSeq k)
    0 ≤ EInf ∧
      Tendsto (fun k ↦ E (uSeq k) (vSeq k) (xiSeq k)) atTop (𝓝 EInf) ∧
      HasSum (fun k ↦ E (uSeq k) (vSeq k) (xiSeq k) -
        E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1)))
        (E (uSeq 0) (vSeq 0) (xiSeq 0) - EInf) := by
  have hdef := (isThreeFieldAltMin_def E AU AV AXi uSeq vSeq xiSeq).mp h
  have hnonneg : ∀ k, 0 ≤ E (uSeq k) (vSeq k) (xiSeq k) :=
    fun k ↦ hE (uSeq k) (hdef.1 k) (vSeq k) (hdef.2.1 k) (xiSeq k) (hdef.2.2.1 k)
  have hbdd : BddBelow (range fun k ↦ E (uSeq k) (vSeq k) (xiSeq k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  have htend := tendsto_atTop_ciInf h.antitone_energy hbdd
  have hdrop_nonneg : ∀ k, 0 ≤ E (uSeq k) (vSeq k) (xiSeq k) -
      E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1)) :=
    fun k ↦ sub_nonneg.mpr (h.energy_succ_le k)
  have hsum_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (E (uSeq k) (vSeq k) (xiSeq k) - E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1)))) atTop
      (𝓝 (E (uSeq 0) (vSeq 0) (xiSeq 0) - ⨅ k, E (uSeq k) (vSeq k) (xiSeq k))) := by
    simpa only [finset_sum_staggered_energy_drop] using
      htend.const_sub (E (uSeq 0) (vSeq 0) (xiSeq 0))
  exact ⟨le_ciInf hnonneg, htend,
    (hasSum_iff_tendsto_nat_of_nonneg hdrop_nonneg _).mpr hsum_tend⟩

/-- Unconditional convergence of the staggered energy sequence for any nonnegative functional on
`AU × AV × AXi`. -/
theorem IsThreeFieldAltMin.exists_tendsto_energy
    (h : IsThreeFieldAltMin E AU AV AXi uSeq vSeq xiSeq)
    (hE : ∀ u ∈ AU, ∀ v ∈ AV, ∀ ξ ∈ AXi, 0 ≤ E u v ξ) :
    ∃ EInf : ℝ, 0 ≤ EInf ∧ Tendsto (fun k ↦ E (uSeq k) (vSeq k) (xiSeq k)) atTop (𝓝 EInf) := by
  obtain ⟨h0, ht, -⟩ := h.hasSum_energy_drop_and_tendsto hE
  exact ⟨_, h0, ht⟩

/-- Summability of successive staggered energy drops and telescoping upper bound by the initial
energy `E (uSeq 0) (vSeq 0) (xiSeq 0)`. -/
theorem IsThreeFieldAltMin.summable_energy_drop
    (h : IsThreeFieldAltMin E AU AV AXi uSeq vSeq xiSeq)
    (hE : ∀ u ∈ AU, ∀ v ∈ AV, ∀ ξ ∈ AXi, 0 ≤ E u v ξ) :
    Summable (fun k ↦ E (uSeq k) (vSeq k) (xiSeq k) -
        E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1))) ∧
      (∑' k, (E (uSeq k) (vSeq k) (xiSeq k) -
        E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1)))) ≤
        E (uSeq 0) (vSeq 0) (xiSeq 0) := by
  obtain ⟨h0, -, hsum⟩ := h.hasSum_energy_drop_and_tendsto hE
  exact ⟨hsum.summable, hsum.tsum_eq.trans_le (sub_le_self _ h0)⟩

/-- Successive staggered energy drops converge to `0` as the iteration index tends to `∞`. -/
theorem IsThreeFieldAltMin.tendsto_energy_drop_zero
    (h : IsThreeFieldAltMin E AU AV AXi uSeq vSeq xiSeq)
    (hE : ∀ u ∈ AU, ∀ v ∈ AV, ∀ ξ ∈ AXi, 0 ≤ E u v ξ) :
    Tendsto (fun k ↦ E (uSeq k) (vSeq k) (xiSeq k) -
      E (uSeq (k + 1)) (vSeq (k + 1)) (xiSeq (k + 1))) atTop (𝓝 0) :=
  (h.summable_energy_drop hE).1.tendsto_atTop_zero

end ThreeFieldAltMin

/-! #### Non-vacuity instantiation on the three-field $\mathsf{AT1}$ energy density -/

/-- Pointwise three-field regularized $\mathsf{AT1}$ fracture energy density. -/
def at1ThreeFieldDensity (μ η Gc cv ζ α w : ℝ) (g v ξ : ℝ) : ℝ :=
  (μ / 2) * ((1 - η) * v ^ 2 + η) * g ^ 2 +
    (Gc / cv) * ((1 - v + ζ) / ξ + ξ * w ^ 2) + α * ξ

/-- Definitional formula for `at1ThreeFieldDensity`. -/
theorem at1ThreeFieldDensity_def (μ η Gc cv ζ α w g v ξ : ℝ) :
    at1ThreeFieldDensity μ η Gc cv ζ α w g v ξ =
      (μ / 2) * ((1 - η) * v ^ 2 + η) * g ^ 2 +
        (Gc / cv) * ((1 - v + ζ) / ξ + ξ * w ^ 2) + α * ξ := by rfl

/-- Nonnegativity of `at1ThreeFieldDensity` on admissible states `v ∈ [0, 1]` and `ξ > 0`. -/
theorem at1ThreeFieldDensity_nonneg {μ η Gc cv ζ α w : ℝ}
    (hμ : 0 ≤ μ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hGc : 0 ≤ Gc) (hcv : 0 < cv)
    (hζ : 0 ≤ ζ) (hα : 0 ≤ α) {g v ξ : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hξ : ξ ∈ Ioi (0 : ℝ)) :
    0 ≤ at1ThreeFieldDensity μ η Gc cv ζ α w g v ξ := by
  rw [at1ThreeFieldDensity_def]
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have h1v : 0 ≤ 1 - v + ζ := by linarith [hv.2]
  have hξ_pos : 0 < ξ := hξ
  positivity

/-- Closed-form optimal phase-field update on `[0, 1]` for homogeneous gradient `w = 0`. -/
def at1OptPhase (μ η Gc cv gLoad ξ : ℝ) : ℝ :=
  if 0 < (μ / 2) * (1 - η) * gLoad ^ 2 then
    min ((Gc / (cv * ξ)) / (2 * ((μ / 2) * (1 - η) * gLoad ^ 2))) 1
  else 1

/-- Definitional formula for `at1OptPhase`. -/
theorem at1OptPhase_def (μ η Gc cv gLoad ξ : ℝ) :
    at1OptPhase μ η Gc cv gLoad ξ =
      if 0 < (μ / 2) * (1 - η) * gLoad ^ 2 then
        min ((Gc / (cv * ξ)) / (2 * ((μ / 2) * (1 - η) * gLoad ^ 2))) 1
      else 1 := by rfl

/-- Closed-form optimal regularization length $\xi$ minimizing `at1ThreeFieldDensity` on
`(0, ∞)`. -/
def at1OptXi (Gc cv ζ α w v : ℝ) : ℝ :=
  Real.sqrt (((Gc / cv) * (1 - v + ζ)) / ((Gc / cv) * w ^ 2 + α))

/-- Definitional formula for `at1OptXi`. -/
theorem at1OptXi_def (Gc cv ζ α w v : ℝ) :
    at1OptXi Gc cv ζ α w v =
      Real.sqrt (((Gc / cv) * (1 - v + ζ)) / ((Gc / cv) * w ^ 2 + α)) := by rfl

private theorem at1OptPhase_mem_Icc {μ η Gc cv gLoad ξ : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hξ : 0 < ξ) :
    at1OptPhase μ η Gc cv gLoad ξ ∈ Icc (0 : ℝ) 1 := by
  rw [at1OptPhase_def]
  split_ifs
  · exact ⟨le_min (by positivity) zero_le_one, min_le_right _ 1⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem at1OptPhase_isMin {μ η Gc cv ζ α gLoad ξ : ℝ}
    (hμ : 0 < μ) (hη1 : η < 1) (hGc : 0 < Gc) (hcv : 0 < cv) (hξ : 0 < ξ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    at1ThreeFieldDensity μ η Gc cv ζ α 0 gLoad (at1OptPhase μ η Gc cv gLoad ξ) ξ ≤
      at1ThreeFieldDensity μ η Gc cv ζ α 0 gLoad v ξ := by
  set A := (μ / 2) * (1 - η) * gLoad ^ 2
  set B := Gc / (cv * ξ)
  have hB : 0 < B := by positivity
  have hA_nonneg : 0 ≤ A := by
    have : 0 < 1 - η := sub_pos.mpr hη1
    positivity
  have hdiff : ∀ v1 v2 : ℝ,
      at1ThreeFieldDensity μ η Gc cv ζ α 0 gLoad v2 ξ -
        at1ThreeFieldDensity μ η Gc cv ζ α 0 gLoad v1 ξ =
      (A * v2 ^ 2 - B * v2) - (A * v1 ^ 2 - B * v1) := fun v1 v2 ↦ by
    simp only [at1ThreeFieldDensity_def, A, B]
    ring
  suffices hquad : A * (at1OptPhase μ η Gc cv gLoad ξ) ^ 2 -
      B * (at1OptPhase μ η Gc cv gLoad ξ) ≤ A * v ^ 2 - B * v by
    linarith [hdiff (at1OptPhase μ η Gc cv gLoad ξ) v]
  rw [at1OptPhase_def]
  change (if 0 < A then min (B / (2 * A)) 1 else 1) |>
    fun v0 ↦ A * v0 ^ 2 - B * v0 ≤ A * v ^ 2 - B * v
  dsimp only
  split_ifs with hA
  · rcases le_or_gt (B / (2 * A)) 1 with hle | hgt
    · rw [min_eq_left hle]
      have hsq : 0 ≤ A * (v - B / (2 * A)) ^ 2 := by positivity
      have hid : A * v ^ 2 - B * v - (A * (B / (2 * A)) ^ 2 - B * (B / (2 * A))) =
          A * (v - B / (2 * A)) ^ 2 := by
        field_simp [hA.ne']
        ring
      linarith
    · rw [min_eq_right hgt.le]
      have h2AB : 2 * A < B := by
        linarith [(lt_div_iff₀ (show 0 < 2 * A by positivity)).mp hgt]
      have hprod : 0 ≤ (v - 1) * (A * (v + 1) - B) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hv.2) (by nlinarith [hv.2])
      linarith [show (v - 1) * (A * (v + 1) - B) = (A * v ^ 2 - B * v) - (A * 1 ^ 2 - B * 1)
        by ring]
  · rw [le_antisymm (not_lt.mp hA) hA_nonneg]
    nlinarith [hv.2]

private theorem at1OptXi_pos {Gc cv ζ α w v : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hα : 0 < α) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < at1OptXi Gc cv ζ α w v := by
  rw [at1OptXi_def]
  apply Real.sqrt_pos.mpr
  have h1v : 0 < 1 - v + ζ := by linarith [hv.2]
  have hden : 0 < (Gc / cv) * w ^ 2 + α := by
    have : 0 ≤ (Gc / cv) * w ^ 2 := by positivity
    linarith
  positivity

private theorem at1OptXi_isMin {μ η Gc cv ζ α w g v : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hα : 0 < α) (hv : v ∈ Icc (0 : ℝ) 1)
    {ξ : ℝ} (hξ : ξ ∈ Ioi (0 : ℝ)) :
    at1ThreeFieldDensity μ η Gc cv ζ α w g v (at1OptXi Gc cv ζ α w v) ≤
      at1ThreeFieldDensity μ η Gc cv ζ α w g v ξ := by
  set C := (Gc / cv) * (1 - v + ζ)
  set D := (Gc / cv) * w ^ 2 + α
  have h1v : 0 < 1 - v + ζ := by linarith [hv.2]
  have hC : 0 < C := by positivity
  have hD : 0 < D := by
    have : 0 ≤ (Gc / cv) * w ^ 2 := by positivity
    linarith
  have hξ_pos : 0 < ξ := hξ
  set ξ0 := at1OptXi Gc cv ζ α w v
  have hξ0_pos : 0 < ξ0 := at1OptXi_pos hGc hcv hζ hα hv
  have hξ0_eq : ξ0 = Real.sqrt (C / D) := at1OptXi_def Gc cv ζ α w v
  have hDξ0 : D * ξ0 ^ 2 = C := by
    rw [hξ0_eq, Real.sq_sqrt (div_nonneg hC.le hD.le), mul_div_cancel₀ C hD.ne']
  have hdiff : ∀ z : ℝ, at1ThreeFieldDensity μ η Gc cv ζ α w g v z =
      (μ / 2) * ((1 - η) * v ^ 2 + η) * g ^ 2 + (C / z + D * z) := fun z ↦ by
    simp only [at1ThreeFieldDensity_def, C, D]
    ring
  rw [hdiff ξ0, hdiff ξ]
  have hsq : 0 ≤ D * (ξ - ξ0) ^ 2 / ξ := by positivity
  have hid : (C / ξ + D * ξ) - (C / ξ0 + D * ξ0) = D * (ξ - ξ0) ^ 2 / ξ := by
    rw [← hDξ0]
    field_simp [hξ_pos.ne', hξ0_pos.ne']
    ring
  linarith

/-- Concrete alternating-minimization trajectory for the three-field $\mathsf{AT1}$ model. -/
def at1AltMinSeq (μ η Gc cv ζ α gLoad g0 v0 ξ0 : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (g0, v0, ξ0)
  | k + 1 =>
      let prev := at1AltMinSeq μ η Gc cv ζ α gLoad g0 v0 ξ0 k
      let vNext := at1OptPhase μ η Gc cv gLoad prev.2.2
      (gLoad, vNext, at1OptXi Gc cv ζ α 0 vNext)

/-- Definitional recursion formula for `at1AltMinSeq`. -/
theorem at1AltMinSeq_def (μ η Gc cv ζ α gLoad g0 v0 ξ0 : ℝ) (n : ℕ) :
    at1AltMinSeq μ η Gc cv ζ α gLoad g0 v0 ξ0 n =
      match n with
      | 0 => (g0, v0, ξ0)
      | k + 1 =>
          let prev := at1AltMinSeq μ η Gc cv ζ α gLoad g0 v0 ξ0 k
          let vNext := at1OptPhase μ η Gc cv gLoad prev.2.2
          (gLoad, vNext, at1OptXi Gc cv ζ α 0 vNext) := by
  cases n <;> rfl

/-- Initial state of `at1AltMinSeq`. -/
@[simp, grind =] theorem at1AltMinSeq_zero (μ η Gc cv ζ α gLoad g0 v0 ξ0 : ℝ) :
    at1AltMinSeq μ η Gc cv ζ α gLoad g0 v0 ξ0 0 = (g0, v0, ξ0) := by rfl

/-- Non-vacuity witness: for any positive physical parameters and initial admissible state,
`at1AltMinSeq` satisfies `IsThreeFieldAltMin` on `Ici gLoad × Icc 0 1 × Ioi 0`. -/
theorem isThreeFieldAltMin_at1Model {μ η Gc cv ζ α gLoad g0 v0 ξ0 : ℝ}
    (hμ : 0 < μ) (hη0 : 0 < η) (hη1 : η < 1) (hGc : 0 < Gc) (hcv : 0 < cv)
    (hζ : 0 < ζ) (hα : 0 < α) (hgLoad : 0 ≤ gLoad)
    (hg0 : g0 ∈ Ici gLoad) (hv0 : v0 ∈ Icc (0 : ℝ) 1) (hξ0 : ξ0 ∈ Ioi (0 : ℝ)) :
    let seq := at1AltMinSeq μ η Gc cv ζ α gLoad g0 v0 ξ0
    IsThreeFieldAltMin (at1ThreeFieldDensity μ η Gc cv ζ α 0)
      (Ici gLoad) (Icc 0 1) (Ioi 0)
      (fun k ↦ (seq k).1) (fun k ↦ (seq k).2.1) (fun k ↦ (seq k).2.2) := by
  intro seq
  have hadm : ∀ k, (seq k).1 ∈ Ici gLoad ∧ (seq k).2.1 ∈ Icc (0 : ℝ) 1 ∧
      (seq k).2.2 ∈ Ioi (0 : ℝ) := fun k ↦ by
    induction k with
    | zero => exact ⟨hg0, hv0, hξ0⟩
    | succ m ih =>
      have hvNext := at1OptPhase_mem_Icc (μ := μ) (η := η) (gLoad := gLoad) hGc hcv ih.2.2
      exact ⟨le_rfl, hvNext, at1OptXi_pos hGc hcv hζ hα hvNext⟩
  rw [isThreeFieldAltMin_def]
  refine ⟨fun k ↦ (hadm k).1, fun k ↦ (hadm k).2.1, fun k ↦ (hadm k).2.2, ?_, ?_, ?_⟩
  · intro k u hu
    change at1ThreeFieldDensity μ η Gc cv ζ α 0 gLoad (seq k).2.1 (seq k).2.2 ≤
      at1ThreeFieldDensity μ η Gc cv ζ α 0 u (seq k).2.1 (seq k).2.2
    simp only [at1ThreeFieldDensity_def]
    have hcoeff : 0 ≤ (μ / 2) * ((1 - η) * (seq k).2.1 ^ 2 + η) := by
      have : 0 < 1 - η := sub_pos.mpr hη1
      positivity
    have hsq : gLoad ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg hgLoad, abs_of_nonneg (hgLoad.trans hu)]
      exact hu)
    nlinarith
  · intro k v hv
    exact at1OptPhase_isMin hμ hη1 hGc hcv (hadm k).2.2 hv
  · intro k ξ hξ
    exact at1OptXi_isMin hGc hcv hζ hα (hadm (k + 1)).2.1 hξ

/-! ### Part 3: $\xi$-Driven AMR Marking, Dyadic Hierarchy Bounds, and Finite Termination -/

section AMR

variable {ι : Type*}

/-- Element-level adaptive mesh refinement flag: `xiElem < xiRefine ∧ hMin < hElem`. -/
def IsAMRFlagged (xiRefine hMin xiElem hElem : ℝ) : Prop := xiElem < xiRefine ∧ hMin < hElem

/-- Definitional formula for `IsAMRFlagged`. -/
theorem isAMRFlagged_def (xiRefine hMin xiElem hElem : ℝ) :
    IsAMRFlagged xiRefine hMin xiElem hElem ↔ xiElem < xiRefine ∧ hMin < hElem := by rfl

/-- Logical characterization of `IsAMRFlagged`. -/
@[simp, grind =] theorem isAMRFlagged_iff (xiRefine hMin xiElem hElem : ℝ) :
    IsAMRFlagged xiRefine hMin xiElem hElem ↔ xiElem < xiRefine ∧ hMin < hElem := by rfl

/-- Decidability of `IsAMRFlagged` via classical real order comparison. -/
instance instDecidableIsAMRFlagged (xiRefine hMin xiElem hElem : ℝ) :
    Decidable (IsAMRFlagged xiRefine hMin xiElem hElem) := Classical.propDecidable _

/-- No element with diameter `hElem ≤ hMin` is ever flagged for refinement. -/
theorem not_isAMRFlagged_of_le_hMin {xiRefine hMin xiElem hElem : ℝ} (h : hElem ≤ hMin) :
    ¬ IsAMRFlagged xiRefine hMin xiElem hElem :=
  fun hflag ↦ (not_lt.mpr h) ((isAMRFlagged_iff _ _ _ _).mp hflag).2

/-- Subset of mesh elements in `T` flagged for adaptive refinement. -/
def amrFlaggedElements (T : Finset ι) (xiRefine hMin : ℝ) (xiElem hElem : ι → ℝ) : Finset ι :=
  T.filter fun e ↦ xiElem e < xiRefine ∧ hMin < hElem e

/-- Definitional formula for `amrFlaggedElements`. -/
theorem amrFlaggedElements_def (T : Finset ι) (xiRefine hMin : ℝ) (xiElem hElem : ι → ℝ) :
    amrFlaggedElements T xiRefine hMin xiElem hElem =
      T.filter fun e ↦ xiElem e < xiRefine ∧ hMin < hElem e := by rfl

/-- Membership characterization for `amrFlaggedElements`. -/
@[simp, grind =] theorem mem_amrFlaggedElements_iff {T : Finset ι} {xiRefine hMin : ℝ}
    {xiElem hElem : ι → ℝ} {e : ι} :
    e ∈ amrFlaggedElements T xiRefine hMin xiElem hElem ↔
      e ∈ T ∧ xiElem e < xiRefine ∧ hMin < hElem e := by
  rw [amrFlaggedElements_def, Finset.mem_filter]

/-- No element satisfying `hElem e ≤ hMin` belongs to `amrFlaggedElements`. -/
theorem notMem_amrFlaggedElements_of_le_hMin {T : Finset ι} {xiRefine hMin : ℝ}
    {xiElem hElem : ι → ℝ} {e : ι} (h : hElem e ≤ hMin) :
    e ∉ amrFlaggedElements T xiRefine hMin xiElem hElem := by
  rw [mem_amrFlaggedElements_iff]
  exact fun hm ↦ (not_lt.mpr h) hm.2.2

/-- Boolean indicator recording whether at least one element of `T` was marked for refinement. -/
def amrRefinementOccurred (T : Finset ι) (xiRefine hMin : ℝ) (xiElem hElem : ι → ℝ) : Bool :=
  decide ((amrFlaggedElements T xiRefine hMin xiElem hElem).Nonempty)

/-- Definitional formula for `amrRefinementOccurred`. -/
theorem amrRefinementOccurred_def (T : Finset ι) (xiRefine hMin : ℝ) (xiElem hElem : ι → ℝ) :
    amrRefinementOccurred T xiRefine hMin xiElem hElem =
      decide ((amrFlaggedElements T xiRefine hMin xiElem hElem).Nonempty) := by rfl

/-- `amrFlaggedElements` is empty if and only if `amrRefinementOccurred` is `false`. -/
@[simp, grind =] theorem amrFlaggedElements_eq_empty_iff_refinementOccurred_false (T : Finset ι)
    (xiRefine hMin : ℝ) (xiElem hElem : ι → ℝ) :
    amrFlaggedElements T xiRefine hMin xiElem hElem = ∅ ↔
      amrRefinementOccurred T xiRefine hMin xiElem hElem = false := by
  rw [amrRefinementOccurred_def, decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]

/-- `amrFlaggedElements` is empty if and only if no element of `T` satisfies `IsAMRFlagged`. -/
theorem amrFlaggedElements_eq_empty_iff_forall_not_flagged (T : Finset ι)
    (xiRefine hMin : ℝ) (xiElem hElem : ι → ℝ) :
    amrFlaggedElements T xiRefine hMin xiElem hElem = ∅ ↔
      ∀ e ∈ T, ¬ IsAMRFlagged xiRefine hMin (xiElem e) (hElem e) := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_amrFlaggedElements_iff, isAMRFlagged_iff,
    not_and]

/-- Dyadic cell-size update with coarsening floor at `hMin`. -/
def amrNextCellSize (xiRefine hMin xiElem hElem : ℝ) : ℝ :=
  if xiElem < xiRefine ∧ hMin < hElem then max (hElem / 2) hMin else max hElem hMin

/-- Definitional formula for `amrNextCellSize`. -/
theorem amrNextCellSize_def (xiRefine hMin xiElem hElem : ℝ) :
    amrNextCellSize xiRefine hMin xiElem hElem =
      if xiElem < xiRefine ∧ hMin < hElem then max (hElem / 2) hMin else max hElem hMin := by rfl

/-- Pure dyadic bisection cell-size operator halving `hElem` whenever `IsAMRFlagged` holds. -/
def amrBisectCellSize (xiRefine hMin xiElem hElem : ℝ) : ℝ :=
  if xiElem < xiRefine ∧ hMin < hElem then hElem / 2 else hElem

/-- Definitional formula for `amrBisectCellSize`. -/
theorem amrBisectCellSize_def (xiRefine hMin xiElem hElem : ℝ) :
    amrBisectCellSize xiRefine hMin xiElem hElem =
      if xiElem < xiRefine ∧ hMin < hElem then hElem / 2 else hElem := by rfl

/-- Unconditional coarsening-floor lower bound `hMin ≤ amrNextCellSize`. -/
theorem hMin_le_amrNextCellSize (xiRefine hMin xiElem hElem : ℝ) :
    hMin ≤ amrNextCellSize xiRefine hMin xiElem hElem := by
  rw [amrNextCellSize_def]
  split_ifs <;> exact le_max_right _ hMin

/-- Any element with `hElem ≤ hMin` is mapped to `hMin` by `amrNextCellSize`. -/
@[simp, grind =] theorem amrNextCellSize_eq_hMin_of_le {xiRefine hMin xiElem hElem : ℝ}
    (h : hElem ≤ hMin) : amrNextCellSize xiRefine hMin xiElem hElem = hMin := by
  rw [amrNextCellSize_def]
  split_ifs with hf
  · exact absurd hf.2 (not_lt.mpr h)
  · exact max_eq_right h

/-- Any element with `hElem ≤ hMin` is left fixed by `amrBisectCellSize`. -/
@[simp, grind =] theorem amrBisectCellSize_eq_self_of_le {xiRefine hMin xiElem hElem : ℝ}
    (h : hElem ≤ hMin) : amrBisectCellSize xiRefine hMin xiElem hElem = hElem := by
  rw [amrBisectCellSize_def]
  split_ifs with hf
  · exact absurd hf.2 (not_lt.mpr h)
  · rfl

/-- Exact bridge `amrNextCellSize = max (amrBisectCellSize ...) hMin`. -/
theorem amrNextCellSize_eq_max_amrBisectCellSize (xiRefine hMin xiElem hElem : ℝ) :
    amrNextCellSize xiRefine hMin xiElem hElem =
      max (amrBisectCellSize xiRefine hMin xiElem hElem) hMin := by
  rw [amrNextCellSize_def, amrBisectCellSize_def]
  split_ifs <;> rfl

/-- Dyadic mesh diameter `h0 / 2 ^ level` at refinement depth `level` from coarse size `h0`. -/
def dyadicMeshSize (h0 : ℝ) (level : ℕ) : ℝ := h0 / 2 ^ level

/-- Definitional formula for `dyadicMeshSize`. -/
theorem dyadicMeshSize_def (h0 : ℝ) (level : ℕ) : dyadicMeshSize h0 level = h0 / 2 ^ level := by rfl

/-- Coarse level `0` recovers `h0`. -/
@[simp, grind =] theorem dyadicMeshSize_zero (h0 : ℝ) : dyadicMeshSize h0 0 = h0 := by
  simp [dyadicMeshSize_def]

/-- Incrementing the refinement level by `1` halves `dyadicMeshSize`. -/
@[simp, grind =] theorem dyadicMeshSize_succ (h0 : ℝ) (level : ℕ) :
    dyadicMeshSize h0 (level + 1) = dyadicMeshSize h0 level / 2 := by
  rw [dyadicMeshSize_def, dyadicMeshSize_def, pow_succ, div_div]

/-- Two-sided dyadic mesh-size invariant for `level ≤ maxRefinements` and `0 ≤ h0`. -/
theorem dyadicMeshSize_bounds {h0 : ℝ} (hh0 : 0 ≤ h0) {level maxRefinements : ℕ}
    (hlev : level ≤ maxRefinements) :
    h0 / 2 ^ maxRefinements ≤ h0 / 2 ^ level ∧ h0 / 2 ^ level ≤ h0 := by
  have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ level := one_le_pow₀ (by norm_num)
  have hp2 : (2 : ℝ) ^ level ≤ (2 : ℝ) ^ maxRefinements := pow_le_pow_right₀ (by norm_num) hlev
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ level := by positivity
  exact ⟨div_le_div_of_nonneg_left hh0 hp_pos hp2,
    by simpa using div_le_div_of_nonneg_left hh0 zero_lt_one hp1⟩

/-- Concrete dyadic mesh bounds for $h_0 = 2^{-6}$ and at most $4$ refinements
($h_{\min} = 2^{-10}$): $2^{-10} \le 2^{-(6 + \mathrm{level})} \le 2^{-6}$ for `level ≤ 4`. -/
theorem section45_dyadic_mesh_bounds {level : ℕ} (hlev : level ≤ 4) :
    (1 : ℝ) / 2 ^ 10 ≤ (1 : ℝ) / 2 ^ (6 + level) ∧
      (1 : ℝ) / 2 ^ (6 + level) ≤ (1 : ℝ) / 2 ^ 6 := by
  have h := dyadicMeshSize_bounds (h0 := (1 : ℝ) / 2 ^ 6) (by positivity) hlev
  have h10 : ((1 : ℝ) / 2 ^ 6) / 2 ^ 4 = (1 : ℝ) / 2 ^ 10 := by norm_num
  have h6 : ((1 : ℝ) / 2 ^ 6) / 2 ^ level = (1 : ℝ) / 2 ^ (6 + level) := by
    rw [div_div, ← pow_add]
  rwa [h10, h6] at h

/-- For `0 < h0`, `h0 / 2 ^ maxRefinements < h0 / 2 ^ level ↔ level < maxRefinements`. -/
theorem dyadicMeshSize_gt_min_iff {h0 : ℝ} (hh0 : 0 < h0) (level maxRefinements : ℕ) :
    h0 / 2 ^ maxRefinements < h0 / 2 ^ level ↔ level < maxRefinements := by
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ maxRefinements := by positivity
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ level := by positivity
  rw [div_lt_div_iff₀ hp1 hp2, mul_lt_mul_iff_right₀ hh0]
  exact pow_lt_pow_iff_right₀ (by norm_num)

/-- Compatibility of `dyadicMeshSize` with both `amrNextCellSize` and `amrBisectCellSize`. -/
theorem dyadicMeshSize_step_eq {h0 : ℝ} (hh0 : 0 < h0) {level maxRefinements : ℕ}
    (hlev : level ≤ maxRefinements) (xiRefine xiElem : ℝ) :
    let hMin := h0 / 2 ^ maxRefinements
    let nextLevel := if xiElem < xiRefine ∧ level < maxRefinements then level + 1 else level
    dyadicMeshSize h0 nextLevel =
        amrNextCellSize xiRefine hMin xiElem (dyadicMeshSize h0 level) ∧
      dyadicMeshSize h0 nextLevel =
        amrBisectCellSize xiRefine hMin xiElem (dyadicMeshSize h0 level) := by
  have hiff : h0 / 2 ^ maxRefinements < dyadicMeshSize h0 level ↔ level < maxRefinements := by
    rw [dyadicMeshSize_def]
    exact dyadicMeshSize_gt_min_iff hh0 level maxRefinements
  constructor
  · simp only [amrNextCellSize_def, hiff]
    split_ifs with hf
    · rw [← dyadicMeshSize_succ, dyadicMeshSize_def]
      exact (max_eq_left (dyadicMeshSize_bounds hh0.le (Nat.succ_le_of_lt hf.2)).1).symm
    · rw [dyadicMeshSize_def]
      exact (max_eq_left (dyadicMeshSize_bounds hh0.le hlev).1).symm
  · simp only [amrBisectCellSize_def, hiff]
    split_ifs with hf
    · exact dyadicMeshSize_succ h0 level
    · rfl

/-- One adaptive mesh refinement sweep on element levels over `T`. -/
def amrLevelSweep (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    (xi : ι → ℝ) (levels : ι → ℕ) (e : ι) : ℕ :=
  @ite ℕ (e ∈ T ∧ xi e < xiRefine ∧ levels e < maxLevel) (Classical.propDecidable _)
    (levels e + 1) (levels e)

/-- Definitional formula for `amrLevelSweep`. -/
theorem amrLevelSweep_def (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    (xi : ι → ℝ) (levels : ι → ℕ) (e : ι) :
    amrLevelSweep T xiRefine maxLevel xi levels e =
      @ite ℕ (e ∈ T ∧ xi e < xiRefine ∧ levels e < maxLevel) (Classical.propDecidable _)
        (levels e + 1) (levels e) := by rfl

private theorem amrLevelSweep_of_active {T : Finset ι} {xiRefine : ℝ} {maxLevel : ℕ}
    {xi : ι → ℝ} {levels : ι → ℕ} {e : ι}
    (h : e ∈ T ∧ xi e < xiRefine ∧ levels e < maxLevel) :
    amrLevelSweep T xiRefine maxLevel xi levels e = levels e + 1 := by
  rw [amrLevelSweep_def]
  split_ifs
  rfl

private theorem amrLevelSweep_of_not_active {T : Finset ι} {xiRefine : ℝ} {maxLevel : ℕ}
    {xi : ι → ℝ} {levels : ι → ℕ} {e : ι}
    (h : ¬ (e ∈ T ∧ xi e < xiRefine ∧ levels e < maxLevel)) :
    amrLevelSweep T xiRefine maxLevel xi levels e = levels e := by
  rw [amrLevelSweep_def]
  split_ifs
  rfl

/-- Trajectory of element refinement levels across successive AMR sweeps driven by `xiSeq`. -/
def amrLevelTrajectory (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    (levels0 : ι → ℕ) (xiSeq : ℕ → ι → ℝ) : ℕ → ι → ℕ
  | 0 => levels0
  | s + 1 => amrLevelSweep T xiRefine maxLevel (xiSeq s)
      (amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq s)

/-- Definitional recursion formula for `amrLevelTrajectory`. -/
theorem amrLevelTrajectory_def (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    (levels0 : ι → ℕ) (xiSeq : ℕ → ι → ℝ) (n : ℕ) :
    amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq n =
      match n with
      | 0 => levels0
      | s + 1 => amrLevelSweep T xiRefine maxLevel (xiSeq s)
          (amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq s) := by
  cases n <;> rfl

/-- Initial sweep `0` of `amrLevelTrajectory`. -/
@[simp, grind =] theorem amrLevelTrajectory_zero (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    (levels0 : ι → ℕ) (xiSeq : ℕ → ι → ℝ) :
    amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq 0 = levels0 := by rfl

/-- Successor sweep recursion for `amrLevelTrajectory`. -/
@[simp, grind =] theorem amrLevelTrajectory_succ (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    (levels0 : ι → ℕ) (xiSeq : ℕ → ι → ℝ) (s : ℕ) :
    amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq (s + 1) =
      amrLevelSweep T xiRefine maxLevel (xiSeq s)
        (amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq s) := by rfl

/-- Element levels never decrease along `amrLevelTrajectory`. -/
theorem amrLevelTrajectory_le_succ (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    (levels0 : ι → ℕ) (xiSeq : ℕ → ι → ℝ) (s : ℕ) (e : ι) :
    amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq s e ≤
      amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq (s + 1) e := by
  rw [amrLevelTrajectory_succ]
  by_cases h : e ∈ T ∧ xiSeq s e < xiRefine ∧
      amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq s e < maxLevel
  · rw [amrLevelSweep_of_active h]
    exact Nat.le_succ _
  · rw [amrLevelSweep_of_not_active h]

/-- If `levels0 e ≤ maxLevel` for all `e ∈ T`, then `levels_s e ≤ maxLevel` for all sweeps `s`. -/
theorem amrLevelTrajectory_le_maxLevel (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    {levels0 : ι → ℕ} (xiSeq : ℕ → ι → ℝ) (h0 : ∀ e ∈ T, levels0 e ≤ maxLevel)
    (s : ℕ) {e : ι} (he : e ∈ T) :
    amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq s e ≤ maxLevel := by
  induction s with
  | zero => exact h0 e he
  | succ k ih =>
    rw [amrLevelTrajectory_succ]
    by_cases hf : e ∈ T ∧ xiSeq k e < xiRefine ∧
        amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq k e < maxLevel
    · rw [amrLevelSweep_of_active hf]
      exact Nat.succ_le_of_lt hf.2.2
    · rw [amrLevelSweep_of_not_active hf]
      exact ih

private theorem sum_range_nat_sub_of_monotone (L : ℕ → ℕ) (hL : ∀ s, L s ≤ L (s + 1)) (S : ℕ) :
    L 0 + ∑ s ∈ Finset.range S, (L (s + 1) - L s) = L S := by
  induction S with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hk := hL k
    omega

private theorem sum_range_nat_sub_of_antitone (P : ℕ → ℕ) (hP : ∀ s, P (s + 1) ≤ P s) (S : ℕ) :
    ∑ s ∈ Finset.range S, (P s - P (s + 1)) + P S = P 0 := by
  induction S with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_assoc, Nat.sub_add_cancel (hP k), ih]

/-- Single-cell refinement bound: across any horizon `S`, an element `e ∈ T` with
`levels0 e ≤ maxLevel` is refined in at most `maxLevel - levels0 e` sweeps. -/
theorem card_cellRefinedSweeps_le (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    {levels0 : ι → ℕ} (xiSeq : ℕ → ι → ℝ) (h0 : ∀ e ∈ T, levels0 e ≤ maxLevel)
    {e : ι} (he : e ∈ T) (S : ℕ) :
    let levels := amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq
    ((Finset.range S).filter (fun s ↦ xiSeq s e < xiRefine ∧ levels s e < maxLevel)).card ≤
      maxLevel - levels0 e := by
  classical
  intro levels
  have htel := sum_range_nat_sub_of_monotone (fun s ↦ levels s e)
    (fun s ↦ amrLevelTrajectory_le_succ T xiRefine maxLevel levels0 xiSeq s e) S
  have hcard :
      ((Finset.range S).filter (fun s ↦ xiSeq s e < xiRefine ∧ levels s e < maxLevel)).card =
        ∑ s ∈ Finset.range S, (levels (s + 1) e - levels s e) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (if xiSeq s e < xiRefine ∧ levels s e < maxLevel then 1 else 0) =
      amrLevelSweep T xiRefine maxLevel (xiSeq s) (levels s) e - levels s e
    by_cases hf : xiSeq s e < xiRefine ∧ levels s e < maxLevel
    · rw [amrLevelSweep_of_active ⟨he, hf⟩]
      simp [hf]
    · rw [amrLevelSweep_of_not_active (fun hm ↦ hf hm.2)]
      simp [hf]
  have hS_le : levels S e ≤ maxLevel :=
    amrLevelTrajectory_le_maxLevel T xiRefine maxLevel xiSeq h0 S he
  have h0_eq : levels 0 e = levels0 e := by simp [levels]
  omega

/-- Mesh-wide active-sweep bound: across any horizon `S`, the number of AMR sweeps in which at
least one element of `T` is refined is at most `∑ e ∈ T, (maxLevel - levels0 e)` and hence at most
`T.card * maxLevel`. -/
theorem card_activeLevelSweeps_le (T : Finset ι) (xiRefine : ℝ) (maxLevel : ℕ)
    (levels0 : ι → ℕ) (xiSeq : ℕ → ι → ℝ) (S : ℕ) :
    let levels := amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq
    let active := (Finset.range S).filter
      (fun s ↦ ∃ e ∈ T, xiSeq s e < xiRefine ∧ levels s e < maxLevel)
    active.card ≤ ∑ e ∈ T, (maxLevel - levels0 e) ∧ active.card ≤ T.card * maxLevel := by
  classical
  intro levels active
  let P : ℕ → ℕ := fun s ↦ ∑ e ∈ T, (maxLevel - levels s e)
  have hP_anti : ∀ s, P (s + 1) ≤ P s := fun s ↦
    Finset.sum_le_sum fun e _ ↦
      Nat.sub_le_sub_left (amrLevelTrajectory_le_succ T xiRefine maxLevel levels0 xiSeq s e) _
  have hP_drop : ∀ s, (∃ e ∈ T, xiSeq s e < xiRefine ∧ levels s e < maxLevel) →
      1 ≤ P s - P (s + 1) := by
    rintro s ⟨e0, he0, hxi0, hlt0⟩
    have hstrict : P (s + 1) < P s := by
      refine Finset.sum_lt_sum (fun e _ ↦ Nat.sub_le_sub_left
        (amrLevelTrajectory_le_succ T xiRefine maxLevel levels0 xiSeq s e) _) ⟨e0, he0, ?_⟩
      change maxLevel - amrLevelSweep T xiRefine maxLevel (xiSeq s) (levels s) e0 <
        maxLevel - levels s e0
      rw [amrLevelSweep_of_active ⟨he0, hxi0, hlt0⟩]
      omega
    omega
  have hcard_le : active.card ≤ ∑ s ∈ Finset.range S, (P s - P (s + 1)) := by
    calc active.card
        = ∑ _s ∈ active, 1 := by simp
      _ ≤ ∑ s ∈ active, (P s - P (s + 1)) :=
          Finset.sum_le_sum fun s hs ↦ hP_drop s (Finset.mem_filter.mp hs).2
      _ ≤ ∑ s ∈ Finset.range S, (P s - P (s + 1)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htel := sum_range_nat_sub_of_antitone P hP_anti S
  have hP0_eq : P 0 = ∑ e ∈ T, (maxLevel - levels0 e) := by simp [P, levels]
  have hle_P0 : active.card ≤ ∑ e ∈ T, (maxLevel - levels0 e) := by omega
  have hP0_le : ∑ e ∈ T, (maxLevel - levels0 e) ≤ T.card * maxLevel := by
    calc ∑ e ∈ T, (maxLevel - levels0 e)
        ≤ ∑ _e ∈ T, maxLevel := Finset.sum_le_sum fun e _ ↦ Nat.sub_le _ _
      _ = T.card * maxLevel := by simp
  exact ⟨hle_P0, hle_P0.trans hP0_le⟩

/-- Unconditional finite-sweep AMR termination on dyadic meshes: for `0 < h0`, there always exists
a sweep `s ≤ T.card * maxLevel` at which `amrFlaggedElements` is empty. -/
theorem exists_levelSweep_flagged_empty (T : Finset ι) {h0 : ℝ} (hh0 : 0 < h0)
    (xiRefine : ℝ) (maxLevel : ℕ) (levels0 : ι → ℕ) (xiSeq : ℕ → ι → ℝ) :
    let levels := amrLevelTrajectory T xiRefine maxLevel levels0 xiSeq
    let hMin := h0 / 2 ^ maxLevel
    ∃ s ≤ T.card * maxLevel,
      amrFlaggedElements T xiRefine hMin (xiSeq s) (fun e ↦ dyadicMeshSize h0 (levels s e)) = ∅ ∧
      amrRefinementOccurred T xiRefine hMin (xiSeq s)
        (fun e ↦ dyadicMeshSize h0 (levels s e)) = false := by
  classical
  intro levels hMin
  let S := T.card * maxLevel + 1
  let active := (Finset.range S).filter
    (fun s ↦ ∃ e ∈ T, xiSeq s e < xiRefine ∧ levels s e < maxLevel)
  have hcard : active.card < (Finset.range S).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (card_activeLevelSweeps_le T xiRefine maxLevel levels0 xiSeq S).2
  obtain ⟨s, hs_range, hs_not_active⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hs_le : s ≤ T.card * maxLevel := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_range)
  have hs_no : ¬ ∃ e ∈ T, xiSeq s e < xiRefine ∧ levels s e < maxLevel := fun hex ↦
    hs_not_active (Finset.mem_filter.mpr ⟨hs_range, hex⟩)
  have hemp : amrFlaggedElements T xiRefine hMin (xiSeq s)
      (fun e ↦ dyadicMeshSize h0 (levels s e)) = ∅ := by
    rw [amrFlaggedElements_eq_empty_iff_forall_not_flagged]
    intro e he hflag
    rw [isAMRFlagged_iff, dyadicMeshSize_def, dyadicMeshSize_gt_min_iff hh0] at hflag
    exact hs_no ⟨e, he, hflag.1, hflag.2⟩
  exact ⟨s, hs_le, hemp,
    (amrFlaggedElements_eq_empty_iff_refinementOccurred_false _ _ _ _ _).mp hemp⟩

/-- Element-diameter trajectory generated by iterating `amrBisectCellSize` along `xiSeq`. -/
def amrBisectTrajectory (xiRefine hMin : ℝ) (h0 : ι → ℝ) (xiSeq : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => h0
  | s + 1 => fun e ↦ amrBisectCellSize xiRefine hMin (xiSeq s e)
      (amrBisectTrajectory xiRefine hMin h0 xiSeq s e)

/-- Definitional recursion formula for `amrBisectTrajectory`. -/
theorem amrBisectTrajectory_def (xiRefine hMin : ℝ) (h0 : ι → ℝ) (xiSeq : ℕ → ι → ℝ) (n : ℕ) :
    amrBisectTrajectory xiRefine hMin h0 xiSeq n =
      match n with
      | 0 => h0
      | s + 1 => fun e ↦ amrBisectCellSize xiRefine hMin (xiSeq s e)
          (amrBisectTrajectory xiRefine hMin h0 xiSeq s e) := by
  cases n <;> rfl

/-- Initial sweep `0` of `amrBisectTrajectory`. -/
@[simp, grind =] theorem amrBisectTrajectory_zero (xiRefine hMin : ℝ) (h0 : ι → ℝ)
    (xiSeq : ℕ → ι → ℝ) : amrBisectTrajectory xiRefine hMin h0 xiSeq 0 = h0 := by rfl

/-- Successor sweep recursion for `amrBisectTrajectory`. -/
@[simp, grind =] theorem amrBisectTrajectory_succ (xiRefine hMin : ℝ) (h0 : ι → ℝ)
    (xiSeq : ℕ → ι → ℝ) (s : ℕ) (e : ι) :
    amrBisectTrajectory xiRefine hMin h0 xiSeq (s + 1) e =
      amrBisectCellSize xiRefine hMin (xiSeq s e)
        (amrBisectTrajectory xiRefine hMin h0 xiSeq s e) := by rfl

/-- Element-diameter trajectory generated by iterating `amrNextCellSize` along `xiSeq`. -/
def amrNextTrajectory (xiRefine hMin : ℝ) (h0 : ι → ℝ) (xiSeq : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => h0
  | s + 1 => fun e ↦ amrNextCellSize xiRefine hMin (xiSeq s e)
      (amrNextTrajectory xiRefine hMin h0 xiSeq s e)

/-- Definitional recursion formula for `amrNextTrajectory`. -/
theorem amrNextTrajectory_def (xiRefine hMin : ℝ) (h0 : ι → ℝ) (xiSeq : ℕ → ι → ℝ) (n : ℕ) :
    amrNextTrajectory xiRefine hMin h0 xiSeq n =
      match n with
      | 0 => h0
      | s + 1 => fun e ↦ amrNextCellSize xiRefine hMin (xiSeq s e)
          (amrNextTrajectory xiRefine hMin h0 xiSeq s e) := by
  cases n <;> rfl

/-- Initial sweep `0` of `amrNextTrajectory`. -/
@[simp, grind =] theorem amrNextTrajectory_zero (xiRefine hMin : ℝ) (h0 : ι → ℝ)
    (xiSeq : ℕ → ι → ℝ) : amrNextTrajectory xiRefine hMin h0 xiSeq 0 = h0 := by rfl

/-- Successor sweep recursion for `amrNextTrajectory`. -/
@[simp, grind =] theorem amrNextTrajectory_succ (xiRefine hMin : ℝ) (h0 : ι → ℝ)
    (xiSeq : ℕ → ι → ℝ) (s : ℕ) (e : ι) :
    amrNextTrajectory xiRefine hMin h0 xiSeq (s + 1) e =
      amrNextCellSize xiRefine hMin (xiSeq s e)
        (amrNextTrajectory xiRefine hMin h0 xiSeq s e) := by rfl

private theorem amrBisectTrajectory_mul_two_pow (xiRefine hMin : ℝ) (h0 : ι → ℝ)
    (xiSeq : ℕ → ι → ℝ) (S : ℕ) (e : ι) :
    amrBisectTrajectory xiRefine hMin h0 xiSeq S e *
      (2 : ℝ) ^ (((Finset.range S).filter (fun s ↦ IsAMRFlagged xiRefine hMin (xiSeq s e)
        (amrBisectTrajectory xiRefine hMin h0 xiSeq s e))).card) = h0 e := by
  induction S with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert, amrBisectTrajectory_succ, amrBisectCellSize_def]
    by_cases hf : xiSeq k e < xiRefine ∧ hMin < amrBisectTrajectory xiRefine hMin h0 xiSeq k e
    · have hflag : IsAMRFlagged xiRefine hMin (xiSeq k e)
          (amrBisectTrajectory xiRefine hMin h0 xiSeq k e) := (isAMRFlagged_iff _ _ _ _).mpr hf
      simp only [hf, hflag, and_self, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun hm ↦ (Finset.mem_range.mp
        (Finset.mem_filter.mp hm).1).false), pow_succ]
      linarith [ih]
    · have hnot : ¬ IsAMRFlagged xiRefine hMin (xiSeq k e)
          (amrBisectTrajectory xiRefine hMin h0 xiSeq k e) :=
        fun hm ↦ hf ((isAMRFlagged_iff _ _ _ _).mp hm)
      simp only [hf, hnot, ↓reduceIte]
      exact ih

/-- Sharp per-element halving bound: for any `0 < hMin` and real initial diameter `h0 e`, element
`e` is flagged at most `Nat.clog 2 ⌈h0 e / hMin⌉₊` times across any finite number `S` of sweeps. -/
theorem card_amrBisect_flagged_sweeps_le (xiRefine : ℝ) {hMin : ℝ} (hhMin : 0 < hMin)
    (h0 : ι → ℝ) (xiSeq : ℕ → ι → ℝ) (e : ι) (S : ℕ) :
    let hSeq := amrBisectTrajectory xiRefine hMin h0 xiSeq
    ((Finset.range S).filter
      (fun s ↦ IsAMRFlagged xiRefine hMin (xiSeq s e) (hSeq s e))).card ≤
      Nat.clog 2 ⌈h0 e / hMin⌉₊ := by
  intro hSeq
  set F := (Finset.range S).filter (fun s ↦ IsAMRFlagged xiRefine hMin (xiSeq s e) (hSeq s e))
  set M := Nat.clog 2 ⌈h0 e / hMin⌉₊
  by_contra hlt
  push Not at hlt
  have hF_nonempty : F.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
  set smax := F.max' hF_nonempty
  have hsmax_mem : smax ∈ F := Finset.max'_mem F hF_nonempty
  have hsmax_flag : IsAMRFlagged xiRefine hMin (xiSeq smax e) (hSeq smax e) :=
    (Finset.mem_filter.mp hsmax_mem).2
  let Fprev := (Finset.range smax).filter
    (fun s ↦ IsAMRFlagged xiRefine hMin (xiSeq s e) (hSeq s e))
  have hsub : F.erase smax ⊆ Fprev := fun s hs ↦ by
    obtain ⟨hne, hsF⟩ := Finset.mem_erase.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_le_of_ne (Finset.le_max' F s hsF) hne), (Finset.mem_filter.mp hsF).2⟩
  have hM_le : M ≤ Fprev.card := by
    have h1 := Finset.card_erase_of_mem hsmax_mem
    have h2 := Finset.card_le_card hsub
    omega
  have hid : hSeq smax e * (2 : ℝ) ^ Fprev.card = h0 e :=
    amrBisectTrajectory_mul_two_pow xiRefine hMin h0 xiSeq smax e
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fprev.card := by positivity
  have hstrict : hMin * (2 : ℝ) ^ Fprev.card < h0 e := by
    rw [← hid]
    exact mul_lt_mul_of_pos_right ((isAMRFlagged_iff _ _ _ _).mp hsmax_flag).2 hpow_pos
  have hdiv : (2 : ℝ) ^ Fprev.card < h0 e / hMin := (lt_div_iff₀ hhMin).mpr (by linarith)
  have hceil : h0 e / hMin ≤ (⌈h0 e / hMin⌉₊ : ℝ) := Nat.le_ceil _
  have hclog : (⌈h0 e / hMin⌉₊ : ℝ) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈h0 e / hMin⌉₊
  have hmono : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ Fprev.card := pow_le_pow_right₀ (by norm_num) hM_le
  linarith

/-- Unconditional finite-sweep AMR termination for general real cell diameters under
`amrBisectCellSize`: for any finite mesh `T` and `0 < hMin`, there exists
`N ≤ ∑ e ∈ T, Nat.clog 2 ⌈h0 e / hMin⌉₊` at which no element in `T` is flagged. -/
theorem exists_amrBisect_sweep_unflagged (T : Finset ι) (xiRefine : ℝ) {hMin : ℝ}
    (hhMin : 0 < hMin) (h0 : ι → ℝ) (xiSeq : ℕ → ι → ℝ) :
    let hSeq := amrBisectTrajectory xiRefine hMin h0 xiSeq
    ∃ N ≤ ∑ e ∈ T, Nat.clog 2 ⌈h0 e / hMin⌉₊,
      (∀ e ∈ T, ¬ IsAMRFlagged xiRefine hMin (xiSeq N e) (hSeq N e)) ∧
      amrFlaggedElements T xiRefine hMin (xiSeq N) (hSeq N) = ∅ := by
  classical
  intro hSeq
  set B := ∑ e ∈ T, Nat.clog 2 ⌈h0 e / hMin⌉₊
  set S := B + 1
  let active := (Finset.range S).filter
    (fun s ↦ ∃ e ∈ T, IsAMRFlagged xiRefine hMin (xiSeq s e) (hSeq s e))
  have hactive_le : active.card ≤ B := by
    calc active.card
        = ∑ _s ∈ active, 1 := by simp
      _ ≤ ∑ s ∈ active, (T.filter (fun e ↦ IsAMRFlagged xiRefine hMin (xiSeq s e)
            (hSeq s e))).card := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          obtain ⟨e, he, hf⟩ := (Finset.mem_filter.mp hs).2
          exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hf⟩⟩
      _ ≤ ∑ s ∈ Finset.range S, (T.filter (fun e ↦ IsAMRFlagged xiRefine hMin (xiSeq s e)
            (hSeq s e))).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ e ∈ T, ((Finset.range S).filter
            (fun s ↦ IsAMRFlagged xiRefine hMin (xiSeq s e) (hSeq s e))).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ e ∈ T, Nat.clog 2 ⌈h0 e / hMin⌉₊ :=
          Finset.sum_le_sum fun e _ ↦ card_amrBisect_flagged_sweeps_le xiRefine hhMin h0 xiSeq e S
  have hlt : active.card < (Finset.range S).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le hactive_le
  obtain ⟨N, hN_range, hN_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hN_le : N ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN_range)
  have hno : ∀ e ∈ T, ¬ IsAMRFlagged xiRefine hMin (xiSeq N e) (hSeq N e) := fun e he hf ↦
    hN_not (Finset.mem_filter.mpr ⟨hN_range, e, he, hf⟩)
  exact ⟨N, hN_le, hno,
    (amrFlaggedElements_eq_empty_iff_forall_not_flagged T xiRefine hMin (xiSeq N) (hSeq N)).mpr
      hno⟩

private theorem max_amrBisect_max_hMin (xiRefine hMin xi x : ℝ) :
    max (amrBisectCellSize xiRefine hMin xi (max x hMin)) hMin =
      max (amrBisectCellSize xiRefine hMin xi x) hMin := by
  rcases le_or_gt x hMin with hle | hgt
  · rw [max_eq_right hle, amrBisectCellSize_eq_self_of_le le_rfl,
      amrBisectCellSize_eq_self_of_le hle, max_self, max_eq_right hle]
  · rw [max_eq_left hgt.le]

private theorem amrNextTrajectory_eq_max_succ (xiRefine hMin : ℝ) (h0 : ι → ℝ)
    (xiSeq : ℕ → ι → ℝ) (s : ℕ) (e : ι) :
    amrNextTrajectory xiRefine hMin h0 xiSeq (s + 1) e =
      max (amrBisectTrajectory xiRefine hMin h0 xiSeq (s + 1) e) hMin := by
  induction s with
  | zero =>
    rw [amrNextTrajectory_succ, amrBisectTrajectory_succ, amrNextTrajectory_zero,
      amrBisectTrajectory_zero, amrNextCellSize_eq_max_amrBisectCellSize]
  | succ k ih =>
    rw [amrNextTrajectory_succ, amrNextCellSize_eq_max_amrBisectCellSize, ih,
      max_amrBisect_max_hMin, ← amrBisectTrajectory_succ]

/-- `amrNextTrajectory` flags the exact same elements at every sweep `s` as
`amrBisectTrajectory`. -/
theorem isAMRFlagged_amrNextTrajectory_iff (xiRefine hMin : ℝ) (h0 : ι → ℝ)
    (xiSeq : ℕ → ι → ℝ) (s : ℕ) (e : ι) :
    IsAMRFlagged xiRefine hMin (xiSeq s e) (amrNextTrajectory xiRefine hMin h0 xiSeq s e) ↔
      IsAMRFlagged xiRefine hMin (xiSeq s e) (amrBisectTrajectory xiRefine hMin h0 xiSeq s e) := by
  cases s with
  | zero => rw [amrNextTrajectory_zero, amrBisectTrajectory_zero]
  | succ k =>
    rw [amrNextTrajectory_eq_max_succ, isAMRFlagged_iff, isAMRFlagged_iff]
    refine and_congr_right fun _ ↦ ⟨fun hm ↦ ?_, fun hgt ↦ hgt.trans_le (le_max_left _ hMin)⟩
    rcases le_or_gt (amrBisectTrajectory xiRefine hMin h0 xiSeq (k + 1) e) hMin with hle | hgt
    · rw [max_eq_right hle] at hm
      exact False.elim ((lt_irrefl hMin) hm)
    · exact hgt

/-- Unconditional finite-sweep AMR termination for general real cell diameters under
`amrNextCellSize` (including coarsening floor at `hMin`). -/
theorem exists_amrNext_sweep_unflagged (T : Finset ι) (xiRefine : ℝ) {hMin : ℝ}
    (hhMin : 0 < hMin) (h0 : ι → ℝ) (xiSeq : ℕ → ι → ℝ) :
    let hSeq := amrNextTrajectory xiRefine hMin h0 xiSeq
    ∃ N ≤ ∑ e ∈ T, Nat.clog 2 ⌈h0 e / hMin⌉₊,
      (∀ e ∈ T, ¬ IsAMRFlagged xiRefine hMin (xiSeq N e) (hSeq N e)) ∧
      amrFlaggedElements T xiRefine hMin (xiSeq N) (hSeq N) = ∅ := by
  intro hSeq
  obtain ⟨N, hN_le, hno, -⟩ := exists_amrBisect_sweep_unflagged T xiRefine hhMin h0 xiSeq
  have hno' : ∀ e ∈ T, ¬ IsAMRFlagged xiRefine hMin (xiSeq N e) (hSeq N e) := fun e he ↦ by
    rw [isAMRFlagged_amrNextTrajectory_iff]
    exact hno e he
  exact ⟨N, hN_le, hno',
    (amrFlaggedElements_eq_empty_iff_forall_not_flagged T xiRefine hMin (xiSeq N) (hSeq N)).mpr
      hno'⟩

end AMR

end Papers.arxiv_2506_12360

end
