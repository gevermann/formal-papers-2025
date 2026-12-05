module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10180.BackwardEuler

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded

/-! # First-Order Stabilized Linear Semi-Implicit (SSI1) Scheme

This module formalizes Section 3.3 of Zhang and Wang (`arXiv:2509.10180v1`), proving discrete mass
conservation, unconditional unique solvability, unconditional modified/truncated discrete energy
dissipation for $S \ge \frac{\beta}{2}$ (Theorem 3.7), and whole-sequence convergence to a steady
state via Kurdyka's semi-algebraic Łojasiewicz inequality (repaired Theorem 3.9).

## Main declarations

- `IsSSI1Step`, `IsSSI1Seq`, `IsSSI1MatrixStep`, `isSSI1MatrixStep_iff_step`: SSI1 scheme Eq. (3.28)
  and matrix form Eq. (3.33).
- `IsSSI1Step.mass_conservation`, `existsUnique_ssi1Step`, `exists_ssi1Seq`: discrete mass
  conservation, unconditional unique solvability, and infinite-trajectory existence producer.
- `IsSSI1Step.energy_dissipation_sharp`, `IsSSI1Step.energy_dissipation`: Theorem 3.7
  (`\label{the7}`, Eq. (3.30) and Eq. (3.32)).
- `ssi1Seq_tendsto_truncSteadyState`, `ssi1Seq_tendsto_steadyState_of_abs_le`: repaired Theorem 3.9
  converging to `IsTruncSteadyState` (with $F_K'$), and untruncated `IsSteadyState` corollary when
  $|u_h^n| \le K$.

## Source correspondence

- Section 3.3, Eq. (3.28)–(3.35), Theorem 3.7 (`\label{the7}`), Theorem 3.9
  (`NCHV3.tex`, lines 652–759).

## Formalization notes

- Section 3.3, Theorem 3.9 (`NCHV3.tex`, lines 735–737): cites Eq. (3.8) ($F'$ instead of
  $F_K'$); repaired here in `ssi1Seq_tendsto_truncSteadyState` (`IsTruncSteadyState`), with the
  compiling zero-mean disproof of the literal Eq. (3.8) statement proved in
  `Papers/arxiv_2509_10180/SteadyStateErrata.lean`.
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators Gradient Matrix
open Filter Topology

/-! ### SSI1 Scheme Definition, Mass Conservation, and Unconditional Solvability -/

/-- Single step of the first-order stabilized linear semi-implicit (SSI1) scheme Eq. (3.28)
(`\label{eq42}`). -/
def IsSSI1Step (L τ ε K S : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next ∧
  ω_next = fun p ↦ truncPotentialDeriv K (u_curr p) + S * (u_next p - u_curr p) +
    ε ^ 2 * convOne L J * u_next p - ε ^ 2 * gridConv L J u_next p

@[simp]
theorem isSSI1Step_iff (L τ ε K S : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) :
    IsSSI1Step L τ ε K S J u_curr u_next ω_next ↔
      (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next ∧
      ω_next = fun p ↦ truncPotentialDeriv K (u_curr p) + S * (u_next p - u_curr p) +
        ε ^ 2 * convOne L J * u_next p - ε ^ 2 * gridConv L J u_next p := by
  delta IsSSI1Step; exact Iff.rfl

/-- Sequence $(u_h^n, \omega_h^n)_{n \ge 0}$ complying with the SSI1 scheme Eq. (3.28). -/
def IsSSI1Seq (L τ ε K S : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) : Prop :=
  ∀ n : ℕ, IsSSI1Step L τ ε K S J (u n) (u (n + 1)) (ω (n + 1))

@[simp]
theorem isSSI1Seq_iff (L τ ε K S : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) :
    IsSSI1Seq L τ ε K S J u ω ↔
      ∀ n : ℕ, IsSSI1Step L τ ε K S J (u n) (u (n + 1)) (ω (n + 1)) := by
  delta IsSSI1Seq; exact Iff.rfl

theorem IsSSI1Step.lap_eq {L τ ε K S : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsSSI1Step L τ ε K S J u_curr u_next ω_next) :
    (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next :=
  hstep.1

theorem IsSSI1Step.pot_eq {L τ ε K S : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsSSI1Step L τ ε K S J u_curr u_next ω_next) :
    ω_next = fun p ↦ truncPotentialDeriv K (u_curr p) + S * (u_next p - u_curr p) +
      ε ^ 2 * convOne L J * u_next p - ε ^ 2 * gridConv L J u_next p :=
  hstep.2

theorem IsSSI1Seq.step {L τ ε K S : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u ω : ℕ → CellGrid N} (hseq : IsSSI1Seq L τ ε K S J u ω) (n : ℕ) :
    IsSSI1Step L τ ε K S J (u n) (u (n + 1)) (ω (n + 1)) :=
  hseq n

/-- Matrix-form SSI1 step Eq. (3.33) (`\label{eq49}`). -/
def IsSSI1MatrixStep (L τ ε K S : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (u_next p - u_curr p) / τ) = -(negLaplacianMatrix L N *ᵥ ω_next) ∧
  ω_next = (fun p ↦ truncPotentialDeriv K (u_curr p)) +
    ε ^ 2 • (nonlocalMatrix L J *ᵥ u_next) + S • (u_next - u_curr)

theorem isSSI1MatrixStep_iff_step (L τ ε K S : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) :
    IsSSI1MatrixStep L τ ε K S J u_curr u_next ω_next ↔
      IsSSI1Step L τ ε K S J u_curr u_next ω_next := by
  unfold IsSSI1MatrixStep IsSSI1Step
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq]
    ring
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq]
    ring

theorem IsSSI1Step.mass_conservation {L τ ε K S : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u_curr u_next ω_next : CellGrid N}
    (hstep : IsSSI1Step L τ ε K S J u_curr u_next ω_next) :
    cellInner (u_next - u_curr) (oneCellGrid N) = 0 ∧
    cellInner u_next (oneCellGrid N) = cellInner u_curr (oneCellGrid N) := by
  let μ : CellGrid N → CellGrid N := fun z p ↦
    truncPotentialDeriv K (u_curr p) + S * (z p - u_curr p) +
      ε ^ 2 * convOne L J * z p - ε ^ 2 * gridConv L J z p
  have hequiv := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
    (Submodule.zero_mem (zeroMeanSubspace N)) μ u_next ω_next).mp
    ⟨by simpa [div_eq_inv_mul] using hstep.1, hstep.2⟩
  exact ⟨mem_zeroMeanSubspace_iff.mp (sub_mem_zeroMeanSubspace_of_mass_eq hequiv.1), hequiv.1⟩

theorem IsSSI1Seq.mass_conservation {L τ ε K S : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u ω : ℕ → CellGrid N}
    (hseq : IsSSI1Seq L τ ε K S J u ω) (n : ℕ) :
    cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) := by
  induction n with
  | zero => rfl
  | succ k ih => exact ((hseq k).mass_conservation hL hτ).2.trans ih

/-- General unconditional unique solvability for any linear semi-implicit nonlocal Cahn–Hilliard
step $(u_{\mathrm{next}} - u_{\mathrm{ref}}) / \tau = \Delta_h \omega_{\mathrm{next}}$ with affine
chemical potential $\omega_{\mathrm{next}} = r + S (u_{\mathrm{next}} - u_{\mathrm{ref}}) +
\varepsilon^2 [J \circledast \mathbf{1}] u_{\mathrm{next}} - \varepsilon^2 [J \circledast
u_{\mathrm{next}}]$ for $\tau > 0$ and $S \ge 0$. -/
theorem existsUnique_linearNonlocalStep {L τ ε S : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hS : 0 ≤ S)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (u_curr rhs_pot : CellGrid N) :
    ∃ (u_next ω_next : CellGrid N),
      ((fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next ∧
        ω_next = fun p ↦ rhs_pot p + S * (u_next p - u_curr p) +
          ε ^ 2 * convOne L J * u_next p - ε ^ 2 * gridConv L J u_next p) ∧
      (∀ u' ω' : CellGrid N,
        ((fun p ↦ (u' p - u_curr p) / τ) = laplacianH L ω' ∧
          ω' = fun p ↦ rhs_pot p + S * (u' p - u_curr p) +
            ε ^ 2 * convOne L J * u' p - ε ^ 2 * gridConv L J u' p) →
        u' = u_next ∧ ω' = ω_next) := by
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  let μ : CellGrid N → CellGrid N := fun z p ↦
    rhs_pot p + S * (z p - u_curr p) +
      ε ^ 2 * convOne L J * z p - ε ^ 2 * gridConv L J z p
  let G : CellGrid N → ℝ := fun z ↦
    (1 / (2 * τ)) * hMinus1Norm L hL (z - u_curr) ^ 2 +
      (S / 2) * l2Norm L (z - u_curr) ^ 2 +
      (ε ^ 2 * convOne L J / 2) * l2Norm L z ^ 2 -
      (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner z (gridConv L J z) +
      gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, rhs_pot p * z p
  have hinv0 : invNegLaplacian L hL (0 : CellGrid N) = 0 := invNegLaplacian_zero hL
  let gradG : CellGrid N → CellGrid N := fun z p ↦
    (1 / τ) * invNegLaplacian L hL (z - u_curr) p - invNegLaplacian L hL 0 p + μ z p
  obtain ⟨c_min, _, _, hc_min, _, _, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  have hG_cont : Continuous (fun y : EuclideanSpace ℝ (Fin (reducedDim N)) ↦
      G (fromReduced u_curr y)) := by
    have h1 : Continuous (fun y ↦
        (1 / (2 * τ)) * hMinus1Norm L hL (fromReduced u_curr y - u_curr) ^ 2) :=
      continuous_const.mul (continuous_hMinus1Norm_sq_fromReduced hL u_curr)
    have hcp : ∀ p, Continuous (fun y ↦ fromReduced u_curr y p) := fun p ↦
      (continuous_apply p).comp (continuous_fromReduced u_curr)
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin (reducedDim N)) ↦
        (S / 2) * l2Norm L (fromReduced u_curr y - u_curr) ^ 2 +
          (ε ^ 2 * convOne L J / 2) * l2Norm L (fromReduced u_curr y) ^ 2 -
          (ε ^ 2 / 2) * gridStep L N ^ 2 *
            cellInner (fromReduced u_curr y) (gridConv L J (fromReduced u_curr y)) +
          gridStep L N ^ 2 * ∑ p, rhs_pot p * fromReduced u_curr y p) := by
      have heq_rest :
          (fun y ↦ (S / 2) * l2Norm L (fromReduced u_curr y - u_curr) ^ 2 +
            (ε ^ 2 * convOne L J / 2) * l2Norm L (fromReduced u_curr y) ^ 2 -
            (ε ^ 2 / 2) * gridStep L N ^ 2 *
              cellInner (fromReduced u_curr y) (gridConv L J (fromReduced u_curr y)) +
            gridStep L N ^ 2 * ∑ p, rhs_pot p * fromReduced u_curr y p) =
          fun y ↦ (S / 2) * gridStep L N ^ 2 *
              (∑ p, (fromReduced u_curr y p - u_curr p) * (fromReduced u_curr y p - u_curr p)) +
            (ε ^ 2 * convOne L J / 2) * gridStep L N ^ 2 *
              (∑ p, fromReduced u_curr y p * fromReduced u_curr y p) -
            (ε ^ 2 / 2) * gridStep L N ^ 4 *
              (∑ p, fromReduced u_curr y p *
                ∑ q, J q * fromReduced u_curr y (p.1 - q.1, p.2 - q.2)) +
            gridStep L N ^ 2 * ∑ p, rhs_pot p * fromReduced u_curr y p := by
        funext y
        simp only [l2Norm_sq, cellInner_def, gridConv_apply, Pi.sub_apply]
        have hconv_pull : ∀ v : CellGrid N,
            (ε ^ 2 / 2) * gridStep L N ^ 2 *
              (∑ p, v p * (gridStep L N ^ 2 * ∑ q, J q * v (p.1 - q.1, p.2 - q.2))) =
            (ε ^ 2 / 2) * gridStep L N ^ 4 *
              (∑ p, v p * ∑ q, J q * v (p.1 - q.1, p.2 - q.2)) := fun v ↦ by
          have : ∑ p, v p * (gridStep L N ^ 2 * ∑ q, J q * v (p.1 - q.1, p.2 - q.2)) =
              gridStep L N ^ 2 * ∑ p, v p * ∑ q, J q * v (p.1 - q.1, p.2 - q.2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this]; ring
        rw [hconv_pull]
        ring
      rw [heq_rest]
      refine (((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        ((hcp p).sub continuous_const).mul ((hcp p).sub continuous_const))).add
        (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ (hcp p).mul (hcp p)))).sub
        (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
          (hcp p).mul (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (hcp _))))).add
        (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (hcp p)))
    exact (h1.add h2).congr fun y ↦ by dsimp only [G, Pi.add_apply]; ring
  have hG_coerc : ∃ α > (0 : ℝ), ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin (reducedDim N)),
      α * ‖y‖ ^ 2 - C ≤ G (fromReduced u_curr y) := by
    set α := c_min / (8 * τ)
    have hα_pos : 0 < α := by positivity
    set M_lin := gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, |rhs_pot p|
    have hM_nn : 0 ≤ M_lin :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ abs_nonneg _)
    set m₀ := |cellInner u_curr (oneCellGrid N) / ((N : ℝ) ^ 2)|
    set C₀ := (c_min / (2 * τ)) * ‖toReduced u_curr‖ ^ 2 + M_lin * m₀ +
      (M_lin * (N : ℝ)) ^ 2 / (4 * α)
    refine ⟨α, hα_pos, C₀, fun y ↦ ?_⟩
    set z := fromReduced u_curr y
    have hz_mem : z - u_curr ∈ zeroMeanSubspace N :=
      sub_mem_zeroMeanSubspace_of_mass_eq (cellInner_fromReduced_oneCellGrid u_curr y)
    have hh1_lb : 2 * α * ‖y‖ ^ 2 - (c_min / (2 * τ)) * ‖toReduced u_curr‖ ^ 2 ≤
        (1 / (2 * τ)) * hMinus1Norm L hL (z - u_curr) ^ 2 := by
      have h1 := (hspec (z - u_curr) hz_mem).1
      rw [toReduced_sub, toReduced_fromReduced] at h1
      have htri : ‖y‖ ≤ ‖y - toReduced u_curr‖ + ‖toReduced u_curr‖ := by
        simpa using norm_add_le (y - toReduced u_curr) (toReduced u_curr)
      have hpara : (1 / 2 : ℝ) * ‖y‖ ^ 2 - ‖toReduced u_curr‖ ^ 2 ≤ ‖y - toReduced u_curr‖ ^ 2 := by
        have hsq : ‖y‖ ^ 2 ≤ (‖y - toReduced u_curr‖ + ‖toReduced u_curr‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hdiff : 0 ≤ (‖y - toReduced u_curr‖ - ‖toReduced u_curr‖) ^ 2 := sq_nonneg _
        linarith
      have hmul1 := mul_le_mul_of_nonneg_left hpara (show 0 ≤ c_min / (2 * τ) by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 * τ) by positivity)
      have halg1 : (c_min / (2 * τ)) * ((1 / 2 : ℝ) * ‖y‖ ^ 2 - ‖toReduced u_curr‖ ^ 2) =
          2 * α * ‖y‖ ^ 2 - (c_min / (2 * τ)) * ‖toReduced u_curr‖ ^ 2 := by
        dsimp only [α]; ring
      have halg2 : (1 / (2 * τ)) * (c_min * ‖y - toReduced u_curr‖ ^ 2) =
          (c_min / (2 * τ)) * ‖y - toReduced u_curr‖ ^ 2 := by ring
      linarith
    have hS_nn : 0 ≤ (S / 2) * l2Norm L (z - u_curr) ^ 2 := by positivity
    have hnl_nn : 0 ≤ (ε ^ 2 * convOne L J / 2) * l2Norm L z ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner z (gridConv L J z) := by
      rw [l2Norm_sq]
      have hmul := mul_le_mul_of_nonneg_left (nonlocal_diff_quad_nonneg L hJ_nn z)
        (show 0 ≤ (ε ^ 2 / 2) * gridStep L N ^ 2 by positivity)
      linarith
    have hlin_lb : -(M_lin * m₀ + M_lin * (N : ℝ) * ‖y‖) ≤
        gridStep L N ^ 2 * ∑ p, rhs_pot p * z p := by
      have hpt_abs : ∀ p : ZMod N × ZMod N, |z p| ≤ m₀ + (N : ℝ) * ‖y‖ := fun p ↦ by
        have hzp : z p = cellInner u_curr (oneCellGrid N) / ((N : ℝ) ^ 2) +
            (zeroMeanProj N z).1 p := by
          rw [zeroMeanProj_apply_val, cellInner_fromReduced_oneCellGrid]; ring
        have hp_sq : ((zeroMeanProj N z).1 p) ^ 2 ≤ ‖y‖ ^ 2 := by
          have hy_eq : ‖y‖ ^ 2 = ∑ q : ZMod N × ZMod N, ((zeroMeanProj N z).1 q) ^ 2 := by
            conv_lhs => rw [← toReduced_fromReduced u_curr y]
            rw [norm_sq_toReduced]
            simp [z, cellInner_def, sq]
          rw [hy_eq]
          exact Finset.single_le_sum (fun q _ ↦ sq_nonneg _) (Finset.mem_univ p)
        have hp_abs : |(zeroMeanProj N z).1 p| ≤ ‖y‖ :=
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg y)).mp (by rwa [sq_abs])
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
        calc |z p| ≤ m₀ + |(zeroMeanProj N z).1 p| := by rw [hzp]; exact abs_add_le _ _
          _ ≤ m₀ + 1 * ‖y‖ := by linarith
          _ ≤ m₀ + (N : ℝ) * ‖y‖ := by nlinarith [norm_nonneg y]
      have hsum_abs :
          |∑ p, rhs_pot p * z p| ≤ (∑ p, |rhs_pot p|) * (m₀ + (N : ℝ) * ‖y‖) := by
        calc |∑ p, rhs_pot p * z p|
            ≤ ∑ p, |rhs_pot p * z p| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p, |rhs_pot p| * |z p| := Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
          _ ≤ ∑ p, |rhs_pot p| * (m₀ + (N : ℝ) * ‖y‖) :=
              Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt_abs p) (abs_nonneg _)
          _ = (∑ p, |rhs_pot p|) * (m₀ + (N : ℝ) * ‖y‖) := (Finset.sum_mul _ _ _).symm
      have hmul := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hsum_abs) hh_sq_pos.le
      dsimp only [M_lin]
      linarith
    have hyoung : -((M_lin * (N : ℝ)) ^ 2 / (4 * α)) - α * ‖y‖ ^ 2 ≤ -(M_lin * (N : ℝ) * ‖y‖) := by
      have hsq : 0 ≤ (2 * α * ‖y‖ - M_lin * (N : ℝ)) ^ 2 / (4 * α) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (-(M_lin * (N : ℝ) * ‖y‖)) -
          (-((M_lin * (N : ℝ)) ^ 2 / (4 * α)) - α * ‖y‖ ^ 2) =
          (2 * α * ‖y‖ - M_lin * (N : ℝ)) ^ 2 / (4 * α) := by
        field_simp [hα_pos.ne']; ring
      linarith
    dsimp only [G, C₀]
    linarith
  have hG_deriv : ∀ (z ψ : CellGrid N),
      cellInner z (oneCellGrid N) = cellInner u_curr (oneCellGrid N) →
      ψ ∈ zeroMeanSubspace N →
      HasDerivAt (fun t : ℝ ↦ G (z + t • ψ)) (gridStep L N ^ 2 * cellInner (gradG z) ψ) 0 := by
    intro z ψ hz hψ
    have hz_mem := sub_mem_zeroMeanSubspace_of_mass_eq hz
    have hd1 := (hasDerivAt_hMinus1Norm_sq_shift hL hz_mem hψ).const_mul (1 / τ)
    have hd_rest : HasDerivAt
        (fun t : ℝ ↦ (S / 2) * l2Norm L ((z + t • ψ) - u_curr) ^ 2 +
          (ε ^ 2 * convOne L J / 2) * l2Norm L (z + t • ψ) ^ 2 -
          (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner (z + t • ψ) (gridConv L J (z + t • ψ)) +
          gridStep L N ^ 2 * ∑ p, rhs_pot p * (z + t • ψ) p)
        (gridStep L N ^ 2 * ∑ p, μ z p * ψ p) 0 := by
      have hpoly :
          (fun t : ℝ ↦ (S / 2) * l2Norm L ((z + t • ψ) - u_curr) ^ 2 +
            (ε ^ 2 * convOne L J / 2) * l2Norm L (z + t • ψ) ^ 2 -
            (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner (z + t • ψ) (gridConv L J (z + t • ψ)) +
            gridStep L N ^ 2 * ∑ p, rhs_pot p * (z + t • ψ) p) =
          fun t : ℝ ↦
            ((S / 2) * l2Norm L (z - u_curr) ^ 2 + (ε ^ 2 * convOne L J / 2) * l2Norm L z ^ 2 -
              (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner z (gridConv L J z) +
              gridStep L N ^ 2 * ∑ p, rhs_pot p * z p) +
            t * (gridStep L N ^ 2 * ∑ p, μ z p * ψ p) +
            t ^ 2 * ((S / 2) * l2Norm L ψ ^ 2 + (ε ^ 2 * convOne L J / 2) * l2Norm L ψ ^ 2 -
              (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner ψ (gridConv L J ψ)) := by
        funext t
        have hshift_z : (z + t • ψ) - u_curr = (z - u_curr) + t • ψ := by
          funext p; simp; ring
        have hlin_sum : ∑ p, rhs_pot p * (z + t • ψ) p =
            (∑ p, rhs_pot p * z p) + t * ∑ p, rhs_pot p * ψ p := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hshift_z, hlin_sum]
        simp only [l2Norm_sq]
        rw [gridConv_add, gridConv_smul,
          cellInner_add_left, cellInner_add_right, cellInner_add_right,
          cellInner_smul_right, cellInner_smul_left, cellInner_smul_left, cellInner_smul_right,
          cellInner_add_left, cellInner_add_right, cellInner_add_right,
          cellInner_smul_right, cellInner_smul_left, cellInner_smul_left, cellInner_smul_right,
          cellInner_add_left, cellInner_add_right, cellInner_add_right,
          cellInner_smul_right, cellInner_smul_left, cellInner_smul_left, cellInner_smul_right]
        have hs1 : cellInner ψ (z - u_curr) = cellInner (z - u_curr) ψ := cellInner_comm _ _
        have hs2 : cellInner ψ z = cellInner z ψ := cellInner_comm _ _
        have hs3 : cellInner z (gridConv L J ψ) = cellInner (gridConv L J z) ψ :=
          (gridConv_inner_symm L hJ_even z ψ).trans (cellInner_comm _ _)
        have hs4 : cellInner ψ (gridConv L J z) = cellInner (gridConv L J z) ψ :=
          cellInner_comm _ _
        rw [hs1, hs2, hs3, hs4]
        have hμ_sum : ∑ p, μ z p * ψ p =
            (∑ p, rhs_pot p * ψ p) + S * cellInner (z - u_curr) ψ +
              ε ^ 2 * convOne L J * cellInner z ψ - ε ^ 2 * cellInner (gridConv L J z) ψ := by
          simp only [cellInner_def, μ, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hμ_sum]
        ring
      rw [hpoly]
      have hda := (hasDerivAt_id (0 : ℝ)).mul_const (gridStep L N ^ 2 * ∑ p, μ z p * ψ p)
      have hdb := (hasDerivAt_pow 2 (0 : ℝ)).mul_const
        ((S / 2) * l2Norm L ψ ^ 2 + (ε ^ 2 * convOne L J / 2) * l2Norm L ψ ^ 2 -
          (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner ψ (gridConv L J ψ))
      refine ((hasDerivAt_const (0 : ℝ) _).add hda |>.add hdb).congr_deriv ?_
      have hz0 : ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) *
          ((S / 2) * l2Norm L ψ ^ 2 + (ε ^ 2 * convOne L J / 2) * l2Norm L ψ ^ 2 -
            (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner ψ (gridConv L J ψ)) = 0 := by ring
      rw [zero_add, one_mul, hz0, add_zero]
    have hfn : (fun t : ℝ ↦ G (z + t • ψ)) =
        (fun t : ℝ ↦ (1 / τ) * ((1 / 2 : ℝ) * hMinus1Norm L hL ((z + t • ψ) - u_curr) ^ 2)) +
        (fun t : ℝ ↦ (S / 2) * l2Norm L ((z + t • ψ) - u_curr) ^ 2 +
          (ε ^ 2 * convOne L J / 2) * l2Norm L (z + t • ψ) ^ 2 -
          (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner (z + t • ψ) (gridConv L J (z + t • ψ)) +
          gridStep L N ^ 2 * ∑ p, rhs_pot p * (z + t • ψ) p) := by
      funext t; dsimp only [G, Pi.add_apply]; ring
    rw [hfn]
    refine (hd1.add hd_rest).congr_deriv ?_
    dsimp only [gradG]
    simp only [hinv0, Pi.zero_apply, sub_zero, cellInner_def]
    rw [← mul_assoc, mul_comm (1 / τ) (gridStep L N ^ 2), mul_assoc, ← mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hG_mono : ∀ z₁ z₂ : CellGrid N,
      cellInner z₁ (oneCellGrid N) = cellInner u_curr (oneCellGrid N) →
      cellInner z₂ (oneCellGrid N) = cellInner u_curr (oneCellGrid N) →
      z₁ ≠ z₂ → 0 < cellInner (gradG z₁ - gradG z₂) (z₁ - z₂) := by
    intro z₁ z₂ hz₁ hz₂ hne
    set ψ := z₁ - z₂
    have hψ_mem : ψ ∈ zeroMeanSubspace N := sub_mem_zeroMeanSubspace_of_mass_eq (hz₁.trans hz₂.symm)
    have hto_ne : toReduced ψ ≠ 0 :=
      ne_zero_toReduced_of_mem_zeroMeanSubspace hψ_mem (sub_ne_zero.mpr hne)
    have hh1_pos : 0 < hMinus1Norm L hL ψ ^ 2 :=
      lt_of_lt_of_le (mul_pos hc_min (sq_pos_of_pos (norm_pos_iff.mpr hto_ne)))
        (hspec ψ hψ_mem).1
    have h_z1 := sub_mem_zeroMeanSubspace_of_mass_eq hz₁
    have h_z2 := sub_mem_zeroMeanSubspace_of_mass_eq hz₂
    have hinv_diff : invNegLaplacian L hL (z₁ - u_curr) - invNegLaplacian L hL (z₂ - u_curr) =
        invNegLaplacian L hL ψ := by
      rw [← invNegLaplacian_sub_of_mem hL h_z1 h_z2]; congr 1; funext p; simp [ψ]
    have hnl_nn := nonlocal_diff_quad_nonneg L hJ_nn ψ
    have hexp : gridStep L N ^ 2 * cellInner (gradG z₁ - gradG z₂) ψ =
        (1 / τ) * hMinus1Norm L hL ψ ^ 2 + S * l2Norm L ψ ^ 2 +
          ε ^ 2 * gridStep L N ^ 2 *
            (convOne L J * cellInner ψ ψ - cellInner ψ (gridConv L J ψ)) := by
      rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hψ_mem, l2Norm_sq]
      have hconv_diff : gridConv L J z₁ - gridConv L J z₂ = gridConv L J ψ :=
        (gridConv_sub L J z₁ z₂).symm
      have hcs : cellInner ψ (gridConv L J ψ) = cellInner (gridConv L J ψ) ψ := cellInner_comm _ _
      rw [hcs]
      dsimp only [gradG, μ]
      simp only [hinv0, Pi.zero_apply, sub_zero, cellInner_def, Pi.sub_apply]
      have hsum_eq : ∑ p, ((1 / τ * invNegLaplacian L hL (z₁ - u_curr) p +
            (rhs_pot p + S * (z₁ p - u_curr p) +
              ε ^ 2 * convOne L J * z₁ p - ε ^ 2 * gridConv L J z₁ p)) -
          (1 / τ * invNegLaplacian L hL (z₂ - u_curr) p +
            (rhs_pot p + S * (z₂ p - u_curr p) +
              ε ^ 2 * convOne L J * z₂ p - ε ^ 2 * gridConv L J z₂ p))) * ψ p =
          (1 / τ) * (∑ p, invNegLaplacian L hL ψ p * ψ p) + S * (∑ p, ψ p * ψ p) +
            ε ^ 2 * (convOne L J * (∑ p, ψ p * ψ p) - ∑ p, gridConv L J ψ p * ψ p) := by
        simp only [Finset.mul_sum, mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have h1 : invNegLaplacian L hL (z₁ - u_curr) p - invNegLaplacian L hL (z₂ - u_curr) p =
            invNegLaplacian L hL ψ p := congrFun hinv_diff p
        have h2 : gridConv L J z₁ p - gridConv L J z₂ p = gridConv L J ψ p :=
          congrFun hconv_diff p
        have h3 : z₁ p - z₂ p = ψ p := rfl
        linear_combination ((1 / τ) * ψ p) * h1 - (ε ^ 2 * ψ p) * h2 +
          ((S + ε ^ 2 * convOne L J) * ψ p) * h3
      rw [hsum_eq]; ring
    have hpos_prod : 0 < gridStep L N ^ 2 * cellInner (gradG z₁ - gradG z₂) ψ := by
      have h1 : 0 < (1 / τ) * hMinus1Norm L hL ψ ^ 2 := by positivity
      have h2 : 0 ≤ S * l2Norm L ψ ^ 2 := by positivity
      have h3 : 0 ≤ ε ^ 2 * gridStep L N ^ 2 *
          (convOne L J * cellInner ψ ψ - cellInner ψ (gridConv L J ψ)) :=
        mul_nonneg (by positivity) hnl_nn
      linarith
    nlinarith
  obtain ⟨u_next, hu_mass, hu_lap, _, hu_uniq⟩ :=
    existsUnique_critical_of_coercive_monotone hL u_curr G gradG hG_cont hG_coerc hG_deriv hG_mono
  set ω_next := μ u_next
  have hstep : (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next ∧
      ω_next = fun p ↦ rhs_pot p + S * (u_next p - u_curr p) +
        ε ^ 2 * convOne L J * u_next p - ε ^ 2 * gridConv L J u_next p := by
    have heq := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
      (Submodule.zero_mem (zeroMeanSubspace N)) μ u_next ω_next).mpr ⟨hu_mass, hu_lap, rfl⟩
    exact ⟨by simpa [div_eq_inv_mul] using heq.1, heq.2⟩
  refine ⟨u_next, ω_next, hstep, fun u' ω' h' ↦ ?_⟩
  have hcrit' := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
    (Submodule.zero_mem (zeroMeanSubspace N)) μ u' ω').mp
    ⟨by simpa [div_eq_inv_mul] using h'.1, h'.2⟩
  have hu_eq : u' = u_next := hu_uniq u' hcrit'.1 hcrit'.2.1
  exact ⟨hu_eq, h'.2.trans (by rw [hu_eq])⟩

/-- Unconditional unique solvability of the linear SSI1 scheme Eq. (3.28) for any $\tau > 0$ and
$S \ge 0$. -/
theorem existsUnique_ssi1Step {L τ ε K S : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hS : 0 ≤ S)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (u_curr : CellGrid N) :
    ∃ (u_next ω_next : CellGrid N),
      IsSSI1Step L τ ε K S J u_curr u_next ω_next ∧
      (∀ u' ω' : CellGrid N,
        IsSSI1Step L τ ε K S J u_curr u' ω' → u' = u_next ∧ ω' = ω_next) := by
  simpa only [isSSI1Step_iff] using
    existsUnique_linearNonlocalStep (ε := ε) hL hτ hS hJ_nn hJ_even u_curr
      (fun p ↦ truncPotentialDeriv K (u_curr p))

/-- Infinite-trajectory existence producer for `IsSSI1Seq`. -/
theorem exists_ssi1Seq {L τ ε K S : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hS : 0 ≤ S)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (u₀ : CellGrid N) :
    ∃ (u ω : ℕ → CellGrid N), u 0 = u₀ ∧ IsSSI1Seq L τ ε K S J u ω := by
  have hex : ∀ v : CellGrid N, ∃ (u_next ω_next : CellGrid N),
      IsSSI1Step L τ ε K S J v u_next ω_next := fun v ↦ by
    obtain ⟨u_next, ω_next, hstep, _⟩ := existsUnique_ssi1Step hL hτ hS hJ_nn hJ_even v
    exact ⟨u_next, ω_next, hstep⟩
  choose nextU nextW hnext using hex
  let u : ℕ → CellGrid N := fun n ↦ Nat.rec u₀ (fun _ prev ↦ nextU prev) n
  let ω : ℕ → CellGrid N := fun n ↦
    match n with
    | 0 => truncChemPotential L ε K J u₀
    | k + 1 => nextW (u k)
  exact ⟨u, ω, rfl, fun n ↦ hnext (u n)⟩

/-! ### Theorem 3.7 (Energy Stability) and Repaired Theorem 3.9 (Convergence to Steady State) -/

/-- Sharp SSI1 energy dissipation inequality Eq. (3.32) (`NCHV3.tex`, line 699). -/
theorem IsSSI1Step.energy_dissipation_sharp {L τ ε K S β : ℝ} (hK : 1 < K) (hτ : 0 < τ)
    (hβ : HasBoundedSecondDeriv (truncPotential K) β) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J) {u_curr u_next ω_next : CellGrid N}
    (hstep : IsSSI1Step L τ ε K S J u_curr u_next ω_next) :
    truncDiscreteEnergy L ε K J u_next + τ * h1SemiNorm L ω_next ^ 2 +
      (S - β / 2) * l2Norm L (u_next - u_curr) ^ 2 ≤
        truncDiscreteEnergy L ε K J u_curr := by
  set δ := u_next - u_curr
  have htest1 : gridStep L N ^ 2 * cellInner ω_next δ = -(τ * h1SemiNorm L ω_next ^ 2) := by
    have hδ : δ = τ • laplacianH L ω_next := by
      funext p
      have hp := congrFun hstep.1 p
      dsimp only [δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [(div_eq_iff hτ.ne').mp hp]
    rw [hδ, cellInner_smul_right, h1SemiNorm_sq, summation_by_parts_grad L ω_next ω_next]
    ring
  have htaylor :
      gridStep L N ^ 2 * cellInner (fun p ↦ truncPotential K (u_next p)) (oneCellGrid N) -
        gridStep L N ^ 2 * cellInner (fun p ↦ truncPotential K (u_curr p)) (oneCellGrid N) ≤
      gridStep L N ^ 2 * (∑ p, truncPotentialDeriv K (u_curr p) * δ p) +
        (β / 2) * l2Norm L δ ^ 2 := by
    rw [← mul_sub, l2Norm_sq]
    have hsum_le :
        cellInner (fun p ↦ truncPotential K (u_next p)) (oneCellGrid N) -
          cellInner (fun p ↦ truncPotential K (u_curr p)) (oneCellGrid N) ≤
        (∑ p, truncPotentialDeriv K (u_curr p) * δ p) + (β / 2) * cellInner δ δ := by
      simp only [cellInner_def, oneCellGrid_apply, mul_one, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hrem := le_of_abs_le (hβ.abs_taylor_rem_le (u_next p) (u_curr p))
      rw [deriv_truncPotential hK (u_curr p)] at hrem
      dsimp only [δ, Pi.sub_apply]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg (gridStep L N))
    linarith
  have hpol_l2 := cellInner_sub_polarization u_next u_curr
  have hpol_conv := cellInner_gridConv_polarization L hJ_even u_next u_curr
  have hnl_diff := nonlocal_diff_quad_nonneg L hJ_nn δ
  have hω_expand : gridStep L N ^ 2 * cellInner ω_next δ =
      gridStep L N ^ 2 * (∑ p, truncPotentialDeriv K (u_curr p) * δ p) +
        S * (gridStep L N ^ 2 * cellInner δ δ) +
        ε ^ 2 * convOne L J * (gridStep L N ^ 2 * cellInner u_next δ) -
        ε ^ 2 * gridStep L N ^ 2 * cellInner (gridConv L J u_next) δ := by
    rw [hstep.2]
    simp only [cellInner_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [δ, Pi.sub_apply]; ring
  have hmul_nl : 0 ≤ (ε ^ 2 / 2) * gridStep L N ^ 2 *
      (convOne L J * cellInner δ δ - cellInner δ (gridConv L J δ)) :=
    mul_nonneg (by positivity) hnl_diff
  have halg :
      ((ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * cellInner u_next u_next) -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u_next (gridConv L J u_next)) -
      ((ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * cellInner u_curr u_curr) -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u_curr (gridConv L J u_curr)) =
      (ε ^ 2 * convOne L J * (gridStep L N ^ 2 * cellInner u_next δ) -
        ε ^ 2 * gridStep L N ^ 2 * cellInner (gridConv L J u_next) δ) -
      (ε ^ 2 / 2) * gridStep L N ^ 2 *
        (convOne L J * cellInner δ δ - cellInner δ (gridConv L J δ)) := by
    dsimp only [δ] at hpol_l2 hpol_conv ⊢
    linear_combination ((ε ^ 2 * convOne L J / 2) * gridStep L N ^ 2) * hpol_l2.symm -
      ((ε ^ 2 / 2) * gridStep L N ^ 2) * hpol_conv.symm
  have hexp_s : (S - β / 2) * (gridStep L N ^ 2 * cellInner δ δ) =
      S * (gridStep L N ^ 2 * cellInner δ δ) - (β / 2) * (gridStep L N ^ 2 * cellInner δ δ) :=
    sub_mul _ _ _
  rw [truncDiscreteEnergy_def, truncDiscreteEnergy_def, l2Norm_sq, l2Norm_sq, l2Norm_sq, hexp_s]
  rw [l2Norm_sq] at htaylor
  linarith

/-- Theorem 3.7 (`\label{the7}`, Eq. (3.30)): for $S \ge \frac{\beta}{2}$, the SSI1 scheme
Eq. (3.28) is unconditionally energy stable with respect to $E_{K,h}$. -/
theorem IsSSI1Step.energy_dissipation {L τ ε K S β : ℝ} (hK : 1 < K) (hτ : 0 < τ)
    (hβ : HasBoundedSecondDeriv (truncPotential K) β) (hS : β / 2 ≤ S)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsSSI1Step L τ ε K S J u_curr u_next ω_next) :
    truncDiscreteEnergy L ε K J u_next + τ * h1SemiNorm L ω_next ^ 2 ≤
      truncDiscreteEnergy L ε K J u_curr := by
  have hsharp := hstep.energy_dissipation_sharp hK hτ hβ hJ_nn hJ_even
  have hnn : 0 ≤ (S - β / 2) * l2Norm L (u_next - u_curr) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Repaired Theorem 3.9 (`NCHV3.tex`, lines 735–737): for $K > 1$, $\beta > 0$ bounding $|F_K''|$,
and $S \ge \frac{\beta}{2}$, every sequence $(u_h^n, \omega_h^n)_{n \ge 0}$ complying with the SSI1
scheme Eq. (3.28) converges to a steady state $(u_h^\infty, \omega_h^\infty)$ solving the truncated
steady-state equation `IsTruncSteadyState` (with $F_K'$). -/
theorem ssi1Seq_tendsto_truncSteadyState {L τ ε K S β : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hK : 1 < K) (hβ : HasBoundedSecondDeriv (truncPotential K) β) (hS : β / 2 ≤ S)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    {u ω : ℕ → CellGrid N} (hseq : IsSSI1Seq L τ ε K S J u ω) :
    ∃ (u_inf ω_inf : CellGrid N),
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto ω atTop (𝓝 ω_inf) ∧
      IsTruncSteadyState L ε K J (u 0) u_inf ω_inf := by
  have hβ_pos : 0 < β := hβ.pos
  have hmass : ∀ n : ℕ, cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) :=
    hseq.mass_conservation hL hτ
  have hdiss : ∀ n : ℕ, truncDiscreteEnergy L ε K J (u (n + 1)) + τ * h1SemiNorm L (ω (n + 1)) ^ 2 ≤
      truncDiscreteEnergy L ε K J (u n) :=
    fun n ↦ (hseq n).energy_dissipation hK hτ hβ hS hJ_nn hJ_even
  have he_le_0 : ∀ n : ℕ,
      truncDiscreteEnergy L ε K J (u n) ≤ truncDiscreteEnergy L ε K J (u 0) := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ k ih =>
      have hnn : 0 ≤ τ * h1SemiNorm L (ω (k + 1)) ^ 2 := by positivity
      linarith [hdiss k]
  obtain ⟨c_K, hc_K⟩ := truncDiscreteEnergy_ge_half_l2Norm_sq L ε hK hJ_nn
  have hl2_bdd : ∀ n : ℕ,
      l2Norm L (u n) ^ 2 ≤ 2 * truncDiscreteEnergy L ε K J (u 0) + 2 * c_K * L ^ 2 := fun n ↦ by
    linarith [hc_K (u n), he_le_0 n]
  set Y : ℕ → EuclideanSpace ℝ (Fin (reducedDim N)) := fun n ↦ toReduced (u n)
  have hY_bdd : Bornology.IsBounded (Set.range Y) :=
    isBounded_range_toReduced_of_l2Norm_sq_le hL hl2_bdd
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hω_proj : ∀ n : ℕ,
      (zeroMeanProj N (ω (n + 1))).1 = -(1 / τ) • invNegLaplacian L hL (u (n + 1) - u n) := by
    intro n
    have hdiff_mem : u (n + 1) - u n ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    have hlap_eq : (fun p ↦ -laplacianH L (zeroMeanProj N (ω (n + 1))).1 p) =
        -(1 / τ) • (u (n + 1) - u n) := by
      rw [laplacianH_zeroMeanProj, ← (hseq n).1]
      funext p; simp [div_eq_inv_mul]
    rw [← invNegLaplacian_negLaplacian_of_mem_zeroMeanSubspace L hL
      (zeroMeanProj N (ω (n + 1))).2, hlap_eq,
      invNegLaplacian_smul_of_mem hL (-(1 / τ)) hdiff_mem]
  have hh1_ω_eq : ∀ n : ℕ,
      τ * h1SemiNorm L (ω (n + 1)) ^ 2 = (1 / τ) * hMinus1Norm L hL (u (n + 1) - u n) ^ 2 := by
    intro n
    have hdiff_mem : u (n + 1) - u n ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    have hgrad_proj : h1SemiNorm L (ω (n + 1)) ^ 2 =
        h1SemiNorm L (zeroMeanProj N (ω (n + 1))).1 ^ 2 := by
      rw [h1SemiNorm_sq_eq_neg_laplacian, h1SemiNorm_sq_eq_neg_laplacian, laplacianH_zeroMeanProj,
        cellInner_comm, cellInner_zeroMeanProj_right _ (negLaplacian_mem_zeroMeanSubspace _ _),
        cellInner_comm]
    rw [hgrad_proj, hω_proj n, h1SemiNorm_sq,
      hMinus1Norm_sq_eq_h1SemiNorm_invNegLaplacian L hL hdiff_mem, h1SemiNorm_sq]
    have hsmul_grad : gradInner L (-(1 / τ) • invNegLaplacian L hL (u (n + 1) - u n))
        (-(1 / τ) • invNegLaplacian L hL (u (n + 1) - u n)) =
        (1 / τ ^ 2) * gradInner L (invNegLaplacian L hL (u (n + 1) - u n))
          (invNegLaplacian L hL (u (n + 1) - u n)) := by
      simp only [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum, gradX_apply, gradY_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsmul_grad]
    field_simp [hτ.ne']
  have hH1 : ∃ c₂ > (0 : ℝ), ∀ n : ℕ,
      truncReducedEnergy L ε K J (u 0) (Y n) - truncReducedEnergy L ε K J (u 0) (Y (n + 1)) ≥
        c₂ * ‖Y (n + 1) - Y n‖ ^ 2 := by
    refine ⟨c_min / (τ * gridStep L N ^ 2), by positivity, fun n ↦ ?_⟩
    have hdiff_mem : u (n + 1) - u n ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    have h1 := hdiss n
    rw [hh1_ω_eq n,
      truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy L ε K J (hmass (n + 1)),
      truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy L ε K J (hmass n)] at h1
    have h2 : c_min * ‖Y (n + 1) - Y n‖ ^ 2 ≤ hMinus1Norm L hL (u (n + 1) - u n) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec (u (n + 1) - u n) hdiff_mem).1
    have hmul := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hτ).le
    have hmul_eq : (1 / τ) * (c_min * ‖Y (n + 1) - Y n‖ ^ 2) =
        (c_min / τ) * ‖Y (n + 1) - Y n‖ ^ 2 := by ring
    rw [hmul_eq] at hmul
    have hdiv := (div_le_iff₀ hh_sq_pos).mpr (show
      (c_min / τ) * ‖Y (n + 1) - Y n‖ ^ 2 ≤
        (truncReducedEnergy L ε K J (u 0) (Y n) -
          truncReducedEnergy L ε K J (u 0) (Y (n + 1))) * gridStep L N ^ 2 by
        dsimp only [Y] at h1 ⊢; linarith)
    calc truncReducedEnergy L ε K J (u 0) (Y n) - truncReducedEnergy L ε K J (u 0) (Y (n + 1))
        ≥ (c_min / τ) * ‖Y (n + 1) - Y n‖ ^ 2 / gridStep L N ^ 2 := hdiv
      _ = (c_min / (τ * gridStep L N ^ 2)) * ‖Y (n + 1) - Y n‖ ^ 2 := by ring
  have hH2 : ∃ c₃ > (0 : ℝ), ∀ n : ℕ,
      ‖gradient (truncReducedEnergy L ε K J (u 0)) (Y (n + 1))‖ ≤ c₃ * ‖Y (n + 1) - Y n‖ := by
    have hS_pos : 0 < S := lt_of_lt_of_le (half_pos hβ_pos) hS
    set c₃ := C_inv / τ + β + S
    refine ⟨c₃, by positivity, fun n ↦ ?_⟩
    set δ := u (n + 1) - u n
    have hδ_mem : δ ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    rw [gradient_truncReducedEnergy L ε hK hJ_even (u 0) (Y (n + 1)),
      fromReduced_toReduced_of_mass_eq (hmass (n + 1))]
    set dF : CellGrid N := fun p ↦ truncPotentialDeriv K (u (n + 1) p) -
      truncPotentialDeriv K (u n p)
    have hchem_eq : truncChemPotential L ε K J (u (n + 1)) = ω (n + 1) + dF - S • δ := by
      rw [(hseq n).2]
      funext p
      simp only [truncChemPotential_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        dF, δ]
      ring
    rw [hchem_eq, toReduced_sub, toReduced_add, toReduced_smul]
    have hto_ω : toReduced (ω (n + 1)) = (-(1 / τ)) • toReduced (invNegLaplacian L hL δ) := by
      rw [← toReduced_zeroMeanProj (ω (n + 1)), hω_proj n, toReduced_smul]
    have hbnd1 : ‖toReduced (ω (n + 1))‖ ≤ (C_inv / τ) * ‖Y (n + 1) - Y n‖ := by
      rw [hto_ω, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hτ)]
      have hb := (hspec δ hδ_mem).2.2
      have hY_sub : toReduced δ = Y (n + 1) - Y n := toReduced_sub _ _
      rw [hY_sub] at hb
      calc (1 / τ) * ‖toReduced (invNegLaplacian L hL δ)‖
          ≤ (1 / τ) * (C_inv * ‖Y (n + 1) - Y n‖) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (C_inv / τ) * ‖Y (n + 1) - Y n‖ := by ring
    have hbnd2 : ‖toReduced dF‖ ≤ β * ‖Y (n + 1) - Y n‖ := by
      have hsq : ‖toReduced dF‖ ^ 2 ≤ (β * ‖Y (n + 1) - Y n‖) ^ 2 := by
        calc ‖toReduced dF‖ ^ 2 ≤ cellInner dF dF := norm_sq_toReduced_le_cellInner dF
          _ = ∑ p, (dF p) ^ 2 := by simp [cellInner_def, sq]
          _ ≤ ∑ p, (β * |δ p|) ^ 2 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hlip := hβ.abs_deriv_sub_le (u (n + 1) p) (u n p)
              rw [deriv_truncPotential hK, deriv_truncPotential hK] at hlip
              rw [← sq_abs (dF p)]
              exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlip
          _ = β ^ 2 * cellInner δ δ := by
              rw [cellInner_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [mul_pow, sq_abs]; ring
          _ = (β * ‖Y (n + 1) - Y n‖) ^ 2 := by
              rw [← norm_sq_toReduced_of_mem_zeroMeanSubspace hδ_mem, toReduced_sub]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ_pos.le (norm_nonneg _))).mp hsq
    have hbnd3 : ‖S • toReduced δ‖ = S * ‖Y (n + 1) - Y n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS_pos, toReduced_sub]
    have htri1 := norm_sub_le (toReduced (ω (n + 1)) + toReduced dF) (S • toReduced δ)
    have htri2 := norm_add_le (toReduced (ω (n + 1))) (toReduced dF)
    dsimp only [c₃]
    linarith
  have hcd1 : ContDiff ℝ 1 (truncReducedEnergy L ε K J (u 0)) :=
    (contDiff_truncReducedEnergy L ε hK J (u 0)).of_le (by decide)
  obtain ⟨y_star, hy_lim⟩ := tendsto_of_semialgebraic_gradient_descent hcd1
    (isSemialgebraicMap_truncReducedEnergy L ε K J (u 0)) hY_bdd hH1 hH2
  set u_inf := fromReduced (u 0) y_star
  set ω_inf := truncChemPotential L ε K J u_inf
  have hu_lim : Tendsto u atTop (𝓝 u_inf) := by
    have hcomp := (continuous_fromReduced (u 0)).tendsto y_star |>.comp hy_lim
    have heq : (fromReduced (u 0) ∘ Y) = u := funext fun n ↦
      fromReduced_toReduced_of_mass_eq (hmass n)
    rwa [heq] at hcomp
  have htrd_cont : Continuous (truncPotentialDeriv K) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_truncPotentialDeriv hK x).continuousAt
  have hω_succ : Tendsto (fun n ↦ ω (n + 1)) atTop (𝓝 ω_inf) := by
    rw [tendsto_pi_nhds]
    intro p
    have heq : (fun n ↦ ω (n + 1) p) = fun n ↦
        truncPotentialDeriv K (u n p) + S * (u (n + 1) p - u n p) +
          ε ^ 2 * convOne L J * u (n + 1) p - ε ^ 2 * gridConv L J (u (n + 1)) p :=
      funext fun n ↦ congrFun (hseq n).2 p
    rw [heq]
    have hu_succ := hu_lim.comp (tendsto_add_atTop_nat 1)
    have h1 := tendsto_pi_nhds.mp hu_succ p
    have h0 := tendsto_pi_nhds.mp hu_lim p
    have hconv_cont : Continuous (fun v : CellGrid N ↦ gridConv L J v p) := by
      simp only [gridConv_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        continuous_const.mul (continuous_apply _))
    have hconv_lim := (hconv_cont.tendsto u_inf).comp hu_succ
    have htot := (((htrd_cont.tendsto (u_inf p) |>.comp h0).add
      ((h1.sub h0).const_mul S)).add
      (h1.const_mul (ε ^ 2 * convOne L J))).sub (hconv_lim.const_mul (ε ^ 2))
    simpa [ω_inf, truncChemPotential_apply] using htot
  have hω_lim : Tendsto ω atTop (𝓝 ω_inf) := (tendsto_add_atTop_iff_nat 1).mp hω_succ
  have hlap_cont : Continuous (laplacianH L (N := N)) := by
    rw [continuous_pi_iff]
    intro p
    simp only [laplacianH_apply, diffX_apply, diffY_apply, gradX_apply, gradY_apply]
    fun_prop
  have hlap_zero : laplacianH L ω_inf = 0 := by
    have hlhs : Tendsto (fun n ↦ (fun p ↦ (u (n + 1) p - u n p) / τ)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro p
      have h1 := (tendsto_pi_nhds.mp (hu_lim.comp (tendsto_add_atTop_nat 1)) p).sub
        (tendsto_pi_nhds.mp hu_lim p)
      rw [sub_self] at h1
      simpa [zero_div] using h1.div_const τ
    have hrhs : Tendsto (fun n ↦ laplacianH L (ω (n + 1))) atTop (𝓝 (laplacianH L ω_inf)) :=
      (hlap_cont.tendsto ω_inf).comp hω_succ
    have heq : (fun n ↦ laplacianH L (ω (n + 1))) =
        fun n ↦ (fun p ↦ (u (n + 1) p - u n p) / τ) := funext fun n ↦ ((hseq n).1).symm
    rw [heq] at hrhs
    exact tendsto_nhds_unique hrhs hlhs
  exact ⟨u_inf, ω_inf, hu_lim, hω_lim,
    (isTruncSteadyState_iff L ε K J (u 0) u_inf ω_inf).mpr
      ⟨cellInner_fromReduced_oneCellGrid (u 0) y_star, hlap_zero, rfl⟩⟩

/-- When an SSI1 trajectory remains within the untruncated regime $|u_h^n(p)| \le K$, its limit
$(u_h^\infty, \omega_h^\infty)$ also satisfies the untruncated steady-state system Eq. (3.8). -/
theorem ssi1Seq_tendsto_steadyState_of_abs_le {L τ ε K S β : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hK : 1 < K) (hβ : HasBoundedSecondDeriv (truncPotential K) β) (hS : β / 2 ≤ S)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    {u ω : ℕ → CellGrid N} (hseq : IsSSI1Seq L τ ε K S J u ω)
    (hbound : ∀ (n : ℕ) (p : ZMod N × ZMod N), |u n p| ≤ K) :
    ∃ (u_inf ω_inf : CellGrid N),
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto ω atTop (𝓝 ω_inf) ∧
      IsSteadyState L ε J (u 0) u_inf ω_inf ∧
      laplacianH L ω_inf = 0 := by
  obtain ⟨u_inf, ω_inf, hu_lim, hω_lim, htr⟩ :=
    ssi1Seq_tendsto_truncSteadyState hL hτ hK hβ hS hJ_nn hJ_even hseq
  have hlim_abs : ∀ p, |u_inf p| ≤ K := fun p ↦
    le_of_tendsto' ((continuous_abs.tendsto (u_inf p)).comp (tendsto_pi_nhds.mp hu_lim p))
      fun n ↦ hbound n p
  exact ⟨u_inf, ω_inf, hu_lim, hω_lim, htr.isSteadyState_of_abs_le hK hlim_abs,
    ((isTruncSteadyState_iff L ε K J (u 0) u_inf ω_inf).mp htr).2.1⟩

end

end Papers.arxiv_2509_10180
