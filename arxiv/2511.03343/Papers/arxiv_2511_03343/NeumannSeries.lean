module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Perturbation Neumann Series and Alternating Convergence Analysis

Banach-space perturbation splitting, truncated Neumann series approximation, geometric operator
error bounds, and alternating convergence and first-term overshoot behavior
(`paper.tex`, Section `\label{S3}` and Subsection 4.1).

## Main declarations

* **Truncated Neumann series & perturbation splitting** (Section `\label{S3}`, Eqs.
  `\label{eq:neumannseries}` and `\label{eq:Neumann}`):
  - `Papers.«arxiv-2511.03343».neumannSeriesOp`, `Papers.«arxiv-2511.03343».neumannSeriesOp_def`,
    `Papers.«arxiv-2511.03343».neumannSeriesOp_zero`,
    `Papers.«arxiv-2511.03343».neumannSeriesOp_succ`,
    `Papers.«arxiv-2511.03343».neumannSeriesOp_apply`,
    `Papers.«arxiv-2511.03343».neumannSeriesOp_zero_op`.
  - `Papers.«arxiv-2511.03343».neumannHelmholtzApprox`,
    `Papers.«arxiv-2511.03343».neumannHelmholtzApprox_def`,
    `Papers.«arxiv-2511.03343».neumannHelmholtzApprox_zero`,
    `Papers.«arxiv-2511.03343».neumannHelmholtzApprox_eq_alg`,
    `Papers.«arxiv-2511.03343».neumannHelmholtzApprox_zero_potential`.
  - `Papers.«arxiv-2511.03343».neumannSeriesTerm`,
    `Papers.«arxiv-2511.03343».neumannSeriesTerm_def`,
    `Papers.«arxiv-2511.03343».neumannSeriesTerm_zero`,
    `Papers.«arxiv-2511.03343».neumannSeriesTerm_succ`,
    `Papers.«arxiv-2511.03343».neumannSeriesTerm_eq_iterate`,
    `Papers.«arxiv-2511.03343».neumannHelmholtzApprox_eq_sum_neumannSeriesTerm`.
  - `Papers.«arxiv-2511.03343».perturbation_apply_eq_iff`,
    `Papers.«arxiv-2511.03343».one_sub_mul_neumannSeriesOp`,
    `Papers.«arxiv-2511.03343».neumannSeriesOp_mul_one_sub`,
    `Papers.«arxiv-2511.03343».sufficient_contraction_of_mul_lt_one`,
    `Papers.«arxiv-2511.03343».isUnit_one_sub_of_opNorm_lt_one`,
    `Papers.«arxiv-2511.03343».isUnit_perturbation_of_opNorm_lt_one`,
    `Papers.«arxiv-2511.03343».ringInverse_one_sub_eq_tsum`,
    `Papers.«arxiv-2511.03343».ringInverse_one_sub_apply_eq_tsum`,
    `Papers.«arxiv-2511.03343».norm_ringInverse_one_sub_sub_neumannSeriesOp_le`,
    `Papers.«arxiv-2511.03343».norm_exact_sub_neumannHelmholtzApprox_le`,
    `Papers.«arxiv-2511.03343».tendsto_neumannSeriesOp`,
    `Papers.«arxiv-2511.03343».tendsto_neumannHelmholtzApprox`.
* **Alternating convergence sign & first-term overshoot** (Subsection 4.1):
  - `Papers.«arxiv-2511.03343».inv_one_add_sub_geom_sum_neg`,
    `Papers.«arxiv-2511.03343».inv_one_add_lt_geom_sum_neg_even`,
    `Papers.«arxiv-2511.03343».geom_sum_neg_odd_lt_inv_one_add`,
    `Papers.«arxiv-2511.03343».neumann_first_order_overshoot`,
    `Papers.«arxiv-2511.03343».neumannSeriesOp_eigenmode_alternating`,
    `Papers.«arxiv-2511.03343».neumannSeriesOp_first_order_overshoot`.

## Source correspondence (`paper.tex`, `arXiv:2511.03343v1`)

Section `\label{S3}` (Eqs. `\label{eq:neumannseries}`, `\label{eq:Neumann}`, lines 291–306) and
Subsection 4.1 (lines 433–446). None of the results formalized here involve source discrepancies.
-/

public section

namespace Papers.arxiv_2511_03343

open Filter
open scoped BigOperators Topology

/-! ### 1. Banach-Space Perturbation Splitting and Truncated Neumann Series -/

section BanachNeumann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Truncated Neumann series operator $\sum_{m=0}^{M} T^m$ for a bounded linear operator
$T : E \to E$. -/
noncomputable def neumannSeriesOp (T : E →L[ℂ] E) (M : ℕ) : E →L[ℂ] E :=
  ∑ m ∈ Finset.range (M + 1), T ^ m

theorem neumannSeriesOp_def (T : E →L[ℂ] E) (M : ℕ) :
    neumannSeriesOp T M = ∑ m ∈ Finset.range (M + 1), T ^ m := by rfl

@[simp, grind =] theorem neumannSeriesOp_zero (T : E →L[ℂ] E) :
    neumannSeriesOp T 0 = 1 := by simp [neumannSeriesOp_def]

/-- Successor-cutoff recurrence for `neumannSeriesOp`. -/
theorem neumannSeriesOp_succ (T : E →L[ℂ] E) (M : ℕ) :
    neumannSeriesOp T (M + 1) = neumannSeriesOp T M + T ^ (M + 1) := by
  simp [neumannSeriesOp_def, Finset.sum_range_succ]

@[simp, grind =] theorem neumannSeriesOp_apply (T : E →L[ℂ] E) (M : ℕ) (u : E) :
    neumannSeriesOp T M u = ∑ m ∈ Finset.range (M + 1), (T ^ m) u := by
  rw [neumannSeriesOp_def, sum_apply]

@[simp] theorem neumannSeriesOp_zero_op (M : ℕ) :
    neumannSeriesOp (0 : E →L[ℂ] E) M = 1 := by
  induction M with
  | zero => exact neumannSeriesOp_zero 0
  | succ M ih => rw [neumannSeriesOp_succ, ih, zero_pow (Nat.succ_ne_zero M), add_zero]

/-- Truncated Neumann approximation
$\sum_{m=0}^{M} (-\tilde{b} L_{\mathrm{inv}} V)^m L_{\mathrm{inv}} u$ to the perturbed Helmholtz
equation $(L + \tilde{b} V) w = u$. -/
noncomputable def neumannHelmholtzApprox (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (M : ℕ) (u : E) : E :=
  neumannSeriesOp (-(bTilde • (L_inv.comp V))) M (L_inv u)

theorem neumannHelmholtzApprox_def (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (M : ℕ) (u : E) :
    neumannHelmholtzApprox L_inv V bTilde M u =
      neumannSeriesOp (-(bTilde • (L_inv.comp V))) M (L_inv u) := by rfl

@[simp, grind =] theorem neumannHelmholtzApprox_zero (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (u : E) :
    neumannHelmholtzApprox L_inv V bTilde 0 u = L_inv u := by
  simp [neumannHelmholtzApprox_def]

/-- Equivalence between `-(bTilde • (L_inv.comp V))` and `-(L_inv.comp (bTilde • V))` in
`neumannHelmholtzApprox`. -/
theorem neumannHelmholtzApprox_eq_alg (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (M : ℕ) (u : E) :
    neumannHelmholtzApprox L_inv V bTilde M u =
      neumannSeriesOp (-(L_inv.comp (bTilde • V))) M (L_inv u) := by
  rw [neumannHelmholtzApprox_def, ContinuousLinearMap.comp_smul]

@[simp] theorem neumannHelmholtzApprox_zero_potential (L_inv : E →L[ℂ] E) (bTilde : ℂ) (M : ℕ)
    (u : E) : neumannHelmholtzApprox L_inv 0 bTilde M u = L_inv u := by
  simp [neumannHelmholtzApprox_def]

/-- Individual $m$-th term $(-\tilde{b} L_{\mathrm{inv}} V)^m (L_{\mathrm{inv}} u)$ of the
perturbation Neumann series. -/
noncomputable def neumannSeriesTerm (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (m : ℕ) (u : E) : E :=
  ((-(bTilde • (L_inv.comp V))) ^ m) (L_inv u)

theorem neumannSeriesTerm_def (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (m : ℕ) (u : E) :
    neumannSeriesTerm L_inv V bTilde m u =
      ((-(bTilde • (L_inv.comp V))) ^ m) (L_inv u) := by rfl

@[simp, grind =] theorem neumannSeriesTerm_zero (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (u : E) :
    neumannSeriesTerm L_inv V bTilde 0 u = L_inv u := by simp [neumannSeriesTerm_def]

/-- Recurrence for `neumannSeriesTerm`: each step applies `V` and one additional `L_inv`,
yielding `m + 1` total applications of `L_inv` at index `m`. -/
theorem neumannSeriesTerm_succ (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (m : ℕ) (u : E) :
    neumannSeriesTerm L_inv V bTilde (m + 1) u =
      -(bTilde • L_inv (V (neumannSeriesTerm L_inv V bTilde m u))) := by
  rw [neumannSeriesTerm_def, pow_succ', ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ← neumannSeriesTerm_def]

/-- Iteration characterization showing `neumannSeriesTerm` applies `L_inv` once initially and
once per iteration step `0 ≤ k < m`, totaling `m + 1` applications of `L_inv`. -/
theorem neumannSeriesTerm_eq_iterate (L_inv V : E →L[ℂ] E) (bTilde : ℂ) (m : ℕ) (u : E) :
    neumannSeriesTerm L_inv V bTilde m u =
      (fun x ↦ -(bTilde • L_inv (V x)))^[m] (L_inv u) := by
  induction m with
  | zero => simp
  | succ m ih => rw [neumannSeriesTerm_succ, Function.iterate_succ_apply', ih]

/-- Expansion of `neumannHelmholtzApprox` as the sum of `neumannSeriesTerm`. -/
theorem neumannHelmholtzApprox_eq_sum_neumannSeriesTerm (L_inv V : E →L[ℂ] E) (bTilde : ℂ)
    (M : ℕ) (u : E) :
    neumannHelmholtzApprox L_inv V bTilde M u =
      ∑ m ∈ Finset.range (M + 1), neumannSeriesTerm L_inv V bTilde m u := by
  simp [neumannHelmholtzApprox_def, neumannSeriesTerm_def]

/-- Algebraic perturbation splitting equivalence: when `L` and `L_inv` are two-sided inverses,
`(L + bTilde • V) w = u` holds if and only if `(1 - (-(bTilde • (L_inv.comp V)))) w = L_inv u`.
-/
theorem perturbation_apply_eq_iff {L L_inv : E →L[ℂ] E} (hRL : L.comp L_inv = 1)
    (hLR : L_inv.comp L = 1) (V : E →L[ℂ] E) (bTilde : ℂ) (w u : E) :
    (L + bTilde • V) w = u ↔ (1 - (-(bTilde • (L_inv.comp V)))) w = L_inv u := by
  have hleft : L_inv.comp (L + bTilde • V) = 1 - (-(bTilde • (L_inv.comp V))) := by
    ext x; simp [hLR]
  have hright : L.comp (1 - (-(bTilde • (L_inv.comp V)))) = L + bTilde • V := by
    ext x
    have hcomp : L (L_inv (V x)) = V x := by
      simpa [ContinuousLinearMap.mul_def] using
        congrArg (fun f : E →L[ℂ] E ↦ f (V x)) hRL
    simp [hcomp]
  constructor
  · intro hw
    calc
      (1 - (-(bTilde • (L_inv.comp V)))) w = (L_inv.comp (L + bTilde • V)) w := by
        rw [hleft]
      _ = L_inv ((L + bTilde • V) w) := rfl
      _ = L_inv u := by rw [hw]
  · intro hw
    calc
      (L + bTilde • V) w = (L.comp (1 - (-(bTilde • (L_inv.comp V))))) w := by
        rw [hright]
      _ = L ((1 - (-(bTilde • (L_inv.comp V)))) w) := rfl
      _ = L (L_inv u) := by rw [hw]
      _ = u := by
        simpa [ContinuousLinearMap.mul_def] using
          congrArg (fun f : E →L[ℂ] E ↦ f u) hRL

/-- Left telescoping identity `(1 - T) * neumannSeriesOp T M = 1 - T ^ (M + 1)`. -/
theorem one_sub_mul_neumannSeriesOp (T : E →L[ℂ] E) (M : ℕ) :
    (1 - T) * neumannSeriesOp T M = 1 - T ^ (M + 1) := by
  rw [neumannSeriesOp_def, Finset.mul_sum]
  have hterm : ∀ m, (1 - T) * T ^ m = T ^ m - T ^ (m + 1) := fun m ↦ by
    rw [sub_mul, one_mul, pow_succ']
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun m ↦ T ^ m) (M + 1), pow_zero]

/-- Right telescoping identity `neumannSeriesOp T M * (1 - T) = 1 - T ^ (M + 1)`. -/
theorem neumannSeriesOp_mul_one_sub (T : E →L[ℂ] E) (M : ℕ) :
    neumannSeriesOp T M * (1 - T) = 1 - T ^ (M + 1) := by
  rw [neumannSeriesOp_def, Finset.sum_mul]
  have hterm : ∀ m, T ^ m * (1 - T) = T ^ m - T ^ (m + 1) := fun m ↦ by
    rw [mul_sub, mul_one, pow_succ]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun m ↦ T ^ m) (M + 1), pow_zero]

/-- Sufficient contraction criterion in operator norm: `‖bTilde‖ * ‖L_inv‖ * ‖V‖ < 1` implies
`‖-(bTilde • (L_inv.comp V))‖ < 1`. -/
theorem sufficient_contraction_of_mul_lt_one {L_inv V : E →L[ℂ] E} {bTilde : ℂ}
    (h : ‖bTilde‖ * ‖L_inv‖ * ‖V‖ < 1) :
    ‖-(bTilde • (L_inv.comp V))‖ < 1 := by
  calc
    ‖-(bTilde • (L_inv.comp V))‖ = ‖bTilde‖ * ‖L_inv.comp V‖ := by rw [norm_neg, norm_smul]
    _ ≤ ‖bTilde‖ * (‖L_inv‖ * ‖V‖) := by
      gcongr; exact ContinuousLinearMap.opNorm_comp_le L_inv V
    _ = ‖bTilde‖ * ‖L_inv‖ * ‖V‖ := by ring
    _ < 1 := h

private lemma norm_op_pow_le (T : E →L[ℂ] E) (m : ℕ) : ‖T ^ m‖ ≤ 1 * ‖T‖ ^ m := by
  cases m with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ m =>
    rw [one_mul]
    exact norm_pow_le' T m.succ_pos

section Complete

variable [CompleteSpace E]

/-- If `‖T‖ < 1`, then `1 - T` is a unit in `E →L[ℂ] E`. -/
theorem isUnit_one_sub_of_opNorm_lt_one {T : E →L[ℂ] E} (hT : ‖T‖ < 1) :
    IsUnit (1 - T) :=
  isUnit_one_sub_of_norm_lt_one hT

/-- Invertibility of the perturbed operator `L + bTilde • V` and explicit preconditioned inverse
formula when `L` and `L_inv` are two-sided inverses and `‖-(bTilde • (L_inv.comp V))‖ < 1`. -/
theorem isUnit_perturbation_of_opNorm_lt_one {L L_inv V : E →L[ℂ] E} {bTilde : ℂ}
    (hRL : L.comp L_inv = 1) (hLR : L_inv.comp L = 1)
    (hT : ‖-(bTilde • (L_inv.comp V))‖ < 1) :
    IsUnit (L + bTilde • V) ∧
      Ring.inverse (L + bTilde • V) =
        (Ring.inverse (1 - (-(bTilde • (L_inv.comp V))))).comp L_inv := by
  let T : E →L[ℂ] E := -(bTilde • (L_inv.comp V))
  obtain ⟨uA, huA⟩ := isUnit_one_sub_of_opNorm_lt_one hT
  let uL : (E →L[ℂ] E)ˣ := ⟨L, L_inv, hRL, hLR⟩
  have hprod : ((uL * uA : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = L + bTilde • V := by
    change L * (uA : E →L[ℂ] E) = L + bTilde • V
    rw [huA]
    ext x
    have hcomp : L (L_inv (V x)) = V x := by
      simpa [ContinuousLinearMap.mul_def] using
        congrArg (fun f : E →L[ℂ] E ↦ f (V x)) hRL
    simp [ContinuousLinearMap.mul_def, hcomp]
  refine ⟨⟨uL * uA, hprod⟩, ?_⟩
  rw [← hprod, Ring.inverse_unit, mul_inv_rev]
  change (uA⁻¹ : (E →L[ℂ] E)ˣ).val * (uL⁻¹ : (E →L[ℂ] E)ˣ).val =
    (Ring.inverse (1 - T)).comp L_inv
  rw [← Ring.inverse_unit uA, huA]
  rfl

/-- Infinite Neumann series representation `Ring.inverse (1 - T) = ∑' m : ℕ, T ^ m` when
`‖T‖ < 1`. -/
theorem ringInverse_one_sub_eq_tsum {T : E →L[ℂ] E} (hT : ‖T‖ < 1) :
    Ring.inverse (1 - T) = ∑' m : ℕ, T ^ m :=
  (geom_series_eq_inverse T hT).symm

/-- Pointwise Neumann series representation `Ring.inverse (1 - T) u = ∑' m : ℕ, (T ^ m) u` when
`‖T‖ < 1`. -/
theorem ringInverse_one_sub_apply_eq_tsum {T : E →L[ℂ] E} (hT : ‖T‖ < 1) (u : E) :
    Ring.inverse (1 - T) u = ∑' m : ℕ, (T ^ m) u :=
  ((ContinuousLinearMap.apply ℂ E u).hasSum (hasSum_geom_series_inverse T hT)).tsum_eq.symm

/-- Geometric operator-norm truncation error bound for `neumannSeriesOp` when `‖T‖ < 1`. -/
theorem norm_ringInverse_one_sub_sub_neumannSeriesOp_le {T : E →L[ℂ] E} (hT : ‖T‖ < 1)
    (M : ℕ) :
    ‖Ring.inverse (1 - T) - neumannSeriesOp T M‖ ≤ ‖T‖ ^ (M + 1) / (1 - ‖T‖) := by
  have hle := norm_sub_le_of_geometric_bound_of_hasSum hT (norm_op_pow_le T)
    (hasSum_geom_series_inverse T hT) (M + 1)
  rw [norm_sub_rev, ← neumannSeriesOp_def, one_mul] at hle
  exact hle

/-- Exact error bound between a solution `w` of `(L + bTilde • V) w = u` and the truncated
Neumann approximation `neumannHelmholtzApprox L_inv V bTilde M u`. -/
theorem norm_exact_sub_neumannHelmholtzApprox_le {L L_inv V : E →L[ℂ] E} {bTilde : ℂ}
    (hRL : L.comp L_inv = 1) (hLR : L_inv.comp L = 1)
    (hT : ‖-(bTilde • (L_inv.comp V))‖ < 1) {w u : E} (hw : (L + bTilde • V) w = u)
    (M : ℕ) :
    ‖w - neumannHelmholtzApprox L_inv V bTilde M u‖ ≤
      (‖-(bTilde • (L_inv.comp V))‖ ^ (M + 1) /
        (1 - ‖-(bTilde • (L_inv.comp V))‖)) * ‖L_inv u‖ := by
  let T : E →L[ℂ] E := -(bTilde • (L_inv.comp V))
  have hw' : (1 - T) w = L_inv u := (perturbation_apply_eq_iff hRL hLR V bTilde w u).mp hw
  have hmul_inv : Ring.inverse (1 - T) * (1 - T) = 1 :=
    Ring.inverse_mul_cancel (1 - T) (isUnit_one_sub_of_opNorm_lt_one hT)
  have hw_eq : w = Ring.inverse (1 - T) (L_inv u) := by
    calc
      w = (1 : E →L[ℂ] E) w := rfl
      _ = (Ring.inverse (1 - T) * (1 - T)) w := by rw [hmul_inv]
      _ = Ring.inverse (1 - T) ((1 - T) w) := rfl
      _ = Ring.inverse (1 - T) (L_inv u) := by rw [hw']
  rw [hw_eq, neumannHelmholtzApprox_def, ← sub_apply]
  calc
    ‖(Ring.inverse (1 - T) - neumannSeriesOp T M) (L_inv u)‖
        ≤ ‖Ring.inverse (1 - T) - neumannSeriesOp T M‖ * ‖L_inv u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖T‖ ^ (M + 1) / (1 - ‖T‖)) * ‖L_inv u‖ := by
      gcongr; exact norm_ringInverse_one_sub_sub_neumannSeriesOp_le hT M

/-- Convergence of the truncated Neumann operator series `neumannSeriesOp T M` to
`Ring.inverse (1 - T)` in operator norm as `M → ∞`. -/
theorem tendsto_neumannSeriesOp {T : E →L[ℂ] E} (hT : ‖T‖ < 1) :
    Tendsto (fun M ↦ neumannSeriesOp T M) atTop (𝓝 (Ring.inverse (1 - T))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hpow : Tendsto (fun M : ℕ ↦ ‖T‖ ^ (M + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm (fun M ↦ ?_) (by simpa [zero_div] using hpow.div_const (1 - ‖T‖))
  rw [norm_sub_rev]
  exact norm_ringInverse_one_sub_sub_neumannSeriesOp_le hT M

/-- Convergence of `neumannHelmholtzApprox L_inv V bTilde M u` to the exact perturbed solution `w`
as `M → ∞`. -/
theorem tendsto_neumannHelmholtzApprox {L L_inv V : E →L[ℂ] E} {bTilde : ℂ}
    (hRL : L.comp L_inv = 1) (hLR : L_inv.comp L = 1)
    (hT : ‖-(bTilde • (L_inv.comp V))‖ < 1) {w u : E} (hw : (L + bTilde • V) w = u) :
    Tendsto (fun M ↦ neumannHelmholtzApprox L_inv V bTilde M u) atTop (𝓝 w) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let T : E →L[ℂ] E := -(bTilde • (L_inv.comp V))
  have hpow : Tendsto (fun M : ℕ ↦ ‖T‖ ^ (M + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun M : ℕ ↦ (‖T‖ ^ (M + 1) / (1 - ‖T‖)) * ‖L_inv u‖) atTop (𝓝 0) := by
    simpa [zero_div, zero_mul] using (hpow.div_const (1 - ‖T‖)).mul_const ‖L_inv u‖
  refine squeeze_zero_norm (fun M ↦ ?_) hlim
  rw [norm_sub_rev]
  exact norm_exact_sub_neumannHelmholtzApprox_le hRL hLR hT hw M

end Complete

end BanachNeumann

/-! ### 2. Alternating Convergence Sign and First-Term Over-Correction -/

section AlternatingSign

/-- Exact alternating remainder identity for the truncated geometric series of `-a`:
$(1 + a)^{-1} - \sum_{m=0}^{M} (-a)^m = (-1)^{M+1} a^{M+1} / (1 + a)$. -/
theorem inv_one_add_sub_geom_sum_neg {a : ℝ} (ha : 1 + a ≠ 0) (M : ℕ) :
    (1 + a)⁻¹ - ∑ m ∈ Finset.range (M + 1), (-a) ^ m =
      (-1 : ℝ) ^ (M + 1) * a ^ (M + 1) / (1 + a) := by
  refine eq_div_of_mul_eq ha ?_
  have hterm : ∀ m, (-a) ^ m * (1 + a) = (-a) ^ m - (-a) ^ (m + 1) := fun m ↦ by
    rw [pow_succ]; ring
  rw [sub_mul, inv_mul_cancel₀ ha, Finset.sum_mul]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun m ↦ (-a) ^ m) (M + 1), pow_zero, sub_sub_cancel, neg_pow]

/-- Even-cutoff overestimation: for `0 < a`, the partial sum with `2 * k + 1` terms (`M = 2 * k`)
strictly exceeds `(1 + a)⁻¹`. -/
theorem inv_one_add_lt_geom_sum_neg_even {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (1 + a)⁻¹ < ∑ m ∈ Finset.range (2 * k + 1), (-a) ^ m := by
  have h1a : 0 < 1 + a := by linarith
  have hrem := inv_one_add_sub_geom_sum_neg h1a.ne' (2 * k)
  have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hneg, neg_one_mul] at hrem
  have hneg_rem : (1 + a)⁻¹ - ∑ m ∈ Finset.range (2 * k + 1), (-a) ^ m < 0 := by
    rw [hrem, neg_div]
    exact neg_lt_zero.mpr (div_pos (pow_pos ha _) h1a)
  linarith

/-- Odd-cutoff underestimation: for `0 < a`, the partial sum with `2 * k + 2` terms
(`M = 2 * k + 1`) is strictly below `(1 + a)⁻¹`. -/
theorem geom_sum_neg_odd_lt_inv_one_add {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∑ m ∈ Finset.range (2 * k + 2), (-a) ^ m < (1 + a)⁻¹ := by
  have h1a : 0 < 1 + a := by linarith
  have hrem := inv_one_add_sub_geom_sum_neg h1a.ne' (2 * k + 1)
  have hpos : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
  rw [hpos, one_mul] at hrem
  have hpos_rem : 0 < (1 + a)⁻¹ - ∑ m ∈ Finset.range (2 * k + 2), (-a) ^ m := by
    rw [hrem]; exact div_pos (pow_pos ha _) h1a
  linarith

/-- First-order (`M = 1`) overshoot when `a ≥ 2`: the two-term partial sum `1 - a` satisfies
`‖1 - a‖ ≥ 1 > (1 + a)⁻¹`. -/
theorem neumann_first_order_overshoot {a : ℝ} (ha : 2 ≤ a) :
    (1 + a)⁻¹ < 1 ∧ 1 ≤ ‖∑ m ∈ Finset.range 2, (-a) ^ m‖ := by
  have hsum : ∑ m ∈ Finset.range 2, (-a) ^ m = 1 - a := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
  rw [hsum, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  exact ⟨inv_lt_one_of_one_lt₀ (by linarith), by linarith⟩

/-- Eigenmode alternating convergence of `neumannSeriesOp`: if `T u = (-a) • u` with `0 < a < 1`,
`u ≠ 0`, and `‖T‖ < 1`, then the exact error along `u` matches the scalar remainder formula,
alternates sign between even (`M = 2 * k`) and odd (`M = 2 * k + 1`) cutoffs, and strictly
decreases in norm at every step. -/
theorem neumannSeriesOp_eigenmode_alternating {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : ‖T‖ < 1) {u : E} (hu : u ≠ 0) (hTu : T u = (-(a : ℂ)) • u) :
    (∀ M, Ring.inverse (1 - T) u - neumannSeriesOp T M u =
      ((((-1 : ℝ) ^ (M + 1) * a ^ (M + 1) / (1 + a) : ℝ) : ℂ)) • u) ∧
    (∀ k, ∃ c : ℝ, 0 < c ∧
      neumannSeriesOp T (2 * k) u - Ring.inverse (1 - T) u = (c : ℂ) • u) ∧
    (∀ k, ∃ c : ℝ, 0 < c ∧
      Ring.inverse (1 - T) u - neumannSeriesOp T (2 * k + 1) u = (c : ℂ) • u) ∧
    (∀ M, ‖Ring.inverse (1 - T) u - neumannSeriesOp T (M + 1) u‖ <
      ‖Ring.inverse (1 - T) u - neumannSeriesOp T M u‖) := by
  have h1a : (1 + a : ℝ) ≠ 0 := by linarith
  have hpow : ∀ m : ℕ, (T ^ m) u = ((((-a) ^ m : ℝ) : ℂ)) • u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        map_smul, hTu, smul_smul]
      congr 1; push_cast; ring
  have hseries : ∀ M : ℕ,
      neumannSeriesOp T M u = ((∑ m ∈ Finset.range (M + 1), (-a) ^ m : ℝ) : ℂ) • u := by
    intro M
    rw [neumannSeriesOp_apply]
    simp_rw [hpow, ← Finset.sum_smul]
    congr 1; push_cast; rfl
  have hinv_u : Ring.inverse (1 - T) u = (((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • u := by
    have hmul : Ring.inverse (1 - T) * (1 - T) = 1 :=
      Ring.inverse_mul_cancel (1 - T) (isUnit_one_sub_of_opNorm_lt_one hT)
    have heig : (1 - T) ((((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • u) = u := by
      calc
        (1 - T) ((((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • u)
            = (((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • (u - (-(a : ℂ)) • u) := by
              rw [map_smul, sub_apply, ContinuousLinearMap.one_def,
                ContinuousLinearMap.id_apply, hTu]
        _ = (((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : ℂ) • u + (a : ℂ) • u) := by
              rw [neg_smul, sub_neg_eq_add, one_smul]
        _ = (((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • ((1 + (a : ℂ)) • u) := by
              rw [add_smul]
        _ = (((1 + (a : ℂ))⁻¹ * (1 + (a : ℂ))) • u) := by
              rw [smul_smul]; push_cast; rfl
        _ = u := by rw [inv_mul_cancel₀ (by exact_mod_cast h1a), one_smul]
    calc
      Ring.inverse (1 - T) u =
          Ring.inverse (1 - T) ((1 - T) ((((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • u)) := by rw [heig]
      _ = (Ring.inverse (1 - T) * (1 - T)) ((((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • u) := rfl
      _ = (((1 + a : ℝ)⁻¹ : ℝ) : ℂ) • u := by rw [hmul]; rfl
  have herr : ∀ M : ℕ, Ring.inverse (1 - T) u - neumannSeriesOp T M u =
      ((((-1 : ℝ) ^ (M + 1) * a ^ (M + 1) / (1 + a) : ℝ) : ℂ)) • u := fun M ↦ by
    rw [hinv_u, hseries M, ← sub_smul]
    congr 1
    rw [← Complex.ofReal_sub, inv_one_add_sub_geom_sum_neg h1a M]
  refine ⟨herr, ?_, ?_, ?_⟩
  · intro k
    refine ⟨a ^ (2 * k + 1) / (1 + a), div_pos (pow_pos ha0 _) (by linarith), ?_⟩
    have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hsub := congrArg Neg.neg (herr (2 * k))
    rw [neg_sub, h1, neg_one_mul, neg_div, Complex.ofReal_neg, neg_smul, neg_neg] at hsub
    exact hsub
  · intro k
    refine ⟨a ^ (2 * k + 2) / (1 + a), div_pos (pow_pos ha0 _) (by linarith), ?_⟩
    have h1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
    simpa [h1] using herr (2 * k + 1)
  · intro M
    rw [herr (M + 1), herr M, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hnorm_err : ∀ n : ℕ, |(-1 : ℝ) ^ (n + 1) * a ^ (n + 1) / (1 + a)| =
        a ^ (n + 1) / (1 + a) := fun n ↦ by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos ha0 _), abs_of_pos (by linarith)]
    rw [hnorm_err (M + 1), hnorm_err M]
    have hpow_lt : a ^ (M + 2) < a ^ (M + 1) := by
      rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos ha0 _) ha1
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hpow_lt (by linarith))
      (norm_pos_iff.mpr hu)

/-- Operator eigenmode overshoot at `M = 1`: if `T u = (-a) • u` with `a ≥ 2`, then
`‖neumannSeriesOp T 1 u‖ ≥ ‖u‖`. -/
theorem neumannSeriesOp_first_order_overshoot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E →L[ℂ] E} {a : ℝ} (ha : 2 ≤ a) {u : E}
    (hTu : T u = (-(a : ℂ)) • u) :
    ‖u‖ ≤ ‖neumannSeriesOp T 1 u‖ := by
  have h1 : neumannSeriesOp T 1 u = ((1 - a : ℝ) : ℂ) • u := by
    calc
      neumannSeriesOp T 1 u = (1 : E →L[ℂ] E) u + T u := by
        rw [neumannSeriesOp_succ, neumannSeriesOp_zero, add_apply, pow_one]
      _ = (1 : ℂ) • u + (-(a : ℂ)) • u := by
        rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, one_smul, hTu]
      _ = ((1 - a : ℝ) : ℂ) • u := by rw [← add_smul]; push_cast; ring_nf
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  exact le_mul_of_one_le_left (norm_nonneg u) (by linarith)

end AlternatingSign

end Papers.arxiv_2511_03343
