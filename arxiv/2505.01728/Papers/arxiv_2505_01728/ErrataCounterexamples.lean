module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjie Yang, Pingzhi Fan, Zhiguo Ding,
   Jingqiu Gao, "Improved ALOHA-based URA with Index Modulation: Efficient Decoding and
   Analysis", arXiv:2505.01728 (v1), https://arxiv.org/abs/2505.01728. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_01728/README.md.
-/

public import Papers.arxiv_2505_01728.CollisionAndSDR
public import Papers.arxiv_2505_01728.HardDecisionDecoder
public import Papers.arxiv_2505_01728.SystemModel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Repairs (`arXiv:2505.01728v1`)

This module records formal counterexamples on genuine carriers under the standing assumptions of
Yang, Fan, Ding, and Gao, *Improved ALOHA-based URA with Index Modulation: Efficient Decoding and
Analysis* (`arXiv:2505.01728v1`), alongside the corresponding repaired statements used in the
formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `eq6_table1_mismatch`, `eq6_repaired_table1_exact`: algebraic mismatch between Eq. (6)
  ($L_{bd} = L_{bs} - L_{bp} - L_{bI}$) and Table I ($L_{bs}=70, L_p=23, L_{bp}=14, L_{bd}=48,
  L_{bI}=9$), and exact codeword-length reconciliation via `bpskDataLength`.
* `section3a_ge_zero_selects_all_pilots`, `section3a_repaired_gt_zero_empty_at_zero`: non-strict
  inequality $\xi_i \ge 0$ in Section III.A selects all $2^{L_{bp}}$ codebook pilots on any
  nonnegative CB-ML state $\xi$ (in particular all $2^{14} = 16384$ pilots at $\xi = 0$),
  whereas `detectedPilotSet` ($\xi_i > 0$) isolates active pilots.
* `eq16_unweighted_sic_residual_nonzero`, `eq16_repaired_sic_exact`: subtracting
  $\hat{\mathbf{s}}_u^{AP} \otimes [\hat{\mathbf{a}}_{i_u}, \hat{\mathbf{s}}_u^{\mathrm{BPSK}}]$
  without the channel estimate $\hat{\mathbf{g}}_u$ leaves a nonzero residual when
  $\mathbf{g}_u \ne \mathbf{1}_M$, whereas `sicSubtractSignal` achieves exact cancellation.
* `alg1_unrestricted_argmin_premature_break`: taking the unrestricted $\arg\min$ over all
  sub-slots in Algorithm 1 line 5 breaks immediately whenever an idle sub-slot coexists with a
  decodable nonempty sub-slot, whereas restricting to `nonemptySubslots` (`hdShouldStop`)
  continues decoding.
* `sdr_omitted_last_diag_false_rank1`, `sdr_omitted_last_diag_unbounded_below`: omitting the
  $(N_a^{n_s}+1)$-th diagonal constraint $\mathbf{C}[N_a^{n_s}+1, N_a^{n_s}+1] = 1$ in Eqs.
  (23)–(25) breaks the rank-1 equivalence $\mathbf{C} = \mathbf{c}\mathbf{c}^T$ and renders the
  SDR objective unbounded below.

## Source correspondence

* Section II Eq. (6) vs. Table I (Section VI), Section III.A ($\hat{\mathcal{U}}$),
  Section III.D Eq. (16) vs. Fig. 2, Section IV Algorithm 1 lines 5–7, and
  Section IV-B Eqs. (23)–(25) of `arXiv:2505.01728v1`.
* Formal counterexamples and sharp repairs for the five compiled discrepancies documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_01728

open scoped Matrix

/-! ### 1. Eq. (6) vs. Table I Codeword Length Discrepancy -/

/-- Counterexample for Eq. (6): at Table I parameters (`L_bs = 70`, `L_bp = 14`, `L_bI = 9`,
`L_p = 23`), the formula `L_bs - L_bp - L_bI` evaluates to `47 ≠ 48`, so
`L_p + (L_bs - L_bp - L_bI) = 70 ≠ L_bs + 1`. -/
theorem eq6_table1_mismatch :
    70 - 14 - 9 ≠ 48 ∧ pilotCodewordLength 14 9 + (70 - 14 - 9) ≠ 70 + 1 := by
  rw [pilotCodewordLength_def]
  omega

/-- Sharp repair of Eq. (6): `bpskDataLength L_bs L_bp L_bI = L_bs + 1 - L_bp - L_bI` matches
Table I (`48`) and satisfies `L_p + L_bd = L_bs + 1 = 71`. -/
theorem eq6_repaired_table1_exact :
    bpskDataLength 70 14 9 = 48 ∧
      pilotCodewordLength 14 9 + bpskDataLength 70 14 9 = 70 + 1 :=
  ⟨bpskDataLength_table1, pilotCodewordLength_add_bpskDataLength (by omega)⟩

/-! ### 2. Section III.A Active Pilot Threshold (`ξ_i ≥ 0` vs. `ξ_i > 0`) -/

/-- Counterexample for Section III.A: because CB-ML updates preserve `0 ≤ ξ_i` for every index `i`
(`cbmlOptimalStep_nonneg_add`), the non-strict set `{i : Fin (2 ^ Lbp) | 0 ≤ ξ i}` equals the
entire pilot codebook of size `2 ^ Lbp` (`16384` at `L_bp = 14`) even when `ξ = 0`. -/
theorem section3a_ge_zero_selects_all_pilots (Lbp : ℕ) (xi : Fin (2 ^ Lbp) → ℝ)
    (hxi : ∀ i, 0 ≤ xi i) :
    (Finset.univ.filter fun i ↦ 0 ≤ xi i) = Finset.univ ∧
      (Finset.univ.filter fun i ↦ 0 ≤ xi i).card = 2 ^ Lbp := by
  have huniv : (Finset.univ.filter fun i ↦ 0 ≤ xi i) = Finset.univ := by
    ext i
    simp [hxi i]
  exact ⟨huniv, by rw [huniv, Finset.card_univ, Fintype.card_fin]⟩

/-- Sharp repair of Section III.A: `detectedPilotSet` (`0 < ξ_i`) returns `∅` on the zero state
`ξ = 0` at `L_bp = 14`. -/
theorem section3a_repaired_gt_zero_empty_at_zero :
    detectedPilotSet (fun _ : Fin (2 ^ 14) ↦ (0 : ℝ)) = ∅ := by
  ext i
  simp

/-! ### 3. Eq. (16) Missing Channel Estimate Factor in SIC -/

/-- Counterexample for Eq. (16): on a noiseless single-user MIMO signal (`M = 4`, `N_slot = 2`,
`L_c = 2`) with non-unit channel `g = (2, 0, 0, 0)`, subtracting the unweighted outer product
`1_M ⊗ x` instead of `gHat ⊗ x` fails to cancel the user's signal. -/
theorem eq16_unweighted_sic_residual_nonzero :
    let g : Fin 4 → ℂ := ![2, 0, 0, 0]
    let sAP : Fin 2 → ℂ := ![1, 0]
    let c : Fin 2 → ℂ := ![1, 1]
    let Y : Matrix (Fin 4) (Fin (2 * 2)) ℂ :=
      mimoReceivedSignal (fun _ : Fin 1 ↦ g) (fun _ : Fin 1 ↦ spreadSignal sAP c) 0
    Y - Matrix.vecMulVec (fun _ : Fin 4 ↦ (1 : ℂ)) (spreadSignal sAP c) ≠ 0 := by
  intro g sAP c Y hzero
  have h00 := congrFun₂ hzero 0 (finProdFinEquiv (0, 0))
  simp only [Y, mimoReceivedSignal_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.zero_apply, add_zero, Matrix.sub_apply,
    Matrix.vecMulVec_apply, spreadSignal_apply, g, sAP, c, Matrix.cons_val_zero] at h00
  norm_num at h00

/-- Sharp repair of Eq. (16) matching Fig. 2: `sicSubtractSignal` with `gHat = g` cancels the
single-user signal identically to `0`. -/
theorem eq16_repaired_sic_exact :
    let g : Fin 4 → ℂ := ![2, 0, 0, 0]
    let sAP : Fin 2 → ℂ := ![1, 0]
    let c : Fin 2 → ℂ := ![1, 1]
    let Y : Matrix (Fin 4) (Fin (2 * 2)) ℂ :=
      mimoReceivedSignal (fun _ : Fin 1 ↦ g) (fun _ : Fin 1 ↦ spreadSignal sAP c) 0
    sicSubtractSignal Y g sAP c = 0 := by
  intro g sAP c Y
  simpa [Y, mimoReceivedSignal_def] using
    sicSubtractSignal_exact (S := (Finset.univ : Finset (Fin 1))) (u₀ := 0)
      (Finset.mem_univ 0) (fun _ ↦ g) (fun _ ↦ sAP) (fun _ ↦ c) 0

/-! ### 4. Algorithm 1 Lines 7–10 Premature Termination on Idle Sub-Slots -/

/-- Counterexample for Algorithm 1 lines 7–8: with `N_slot = 2` sub-slots, `M = 4` antennas,
`Uhat 0 = ∅` (idle), and `Uhat 1 = {0}` (1 decodable user), the unrestricted minimum cardinality
over all sub-slots is `0` (triggering line 8's break), whereas the nonempty-slot restriction
`hdShouldStop 4 Uhat` does not terminate. -/
theorem alg1_unrestricted_argmin_premature_break :
    let Uhat : Fin 2 → Finset (Fin 1) := ![∅, {0}]
    (∃ ns : Fin 2, (Uhat ns).card = 0) ∧
      (∃ ns : Fin 2, 1 ≤ (Uhat ns).card ∧ (Uhat ns).card ≤ 4) ∧
      ¬ hdShouldStop 4 Uhat := by
  intro Uhat
  refine ⟨⟨0, by simp [Uhat]⟩, ⟨1, by simp [Uhat], by simp [Uhat]⟩, ?_⟩
  rw [hdShouldStop_iff]
  push Not
  exact ⟨1, by simp [Uhat], by simp [Uhat]⟩

/-! ### 5. Eqs. (23)–(26) Omitted `(N_a^{n_s} + 1)`-th Diagonal Constraint -/

/-- Counterexample for Eq. (24) without the last diagonal constraint: for `N = 1` (lifted index
type `Fin 1 ⊕ Unit`), `C = w wᵀ` with `w = (1, 0)` is positive semidefinite of rank `1` and has
`C (Sum.inl 0) (Sum.inl 0) = 1`, yet `C ≠ v vᵀ` for any binary sign vector
`v : Fin 1 ⊕ Unit → ℝ`. -/
theorem sdr_omitted_last_diag_false_rank1 :
    let w : Fin 1 ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let C : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ := Matrix.vecMulVec w w
    C.PosSemidef ∧ C.rank = 1 ∧ (∀ i : Fin 1, C (Sum.inl i) (Sum.inl i) = 1) ∧
      ¬ ∃ v : Fin 1 ⊕ Unit → ℝ, IsSignVec v ∧ C = Matrix.vecMulVec v v := by
  intro w C
  have hpsd : C.PosSemidef := by
    simpa only [C, star_trivial] using Matrix.posSemidef_vecMulVec_self_star w
  have hrank : C.rank = 1 := by
    have hle : C.rank ≤ 1 := Matrix.rank_vecMulVec_le w w
    have hpos : 0 < C.rank := by
      by_contra h0
      have hr0 : C.rank = 0 := by omega
      rw [Matrix.rank, Submodule.finrank_eq_zero] at hr0
      have hmem := LinearMap.mem_range_self C.mulVecLin (Pi.single (Sum.inl 0) 1)
      rw [hr0, Submodule.mem_bot] at hmem
      have hii := congrFun hmem (Sum.inl 0)
      simp [C, w, Matrix.vecMulVec_apply] at hii
    omega
  refine ⟨hpsd, hrank, fun i ↦ ?_, ?_⟩
  · fin_cases i
    simp [C, w, Matrix.vecMulVec_apply]
  · rintro ⟨v, hv, hCv⟩
    have hbot := congrFun₂ hCv (Sum.inr ()) (Sum.inr ())
    simp only [C, w, Matrix.vecMulVec_apply, Sum.elim_inr, mul_zero] at hbot
    have hsq : v (Sum.inr ()) ^ 2 = 1 := hv.sq_eq_one (Sum.inr ())
    nlinarith

/-- Unboundedness below of the SDR objective in Eq. (25) when `C (Sum.inr ()) (Sum.inr ()) = 1`
is omitted: for `Gtilde = bqpAugMatrix 0 (fun _ : Fin 1 ↦ 1)` and `w_t = (1, t)`, `C_t = w_t w_tᵀ`
is PSD with `C_t (Sum.inl 0) (Sum.inl 0) = 1`, while `trace (Gtilde * C_t) = -2 * t`. -/
theorem sdr_omitted_last_diag_unbounded_below (t : ℝ) :
    let Gtilde : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      bqpAugMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ : Fin 1 ↦ 1)
    let w : Fin 1 ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ t)
    let C : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ := Matrix.vecMulVec w w
    C.PosSemidef ∧ (∀ i : Fin 1, C (Sum.inl i) (Sum.inl i) = 1) ∧
      Matrix.trace (Gtilde * C) = -2 * t := by
  intro Gtilde w C
  have hpsd : C.PosSemidef := by
    simpa only [C, star_trivial] using Matrix.posSemidef_vecMulVec_self_star w
  refine ⟨hpsd, fun i ↦ ?_, ?_⟩
  · fin_cases i
    simp [C, w, Matrix.vecMulVec_apply]
  · rw [← quadForm_eq_trace_vecMulVec]
    simp [Gtilde, w, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    ring

end Papers.arxiv_2505_01728
