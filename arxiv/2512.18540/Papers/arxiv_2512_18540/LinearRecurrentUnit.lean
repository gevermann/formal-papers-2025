module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2512_18540.GNNSequenceOperator
public import Papers.arxiv_2512_18540.MLPStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Recurrent Units and Finite `L^p`-Gain Stability

Formalizes discrete-time causal geometric convolutions (`lpNorm_causalGeomConv_le`), complex
diagonal Linear Recurrent Units (`LRUConfig`, `lruState`, `lruOp`) with open-unit-disk eigenvalues
`‖λ_j‖ < 1` and bias-free MLP readout, explicit finite incremental and standard `L^p`-gain bounds
(`lruGainBound`, `hasIncrementalLpGain_lruOp`, `hasLpGain_lruOp`), and real state-space Schur-stable
LRUs (`SchurLRUConfig`, `exists_hasIncrementalLpGain_schurLruOp`, `exists_hasLpGain_schurLruOp`)
from `arXiv:2512.18540v2` (Section 3.1, eq. (15) and Proof of Corollary 1).

## Main declarations

- **Causal geometric convolution**: `lpNorm_causalGeomConv_le`.
- **Complex diagonal LRU**: `LRUConfig`, `lruRadius`, `lruRadius_nonneg`, `lruRadius_lt_one`,
  `norm_lambda_le_lruRadius`, `lruState`, `lruState_zero`, `lruState_succ`, `mlpReadout`,
  `lruOp`, `lruOp_def`, `lruOp_apply`, `isStrictlyCausal_lruState`, `isCausal_lruState`,
  `isCausal_lruOp`, `lruOp_zero`, `lruStateGain`, `lruStateGain_nonneg`, `lruDirectGain`,
  `lruDirectGain_nonneg`, `lruGainBound`, `lruGainBound_nonneg`, `hasIncrementalLpGain_lruOp`,
  `hasLpGain_lruOp`.
- **Real Schur-stable state-space LRU**: `SchurLRUConfig`, `schurLruState`, `schurLruState_zero`,
  `schurLruState_succ`, `schurLruOp`, `isStrictlyCausal_schurLruState`, `isCausal_schurLruState`,
  `isCausal_schurLruOp`, `exists_hasIncrementalLpGain_schurLruOp`, `exists_hasLpGain_schurLruOp`,
  `isSchurStable_diagonal_of_abs_lt_one`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 3.1 (*Separating Magnitude and Direction*, eq. (15) and Proof of
  Corollary 1): `LRUConfig`, `lruState`, `lruOp`, `lruGainBound`, `hasIncrementalLpGain_lruOp`,
  `hasLpGain_lruOp`, `SchurLRUConfig`, `exists_hasLpGain_schurLruOp`.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2512_18540

section LinearRecurrentUnit

/-- Discrete causal geometric convolution bound: if `0 ≤ r < 1`, `1 ≤ p`, `a ∈ ℓ_p`, and
`‖b t‖ ≤ ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * ‖a k‖` for all `t`, then `b ∈ ℓ_p` and
`lpNorm p b ≤ (1 / (1 - r)) * lpNorm p a`. -/
theorem lpNorm_causalGeomConv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : ℝ} (hp1 : 1 ≤ p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a : ℕ → E} {b : ℕ → F}
    (ha : Memℓp a (ENNReal.ofReal p))
    (hle : ∀ t, ‖b t‖ ≤ ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * ‖a k‖) :
    Memℓp b (ENNReal.ofReal p) ∧ lpNorm p b ≤ (1 / (1 - r)) * lpNorm p a := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hFact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have haSum : Summable (fun t : ℕ ↦ ‖a t‖ ^ p) :=
    (memℓp_iff_summable_rpow hp_pos a).mp ha
  let shiftNorm : ℕ → ℕ → ℝ := fun j t ↦ if j ≤ t then ‖a (t - j)‖ else 0
  have hshift_nonneg : ∀ j t, 0 ≤ shiftNorm j t := fun j t ↦ by
    dsimp only [shiftNorm]
    split_ifs <;> positivity
  have hshift_props : ∀ j : ℕ,
      Memℓp (shiftNorm j) (ENNReal.ofReal p) ∧ lpNorm p (shiftNorm j) = lpNorm p a := by
    intro j
    have hf_add : (fun m : ℕ ↦ ‖shiftNorm j (m + j)‖ ^ p) = fun m : ℕ ↦ ‖a m‖ ^ p := by
      ext m; simp [shiftNorm]
    have hfSum : Summable (fun t : ℕ ↦ ‖shiftNorm j t‖ ^ p) :=
      (summable_nat_add_iff j).mp (hf_add ▸ haSum)
    refine ⟨(memℓp_iff_summable_rpow hp_pos _).mpr hfSum, ?_⟩
    have hsplit := hfSum.sum_add_tsum_nat_add j
    have hzero : ∑ t ∈ Finset.range j, ‖shiftNorm j t‖ ^ p = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        simp [shiftNorm, not_le.mpr (Finset.mem_range.mp ht), Real.zero_rpow hp_pos.ne']
    rw [hzero, zero_add, hf_add] at hsplit
    rw [lpNorm_def, lpNorm_def, hsplit]
  have hgeom_le : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), r ^ j ≤ 1 / (1 - r) := by
    intro N
    rw [le_div_iff₀' (sub_pos.mpr hr1)]
    have hmul : (1 - r) * ∑ j ∈ Finset.range (N + 1), r ^ j = 1 - r ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [hmul]
    linarith [pow_nonneg hr0 (N + 1)]
  let C : ℝ := (1 / (1 - r)) * lpNorm p a
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hr1).le) (lpNorm_nonneg p a)
  have hfin : ∀ s : Finset ℕ, ∑ t ∈ s, ‖b t‖ ^ p ≤ C ^ p := by
    intro s
    let N : ℕ := s.sup id
    let g : ℕ → ℝ := ∑ j ∈ Finset.range (N + 1), (r ^ j) • shiftNorm j
    have hg_props : ∀ M : ℕ,
        Memℓp (∑ j ∈ Finset.range (M + 1), (r ^ j) • shiftNorm j) (ENNReal.ofReal p) ∧
        lpNorm p (∑ j ∈ Finset.range (M + 1), (r ^ j) • shiftNorm j) ≤
          (∑ j ∈ Finset.range (M + 1), r ^ j) * lpNorm p a := by
      intro M
      induction M with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton]
        refine ⟨(hshift_props 0).1.const_smul _, ?_⟩
        rw [lpNorm_smul hp_pos, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 0),
          (hshift_props 0).2]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        refine ⟨ih.1.add ((hshift_props (k + 1)).1.const_smul _), ?_⟩
        have hadd := lpNorm_add_le hp1 ih.1 ((hshift_props (k + 1)).1.const_smul (r ^ (k + 1)))
        rw [lpNorm_smul hp_pos, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 (k + 1)),
          (hshift_props (k + 1)).2] at hadd
        calc
          lpNorm p (∑ j ∈ Finset.range (k + 1), (r ^ j) • shiftNorm j +
              (r ^ (k + 1)) • shiftNorm (k + 1))
              ≤ lpNorm p (∑ j ∈ Finset.range (k + 1), (r ^ j) • shiftNorm j) +
                  r ^ (k + 1) * lpNorm p a := hadd
          _ ≤ (∑ j ∈ Finset.range (k + 1), r ^ j) * lpNorm p a + r ^ (k + 1) * lpNorm p a :=
            add_le_add ih.2 le_rfl
          _ = (∑ j ∈ Finset.range (k + 1 + 1), r ^ j) * lpNorm p a := by
            rw [Finset.sum_range_succ (fun j ↦ r ^ j) (k + 1), add_mul]
    obtain ⟨hg_mem, hg_norm⟩ := hg_props N
    have hg_le_C : lpNorm p g ≤ C :=
      hg_norm.trans (mul_le_mul_of_nonneg_right (hgeom_le N) (lpNorm_nonneg p a))
    have hg_sum : Summable (fun t : ℕ ↦ ‖g t‖ ^ p) :=
      (memℓp_iff_summable_rpow hp_pos g).mp hg_mem
    have hpt : ∀ t ∈ s, ‖b t‖ ≤ ‖g t‖ := by
      intro t ht
      have hg_eval : g t = ∑ j ∈ Finset.range (N + 1), r ^ j * shiftNorm j t := by simp [g]
      have hg_nonneg : 0 ≤ g t := by
        rw [hg_eval]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hr0 j) (hshift_nonneg j t)
      have hconv_eq : ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * ‖a k‖ =
          ∑ j ∈ Finset.range (t + 1), r ^ j * shiftNorm j t := by
        rw [← Finset.sum_range_reflect (fun k ↦ r ^ (t - k) * ‖a k‖) (t + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub1 : t + 1 - 1 - j = t - j := by omega
        have hsub2 : t - (t - j) = j := by omega
        simp only [shiftNorm, hjt, reduceIte, hsub1, hsub2]
      have hsub_sum : ∑ j ∈ Finset.range (t + 1), r ^ j * shiftNorm j t ≤ g t := by
        rw [hg_eval]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ (Finset.le_sup (f := id) ht)))
          fun j _ _ ↦ mul_nonneg (pow_nonneg hr0 j) (hshift_nonneg j t)
      rw [Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
      exact (hle t).trans (hconv_eq.trans_le hsub_sum)
    calc
      ∑ t ∈ s, ‖b t‖ ^ p ≤ ∑ t ∈ s, ‖g t‖ ^ p :=
        Finset.sum_le_sum fun t ht ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt t ht) hp_pos.le
      _ ≤ ∑' t : ℕ, ‖g t‖ ^ p :=
        hg_sum.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      _ = (lpNorm p g) ^ p := by
        rw [lpNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ C ^ p := Real.rpow_le_rpow (lpNorm_nonneg p g) hg_le_C hp_pos.le
  have hb_mem : Memℓp b (ENNReal.ofReal p) :=
    memℓp_gen' fun s ↦ by simpa [ENNReal.toReal_ofReal hp_pos.le] using hfin s
  refine ⟨hb_mem, ?_⟩
  have hb_sum : Summable (fun t : ℕ ↦ ‖b t‖ ^ p) :=
    (memℓp_iff_summable_rpow hp_pos b).mp hb_mem
  have hrpow : (lpNorm p b) ^ p ≤ C ^ p := by
    rw [lpNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    exact hb_sum.tsum_le_of_sum_le hfin
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg p b) p) hrpow
    (one_div_nonneg.mpr hp_pos.le)
  rwa [← Real.rpow_mul (lpNorm_nonneg p b), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hC_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow

private lemma lpNorm_linearState_le {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp1 : 1 ≤ p) {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    {d_out : ℕ} (dz : ℕ → E) (hdz : Memℓp dz (ENNReal.ofReal p))
    (stateOut : ℕ → Fin d_out → ℝ) (h0 : stateOut 0 = 0)
    (hconv : ∀ m : ℕ, ∑ i : Fin d_out, |stateOut (m + 1) i| ≤
      ∑ s ∈ Finset.range (m + 1), r ^ (m - s) * (K * ‖dz s‖)) :
    ∃ w_state : ℕ → ℝ, Memℓp w_state (ENNReal.ofReal p) ∧
      lpNorm p w_state ≤ (K / (1 - r)) * lpNorm p dz ∧
      ∀ t, ‖WithLp.toLp (ENNReal.ofReal p) (stateOut t)‖ ≤ w_state t := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let v : ℕ → ℝ := fun m ↦ ∑ s ∈ Finset.range (m + 1), r ^ (m - s) * (K * ‖dz s‖)
  have hv_nn : ∀ m, 0 ≤ v m := fun m ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hr0 _) (mul_nonneg hK (norm_nonneg _))
  have hv_conv := lpNorm_causalGeomConv_le hp1 hr0 hr1 (hdz.norm.const_smul K) (b := v)
    (fun m ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv_nn m)]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hK, norm_norm])
  let w_state : ℕ → ℝ := fun t ↦ Nat.rec (0 : ℝ) (fun m _ ↦ v m) t
  have hvSum : Summable (fun t : ℕ ↦ ‖v t‖ ^ p) :=
    (memℓp_iff_summable_rpow hp_pos v).mp hv_conv.1
  have hw_add : (fun m : ℕ ↦ ‖w_state (m + 1)‖ ^ p) = fun m : ℕ ↦ ‖v m‖ ^ p := rfl
  have hwSum : Summable (fun t : ℕ ↦ ‖w_state t‖ ^ p) :=
    (summable_nat_add_iff 1).mp (hw_add ▸ hvSum)
  have hsplit := hwSum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hw_add] at hsplit
  have h0_pow : ‖w_state 0‖ ^ p = 0 := by simp [w_state, Real.zero_rpow hp_pos.ne']
  rw [h0_pow, zero_add] at hsplit
  have hw_norm : lpNorm p w_state = lpNorm p v := by
    change (∑' t : ℕ, ‖w_state t‖ ^ p) ^ (1 / p) = (∑' t : ℕ, ‖v t‖ ^ p) ^ (1 / p)
    rw [hsplit]
  refine ⟨w_state, (memℓp_iff_summable_rpow hp_pos w_state).mpr hwSum, ?_, fun t ↦ ?_⟩
  · rw [hw_norm]
    refine hv_conv.2.trans_eq ?_
    rw [lpNorm_smul hp_pos, Real.norm_eq_abs, abs_of_nonneg hK, div_mul_eq_mul_div, one_mul,
      mul_div_right_comm]
    simp only [lpNorm_def, norm_norm]
  · have hFact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
    cases t with
    | zero =>
      have hz : WithLp.toLp (ENNReal.ofReal p) (stateOut 0) = 0 := by
        ext i; simp only [h0, Pi.zero_apply, PiLp.zero_apply]
      rw [hz, norm_zero]
      exact le_rfl
    | succ m => exact (norm_piLp_le_sum_abs hp1 _).trans (hconv m)

/-- Configuration for a complex diagonal Linear Recurrent Unit (LRU) with eigenvalues inside the
open unit disk (`‖lambda j‖ < 1`) and bias-free MLP readout. -/
structure LRUConfig where
  /-- Input dimension `d_in`. -/
  d_in : ℕ
  /-- Hidden complex state dimension `d_state`. -/
  d_state : ℕ
  /-- Output dimension `d_out`. -/
  d_out : ℕ
  /-- Diagonal state eigenvalues `λ_j ∈ ℂ`. -/
  lambda : Fin d_state → ℂ
  /-- Strict Schur stability condition `|λ_j| < 1` for every state coordinate `j`. -/
  hlambda : ∀ j, ‖lambda j‖ < 1
  /-- Diagonal input normalization factors `γ_j ∈ ℂ`. -/
  gammaNorm : Fin d_state → ℂ
  /-- Complex input-to-state matrix `B`. -/
  B : Matrix (Fin d_state) (Fin d_in) ℂ
  /-- Complex state-to-output matrix `C`. -/
  C : Matrix (Fin d_out) (Fin d_state) ℂ
  /-- Real feedthrough matrix `D` entering the MLP. -/
  D : Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Real linear skip-connection matrix `F`. -/
  F : Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Number of MLP layers `L_nn`. -/
  L_nn : ℕ
  /-- Layer widths of the MLP. -/
  dim_nn : Fin (L_nn + 1) → ℕ
  /-- Input width of the MLP matches `d_out`. -/
  hdim0 : dim_nn 0 = d_out
  /-- Output width of the MLP matches `d_out`. -/
  hdimL : dim_nn (Fin.last L_nn) = d_out
  /-- Bias-free MLP parameters. -/
  nn : MLPConfig L_nn dim_nn

/-- Spectral contraction radius `max_j |λ_j|` of an `LRUConfig` (`0` if `d_state = 0`). -/
noncomputable def lruRadius (cfg : LRUConfig) : ℝ :=
  if h : 0 < cfg.d_state then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j ↦ ‖cfg.lambda j‖
  else 0

/-- Nonnegativity of `lruRadius cfg`. -/
theorem lruRadius_nonneg (cfg : LRUConfig) : 0 ≤ lruRadius cfg := by
  dsimp only [lruRadius]
  split_ifs with h
  · exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j ↦ ‖cfg.lambda j‖) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Strict unit-disk bound `lruRadius cfg < 1`. -/
theorem lruRadius_lt_one (cfg : LRUConfig) : lruRadius cfg < 1 := by
  dsimp only [lruRadius]
  split_ifs with h
  · exact (Finset.sup'_lt_iff ⟨⟨0, h⟩, Finset.mem_univ _⟩).mpr fun j _ ↦ cfg.hlambda j
  · exact zero_lt_one

/-- Every eigenvalue modulus `‖cfg.lambda j‖` is bounded above by `lruRadius cfg`. -/
theorem norm_lambda_le_lruRadius (cfg : LRUConfig) (j : Fin cfg.d_state) :
    ‖cfg.lambda j‖ ≤ lruRadius cfg := by
  dsimp only [lruRadius]
  rw [dite_eq_left j.pos]
  exact Finset.le_sup' (fun i ↦ ‖cfg.lambda i‖) (Finset.mem_univ j)

/-- Hidden complex state trajectory `ξ_t` of an `LRUConfig`, evolving via `ξ_0 = 0` and
`ξ_{t+1} = diag(Λ) ξ_t + diag(Γ) B z_t`. -/
def lruState {p : ℝ} (cfg : LRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) :
    ℕ → (Fin cfg.d_state → ℂ)
  | 0 => 0
  | t + 1 =>
    Matrix.diagonal cfg.lambda *ᵥ lruState cfg z t +
      Matrix.diagonal cfg.gammaNorm *ᵥ (cfg.B *ᵥ fun k ↦ ((z t k : ℝ) : ℂ))

/-- Initial condition `lruState cfg z 0 = 0`. -/
@[simp]
theorem lruState_zero {p : ℝ} (cfg : LRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) :
    lruState cfg z 0 = 0 := rfl

/-- One-step recurrence for `lruState`. -/
@[simp]
theorem lruState_succ {p : ℝ} (cfg : LRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) (t : ℕ) :
    lruState cfg z (t + 1) =
      Matrix.diagonal cfg.lambda *ᵥ lruState cfg z t +
        Matrix.diagonal cfg.gammaNorm *ᵥ (cfg.B *ᵥ fun k ↦ ((z t k : ℝ) : ℂ)) := rfl

/-- Dimension-cast MLP readout block `ℝ^{d_out} → ℝ^{d_out}` for any `L_nn`-layer `MLPConfig`. -/
def mlpReadout {p : ℝ} {d_out L_nn : ℕ} {dim_nn : Fin (L_nn + 1) → ℕ} (σ_NN : ℝ → ℝ)
    (hdim0 : dim_nn 0 = d_out) (hdimL : dim_nn (Fin.last L_nn) = d_out)
    (nn : MLPConfig L_nn dim_nn)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin d_out ↦ ℝ)) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin d_out ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) fun i ↦
    (mlpForward σ_NN nn (WithLp.toLp (ENNReal.ofReal p) fun j ↦ v (Fin.cast hdim0 j)))
      (Fin.cast hdimL.symm i)

/-- Linear Recurrent Unit sequence operator `LRU(z)_t = NN(Re(C ξ_t) + D z_t) + F z_t`. -/
def lruOp {p : ℝ} (σ_NN : ℝ → ℝ) (cfg : LRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) (t : ℕ) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_out ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) fun i ↦
    mlpReadout σ_NN cfg.hdim0 cfg.hdimL cfg.nn
      (WithLp.toLp (ENNReal.ofReal p)
        fun j ↦ ((cfg.C *ᵥ lruState cfg z t) j).re + (cfg.D *ᵥ (z t).ofLp) j) i +
      (cfg.F *ᵥ (z t).ofLp) i

/-- Definitional equation for `lruOp`. -/
theorem lruOp_def {p : ℝ} (σ_NN : ℝ → ℝ) (cfg : LRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) :
    lruOp σ_NN cfg z = fun t ↦
      WithLp.toLp (ENNReal.ofReal p) fun i ↦
        mlpReadout σ_NN cfg.hdim0 cfg.hdimL cfg.nn
          (WithLp.toLp (ENNReal.ofReal p)
            fun j ↦ ((cfg.C *ᵥ lruState cfg z t) j).re + (cfg.D *ᵥ (z t).ofLp) j) i +
          (cfg.F *ᵥ (z t).ofLp) i := rfl

/-- Pointwise evaluation of `lruOp`. -/
@[simp, grind =]
lemma lruOp_apply {p : ℝ} (σ_NN : ℝ → ℝ) (cfg : LRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) (t : ℕ) :
    lruOp σ_NN cfg z t =
      WithLp.toLp (ENNReal.ofReal p) fun i ↦
        mlpReadout σ_NN cfg.hdim0 cfg.hdimL cfg.nn
          (WithLp.toLp (ENNReal.ofReal p)
            fun j ↦ ((cfg.C *ᵥ lruState cfg z t) j).re + (cfg.D *ᵥ (z t).ofLp) j) i +
          (cfg.F *ᵥ (z t).ofLp) i := rfl

/-- `lruState` is strictly causal. -/
theorem isStrictlyCausal_lruState {p : ℝ} (cfg : LRUConfig) :
    IsStrictlyCausal (lruState (p := p) cfg) := by
  rw [isStrictlyCausal_iff]
  intro z₁ z₂ t
  induction t with
  | zero => intro _; rfl
  | succ m ih =>
    intro hz
    rw [lruState_succ, lruState_succ,
      ih fun s hs ↦ hz s (Nat.lt_succ_of_lt hs), hz m (Nat.lt_succ_self m)]

/-- `lruState` is causal. -/
theorem isCausal_lruState {p : ℝ} (cfg : LRUConfig) :
    IsCausal (lruState (p := p) cfg) :=
  (isStrictlyCausal_lruState cfg).isCausal

/-- `lruOp σ_NN cfg` is causal. -/
theorem isCausal_lruOp {p : ℝ} (σ_NN : ℝ → ℝ) (cfg : LRUConfig) :
    IsCausal (lruOp (p := p) σ_NN cfg) := by
  rw [isCausal_iff]
  intro z₁ z₂ t hz
  simp only [lruOp_apply, isCausal_lruState cfg z₁ z₂ t hz, hz t le_rfl]

/-- When `σ_NN 0 = 0`, `lruOp σ_NN cfg 0 = 0`. -/
theorem lruOp_zero {p : ℝ} {σ_NN : ℝ → ℝ} (hσ0 : σ_NN 0 = 0) (cfg : LRUConfig) :
    lruOp (p := p) σ_NN cfg 0 = 0 := by
  have hst : ∀ t, lruState (p := p) cfg 0 t = 0 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ m ih =>
      ext j
      simp only [lruState_succ, ih, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_zero, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero]
  ext t i
  have hmlp : mlpReadout (p := p) σ_NN cfg.hdim0 cfg.hdimL cfg.nn 0 = 0 := by
    ext j
    have hz0 : (WithLp.toLp (ENNReal.ofReal p)
        fun k ↦ (0 : PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_out ↦ ℝ))
          (Fin.cast cfg.hdim0 k)) = 0 := rfl
    dsimp only [mlpReadout]
    rw [PiLp.toLp_apply, hz0, mlpForward_zero hσ0 cfg.nn]
    rfl
  have hin : (WithLp.toLp (ENNReal.ofReal p)
      fun j ↦ ((cfg.C *ᵥ lruState (p := p) cfg 0 t) j).re +
        (cfg.D *ᵥ ((0 : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) t).ofLp) j) =
      0 := by
    ext j
    simp only [hst t, Pi.zero_apply, Matrix.mulVec_zero, Complex.zero_re, WithLp.ofLp_zero,
      add_zero, PiLp.zero_apply]
  rw [lruOp_apply, hin, hmlp]
  simp only [PiLp.zero_apply, Pi.zero_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero]

/-- State-to-output entrywise `ℓ_1` gain factor `∑ i j k, ‖C_{i,j}‖ ‖γ_j‖ ‖B_{j,k}‖` of an
`LRUConfig`. -/
noncomputable def lruStateGain (cfg : LRUConfig) : ℝ :=
  ∑ i : Fin cfg.d_out, ∑ j : Fin cfg.d_state,
    ‖cfg.C i j‖ * ‖cfg.gammaNorm j‖ * (∑ k : Fin cfg.d_in, ‖cfg.B j k‖)

/-- Nonnegativity of `lruStateGain cfg`. -/
theorem lruStateGain_nonneg (cfg : LRUConfig) : 0 ≤ lruStateGain cfg :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Entrywise `ℓ_1` norm of a real `m × n` matrix. -/
noncomputable def lruDirectGain {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ k : Fin n, |M i k|

/-- Nonnegativity of `lruDirectGain M`. -/
theorem lruDirectGain_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ lruDirectGain M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Explicit finite `L^p`-gain bound for `lruOp` when `‖λ_j‖ < 1` and `σ_NN` is `L_NN`-Lipschitz. -/
noncomputable def lruGainBound (p L_NN : ℝ) (cfg : LRUConfig) : ℝ :=
  mlpGeneralLipBound p L_NN cfg.nn *
    (lruStateGain cfg / (1 - lruRadius cfg) + lruDirectGain cfg.D) +
    lruDirectGain cfg.F

/-- Nonnegativity of `lruGainBound p L_NN cfg` whenever `0 ≤ L_NN`. -/
theorem lruGainBound_nonneg (p : ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN) (cfg : LRUConfig) :
    0 ≤ lruGainBound p L_NN cfg :=
  add_nonneg
    (mul_nonneg (mlpGeneralLipBound_nonneg p hL cfg.nn)
      (add_nonneg (div_nonneg (lruStateGain_nonneg cfg) (sub_pos.mpr (lruRadius_lt_one cfg)).le)
        (lruDirectGain_nonneg cfg.D)))
    (lruDirectGain_nonneg cfg.F)

private lemma norm_piLp_realMatVec_le {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 ≤ p) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) :
    ‖WithLp.toLp (ENNReal.ofReal p) (M *ᵥ v.ofLp)‖ ≤ lruDirectGain M * ‖v‖ := by
  refine (norm_piLp_le_sum_abs hp1 _).trans ?_
  rw [lruDirectGain, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k)
    (abs_nonneg _)

private lemma hasIncrementalLpGain_affineMLPReadout {p : ℝ}
    [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    {d_in d_out L_nn : ℕ} {dim_nn : Fin (L_nn + 1) → ℕ}
    (hdim0 : dim_nn 0 = d_out) (hdimL : dim_nn (Fin.last L_nn) = d_out)
    (nn : MLPConfig L_nn dim_nn) (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    (hσ : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (D F : Matrix (Fin d_out) (Fin d_in) ℝ)
    (stateOut : (ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin d_in ↦ ℝ)) → ℕ → (Fin d_out → ℝ))
    (hstate_causal : IsCausal stateOut)
    (hstate_sub : ∀ z₁ z₂ t, stateOut z₁ t - stateOut z₂ t = stateOut (fun s ↦ z₁ s - z₂ s) t)
    {K_state_gain : ℝ} (hK_st : 0 ≤ K_state_gain)
    (hstate_bound : ∀ dz : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin d_in ↦ ℝ),
      Memℓp dz (ENNReal.ofReal p) →
        ∃ w_state : ℕ → ℝ, Memℓp w_state (ENNReal.ofReal p) ∧
          lpNorm p w_state ≤ K_state_gain * lpNorm p dz ∧
          ∀ t, ‖WithLp.toLp (ENNReal.ofReal p) (stateOut dz t)‖ ≤ w_state t) :
    HasIncrementalLpGain p
      (fun z t ↦ WithLp.toLp (ENNReal.ofReal p) fun i ↦
        mlpReadout σ_NN hdim0 hdimL nn
          (WithLp.toLp (ENNReal.ofReal p) fun j ↦ stateOut z t j + (D *ᵥ (z t).ofLp) j) i +
          (F *ᵥ (z t).ofLp) i)
      (mlpGeneralLipBound p L_NN nn * (K_state_gain + lruDirectGain D) + lruDirectGain F) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let K_NN : ℝ := mlpGeneralLipBound p L_NN nn
  have hK_NN : 0 ≤ K_NN := mlpGeneralLipBound_nonneg p hL nn
  let γ := K_NN * (K_state_gain + lruDirectGain D) + lruDirectGain F
  have hγ : 0 ≤ γ := add_nonneg
    (mul_nonneg hK_NN (add_nonneg hK_st (lruDirectGain_nonneg D))) (lruDirectGain_nonneg F)
  rw [hasIncrementalLpGain_iff]
  refine ⟨?_, hγ, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  · rw [isCausal_iff]; intro z₁ z₂ t hz; simp only [hstate_causal z₁ z₂ t hz, hz t le_rfl]
  · let dz : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin d_in ↦ ℝ) := fun t ↦ z₁ t - z₂ t
    have hdz : Memℓp dz (ENNReal.ofReal p) := hz₁.sub hz₂
    obtain ⟨w_state, hw_mem, hw_le, hstate_pt⟩ := hstate_bound dz hdz
    have hmlp_lip : ∀ u₁ u₂ : PiLp (ENNReal.ofReal p) (fun _ : Fin d_out ↦ ℝ),
        ‖mlpReadout σ_NN hdim0 hdimL nn u₁ - mlpReadout σ_NN hdim0 hdimL nn u₂‖ ≤
          K_NN * ‖u₁ - u₂‖ := by
      intro u₁ u₂
      let v₁ : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim_nn 0) ↦ ℝ) :=
        WithLp.toLp (ENNReal.ofReal p) fun j ↦ u₁ (Fin.cast hdim0 j)
      let v₂ : PiLp (ENNReal.ofReal p) (fun _ : Fin (dim_nn 0) ↦ ℝ) :=
        WithLp.toLp (ENNReal.ofReal p) fun j ↦ u₂ (Fin.cast hdim0 j)
      have hnorm_in : ‖v₁ - v₂‖ = ‖u₁ - u₂‖ := by
        rw [piLp_norm_eq_sum_ofReal hp_pos, piLp_norm_eq_sum_ofReal hp_pos]
        congr 1; exact Fintype.sum_equiv (finCongr hdim0) _ _ fun j ↦ by simp [v₁, v₂]
      have hnorm_out : ‖mlpReadout σ_NN hdim0 hdimL nn u₁ - mlpReadout σ_NN hdim0 hdimL nn u₂‖ =
          ‖mlpForward σ_NN nn v₁ - mlpForward σ_NN nn v₂‖ := by
        rw [piLp_norm_eq_sum_ofReal hp_pos, piLp_norm_eq_sum_ofReal hp_pos]
        congr 1; exact Fintype.sum_equiv (finCongr hdimL.symm) _ _ fun i ↦ by
          simp [mlpReadout, v₁, v₂]
      rw [hnorm_out, ← hnorm_in]
      exact mlpForward_lipschitz_of_one_le p σ_NN hL hσ nn v₁ v₂
    have hc2 : 0 ≤ K_NN * lruDirectGain D + lruDirectGain F :=
      add_nonneg (mul_nonneg hK_NN (lruDirectGain_nonneg D)) (lruDirectGain_nonneg F)
    obtain ⟨hbound_mem, hbound_add⟩ := lpNorm_add_const_smul_le hp1 hK_NN hc2 hw_mem hdz.norm
    have hbound_norm : lpNorm p (fun t ↦ K_NN * w_state t +
        (K_NN * lruDirectGain D + lruDirectGain F) * ‖dz t‖) ≤ γ * lpNorm p dz := by
      have hdz_eq : lpNorm p (fun t ↦ ‖dz t‖) = lpNorm p dz := by simp only [lpNorm_def, norm_norm]
      rw [hdz_eq] at hbound_add
      calc
        lpNorm p (fun t ↦ K_NN * w_state t + (K_NN * lruDirectGain D + lruDirectGain F) * ‖dz t‖)
            ≤ K_NN * lpNorm p w_state + (K_NN * lruDirectGain D + lruDirectGain F) * lpNorm p dz :=
          hbound_add
        _ ≤ K_NN * (K_state_gain * lpNorm p dz) +
              (K_NN * lruDirectGain D + lruDirectGain F) * lpNorm p dz :=
          add_le_add (mul_le_mul_of_nonneg_left hw_le hK_NN) le_rfl
        _ = γ * lpNorm p dz := by dsimp only [γ]; ring
    have hpt_out : ∀ t,
        ‖(WithLp.toLp (ENNReal.ofReal p) fun i ↦
            mlpReadout σ_NN hdim0 hdimL nn
              (WithLp.toLp (ENNReal.ofReal p) fun j ↦ stateOut z₁ t j + (D *ᵥ (z₁ t).ofLp) j) i +
              (F *ᵥ (z₁ t).ofLp) i) -
          (WithLp.toLp (ENNReal.ofReal p) fun i ↦
            mlpReadout σ_NN hdim0 hdimL nn
              (WithLp.toLp (ENNReal.ofReal p) fun j ↦ stateOut z₂ t j + (D *ᵥ (z₂ t).ofLp) j) i +
              (F *ᵥ (z₂ t).ofLp) i)‖ ≤
          K_NN * w_state t + (K_NN * lruDirectGain D + lruDirectGain F) * ‖dz t‖ := by
      intro t
      let u₁ := WithLp.toLp (ENNReal.ofReal p) fun j ↦ stateOut z₁ t j + (D *ᵥ (z₁ t).ofLp) j
      let u₂ := WithLp.toLp (ENNReal.ofReal p) fun j ↦ stateOut z₂ t j + (D *ᵥ (z₂ t).ofLp) j
      have hsplit :
          (WithLp.toLp (ENNReal.ofReal p) fun i ↦
              mlpReadout σ_NN hdim0 hdimL nn u₁ i + (F *ᵥ (z₁ t).ofLp) i) -
            (WithLp.toLp (ENNReal.ofReal p) fun i ↦
              mlpReadout σ_NN hdim0 hdimL nn u₂ i + (F *ᵥ (z₂ t).ofLp) i) =
          (mlpReadout σ_NN hdim0 hdimL nn u₁ - mlpReadout σ_NN hdim0 hdimL nn u₂) +
            WithLp.toLp (ENNReal.ofReal p) (F *ᵥ (dz t).ofLp) := by
        ext i; simp [dz, Matrix.mulVec_sub]; ring
      have hu_split : u₁ - u₂ =
          WithLp.toLp (ENNReal.ofReal p) (stateOut dz t) +
            WithLp.toLp (ENNReal.ofReal p) (D *ᵥ (dz t).ofLp) := by
        ext j
        have hst := congrFun (hstate_sub z₁ z₂ t) j
        simp only [PiLp.sub_apply, PiLp.add_apply, u₁, u₂, dz]
        rw [← hst]; simp [Matrix.mulVec_sub]; ring
      have hu_norm : ‖u₁ - u₂‖ ≤ w_state t + lruDirectGain D * ‖dz t‖ := by
        rw [hu_split]
        exact (norm_add_le _ _).trans
          (add_le_add (hstate_pt t) (norm_piLp_realMatVec_le hp1 D (dz t)))
      change ‖(WithLp.toLp (ENNReal.ofReal p) fun i ↦
          mlpReadout σ_NN hdim0 hdimL nn u₁ i + (F *ᵥ (z₁ t).ofLp) i) -
        (WithLp.toLp (ENNReal.ofReal p) fun i ↦
          mlpReadout σ_NN hdim0 hdimL nn u₂ i + (F *ᵥ (z₂ t).ofLp) i)‖ ≤ _
      rw [hsplit]
      calc
        ‖(mlpReadout σ_NN hdim0 hdimL nn u₁ - mlpReadout σ_NN hdim0 hdimL nn u₂) +
            WithLp.toLp (ENNReal.ofReal p) (F *ᵥ (dz t).ofLp)‖
            ≤ ‖mlpReadout σ_NN hdim0 hdimL nn u₁ - mlpReadout σ_NN hdim0 hdimL nn u₂‖ +
                ‖WithLp.toLp (ENNReal.ofReal p) (F *ᵥ (dz t).ofLp)‖ := norm_add_le _ _
        _ ≤ K_NN * ‖u₁ - u₂‖ + lruDirectGain F * ‖dz t‖ :=
          add_le_add (hmlp_lip u₁ u₂) (norm_piLp_realMatVec_le hp1 F (dz t))
        _ ≤ K_NN * (w_state t + lruDirectGain D * ‖dz t‖) + lruDirectGain F * ‖dz t‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hu_norm hK_NN) le_rfl
        _ = K_NN * w_state t + (K_NN * lruDirectGain D + lruDirectGain F) * ‖dz t‖ := by ring
    obtain ⟨hmem_out, hnorm_le⟩ := memℓp_and_lpNorm_le_of_dom hp_pos _ hbound_mem hpt_out
    exact ⟨hmem_out, hnorm_le.trans hbound_norm⟩

private lemma lruState_sub {p : ℝ} (cfg : LRUConfig)
    (z₁ z₂ : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) (t : ℕ) :
    lruState cfg z₁ t - lruState cfg z₂ t = lruState cfg (z₁ - z₂) t := by
  induction t with
  | zero => exact sub_zero _
  | succ m ih =>
    have hst : lruState cfg z₁ m = lruState cfg (z₁ - z₂) m + lruState cfg z₂ m :=
      eq_add_of_sub_eq ih
    ext j
    simp only [lruState_succ, hst, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_sub, Complex.ofReal_sub, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring

private lemma lruState_succ_eq_sum {p : ℝ} (cfg : LRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ))
    (m : ℕ) (j : Fin cfg.d_state) :
    lruState cfg z (m + 1) j =
      ∑ s ∈ Finset.range (m + 1),
        cfg.lambda j ^ (m - s) * cfg.gammaNorm j *
          ∑ k : Fin cfg.d_in, cfg.B j k * ((z s k : ℝ) : ℂ) := by
  induction m with
  | zero =>
    rw [lruState_succ, lruState_zero, Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_add,
      Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Finset.range_one, Finset.sum_singleton,
      tsub_self, pow_zero, one_mul]
  | succ k ih =>
    rw [lruState_succ, Pi.add_apply, Matrix.mulVec_diagonal, ih, Finset.mul_sum]
    have hsum : (∑ s ∈ Finset.range (k + 1),
        cfg.lambda j * (cfg.lambda j ^ (k - s) * cfg.gammaNorm j *
          ∑ i : Fin cfg.d_in, cfg.B j i * ((z s i : ℝ) : ℂ))) =
        ∑ s ∈ Finset.range (k + 1),
          cfg.lambda j ^ (k + 1 - s) * cfg.gammaNorm j *
            ∑ i : Fin cfg.d_in, cfg.B j i * ((z s i : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hexp : k + 1 - s = (k - s) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hsum, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
      Finset.sum_range_succ (fun s ↦ cfg.lambda j ^ (k + 1 - s) * cfg.gammaNorm j *
        ∑ k_1 : Fin cfg.d_in, cfg.B j k_1 * ((z s k_1 : ℝ) : ℂ)) (k + 1)]
    simp

/-- Every complex diagonal `LRUConfig` with `‖lambda j‖ < 1` and `L_NN`-Lipschitz `σ_NN` has
explicit finite incremental `L^p`-gain `lruGainBound p L_NN cfg` for all `1 ≤ p`. -/
theorem hasIncrementalLpGain_lruOp (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    (hσ : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : LRUConfig) :
    HasIncrementalLpGain p (lruOp (p := p) σ_NN cfg) (lruGainBound p L_NN cfg) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  let r : ℝ := lruRadius cfg
  have hstate_nn : 0 ≤ lruStateGain cfg / (1 - r) :=
    div_nonneg (lruStateGain_nonneg cfg) (sub_pos.mpr (lruRadius_lt_one cfg)).le
  have hmain := hasIncrementalLpGain_affineMLPReadout (p := p) cfg.hdim0 cfg.hdimL cfg.nn
    σ_NN hL hσ cfg.D cfg.F
    (fun z t i ↦ ((cfg.C *ᵥ lruState cfg z t) i).re)
    (by rw [isCausal_iff]; intro z₁ z₂ t hz; simp only [isCausal_lruState cfg z₁ z₂ t hz])
    (fun z₁ z₂ t ↦ by
      ext i
      have hst := lruState_sub cfg z₁ z₂ t
      simp only [Pi.sub_apply]
      change ((cfg.C *ᵥ lruState cfg z₁ t) i).re - ((cfg.C *ᵥ lruState cfg z₂ t) i).re =
        ((cfg.C *ᵥ lruState cfg (z₁ - z₂) t) i).re
      rw [← hst]; simp [Matrix.mulVec_sub])
    hstate_nn
    (fun dz hdz ↦ lpNorm_linearState_le hp1 (lruRadius_nonneg cfg) (lruRadius_lt_one cfg)
      (lruStateGain_nonneg cfg) dz hdz _ (by ext i; simp) (fun m ↦ by
        have hcoord : ∀ i : Fin cfg.d_out,
            |((cfg.C *ᵥ lruState (p := p) cfg dz (m + 1)) i).re| ≤
              ∑ j : Fin cfg.d_state,
                ‖cfg.C i j‖ * ‖lruState (p := p) cfg dz (m + 1) j‖ := fun i ↦ by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [Matrix.mulVec, dotProduct]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
        have hj_le : ∀ j : Fin cfg.d_state,
            ‖lruState (p := p) cfg dz (m + 1) j‖ ≤
              ∑ s ∈ Finset.range (m + 1),
                r ^ (m - s) * (‖cfg.gammaNorm j‖ * ∑ k : Fin cfg.d_in, ‖cfg.B j k‖) *
                  ‖dz s‖ := fun j ↦ by
          rw [lruState_succ_eq_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have hlam : ‖cfg.lambda j‖ ^ (m - s) ≤ r ^ (m - s) :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_lambda_le_lruRadius cfg j) _
          have hB : ‖∑ k : Fin cfg.d_in, cfg.B j k * ((dz s k : ℝ) : ℂ)‖ ≤
              (∑ k : Fin cfg.d_in, ‖cfg.B j k‖) * ‖dz s‖ := by
            rw [Finset.sum_mul]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (dz s) k) (norm_nonneg _)
          calc
            ‖cfg.lambda j‖ ^ (m - s) * ‖cfg.gammaNorm j‖ *
                ‖∑ k : Fin cfg.d_in, cfg.B j k * ((dz s k : ℝ) : ℂ)‖
                ≤ r ^ (m - s) * ‖cfg.gammaNorm j‖ *
                    ((∑ k : Fin cfg.d_in, ‖cfg.B j k‖) * ‖dz s‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hlam (norm_nonneg _)) hB
                (norm_nonneg _)
                (mul_nonneg (pow_nonneg (lruRadius_nonneg cfg) _) (norm_nonneg _))
            _ = r ^ (m - s) * (‖cfg.gammaNorm j‖ * ∑ k : Fin cfg.d_in, ‖cfg.B j k‖) *
                  ‖dz s‖ := by ring
        calc
          ∑ i : Fin cfg.d_out, |((cfg.C *ᵥ lruState (p := p) cfg dz (m + 1)) i).re|
              ≤ ∑ i : Fin cfg.d_out, ∑ j : Fin cfg.d_state,
                  ‖cfg.C i j‖ * ‖lruState (p := p) cfg dz (m + 1) j‖ :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
          _ ≤ ∑ i : Fin cfg.d_out, ∑ j : Fin cfg.d_state,
                ‖cfg.C i j‖ * ∑ s ∈ Finset.range (m + 1),
                  r ^ (m - s) * (‖cfg.gammaNorm j‖ * ∑ k : Fin cfg.d_in, ‖cfg.B j k‖) *
                    ‖dz s‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hj_le j) (norm_nonneg _)
          _ = ∑ s ∈ Finset.range (m + 1), r ^ (m - s) * (lruStateGain cfg * ‖dz s‖) := by
            dsimp only [lruStateGain]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_comm (t := Finset.range (m + 1))]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            refine Finset.sum_congr rfl fun k _ ↦ by ring))
  exact hmain

/-- Every complex diagonal `LRUConfig` with `‖lambda j‖ < 1` and `L_NN`-Lipschitz `σ_NN` satisfying
`σ_NN 0 = 0` has explicit finite `L^p`-gain `lruGainBound p L_NN cfg` for all `1 ≤ p`. -/
theorem hasLpGain_lruOp (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    (hσ0 : σ_NN 0 = 0) (hσ : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : LRUConfig) :
    HasLpGain p (lruOp (p := p) σ_NN cfg) (lruGainBound p L_NN cfg) :=
  (hasIncrementalLpGain_lruOp p σ_NN hL hσ cfg).hasLpGain_of_map_zero (lruOp_zero hσ0 cfg)

/-- Configuration for a real state-space Linear Recurrent Unit (LRU) whose state transition matrix
`A : Matrix (Fin d_state) (Fin d_state) ℝ` is Schur stable (`A.IsSchurStable`). -/
structure SchurLRUConfig where
  /-- Input dimension `d_in`. -/
  d_in : ℕ
  /-- Hidden state dimension `d_state`. -/
  d_state : ℕ
  /-- Output dimension `d_out`. -/
  d_out : ℕ
  /-- Schur-stable state transition matrix `A`. -/
  A : Matrix (Fin d_state) (Fin d_state) ℝ
  /-- Certificate that `A` is discrete-time Schur stable (`A ^ k → 0`). -/
  hA : A.IsSchurStable
  /-- Input-to-state matrix `B`. -/
  B : Matrix (Fin d_state) (Fin d_in) ℝ
  /-- State-to-output matrix `C`. -/
  C : Matrix (Fin d_out) (Fin d_state) ℝ
  /-- Direct feedthrough matrix `D` entering the MLP. -/
  D : Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Linear skip-connection matrix `F`. -/
  F : Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Number of MLP layers `L_nn`. -/
  L_nn : ℕ
  /-- Layer widths of the MLP. -/
  dim_nn : Fin (L_nn + 1) → ℕ
  /-- Input width of the MLP matches `d_out`. -/
  hdim0 : dim_nn 0 = d_out
  /-- Output width of the MLP matches `d_out`. -/
  hdimL : dim_nn (Fin.last L_nn) = d_out
  /-- Bias-free MLP parameters. -/
  nn : MLPConfig L_nn dim_nn

/-- Hidden state trajectory `ξ_t` of a real Schur-stable LRU
(`ξ_0 = 0`, `ξ_{t+1} = A ξ_t + B z_t`). -/
def schurLruState {p : ℝ} (cfg : SchurLRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) :
    ℕ → (Fin cfg.d_state → ℝ)
  | 0 => 0
  | t + 1 => cfg.A *ᵥ schurLruState cfg z t + cfg.B *ᵥ (z t).ofLp

/-- Initial condition `schurLruState cfg z 0 = 0`. -/
@[simp]
theorem schurLruState_zero {p : ℝ} (cfg : SchurLRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) :
    schurLruState cfg z 0 = 0 := rfl

/-- One-step recurrence for `schurLruState`. -/
@[simp]
theorem schurLruState_succ {p : ℝ} (cfg : SchurLRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) (t : ℕ) :
    schurLruState cfg z (t + 1) =
      cfg.A *ᵥ schurLruState cfg z t + cfg.B *ᵥ (z t).ofLp := rfl

/-- Real Schur-stable Linear Recurrent Unit sequence operator
`schurLruOp(z)_t = NN(C ξ_t + D z_t) + F z_t`. -/
def schurLruOp {p : ℝ} (σ_NN : ℝ → ℝ) (cfg : SchurLRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) (t : ℕ) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_out ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) fun i ↦
    mlpReadout σ_NN cfg.hdim0 cfg.hdimL cfg.nn
      (WithLp.toLp (ENNReal.ofReal p)
        fun j ↦ (cfg.C *ᵥ schurLruState cfg z t) j + (cfg.D *ᵥ (z t).ofLp) j) i +
      (cfg.F *ᵥ (z t).ofLp) i

/-- `schurLruState` is strictly causal. -/
theorem isStrictlyCausal_schurLruState {p : ℝ} (cfg : SchurLRUConfig) :
    IsStrictlyCausal (schurLruState (p := p) cfg) := by
  rw [isStrictlyCausal_iff]
  intro z₁ z₂ t
  induction t with
  | zero => intro _; rfl
  | succ m ih =>
    intro hz
    rw [schurLruState_succ, schurLruState_succ,
      ih fun s hs ↦ hz s (Nat.lt_succ_of_lt hs), hz m (Nat.lt_succ_self m)]

/-- `schurLruState` is causal. -/
theorem isCausal_schurLruState {p : ℝ} (cfg : SchurLRUConfig) :
    IsCausal (schurLruState (p := p) cfg) :=
  (isStrictlyCausal_schurLruState cfg).isCausal

/-- `schurLruOp` is causal. -/
theorem isCausal_schurLruOp {p : ℝ} (σ_NN : ℝ → ℝ) (cfg : SchurLRUConfig) :
    IsCausal (schurLruOp (p := p) σ_NN cfg) := by
  rw [isCausal_iff]
  intro z₁ z₂ t hz
  simp only [schurLruOp, isCausal_schurLruState cfg z₁ z₂ t hz, hz t le_rfl]

private lemma schurLruState_succ_eq_sum {p : ℝ} (cfg : SchurLRUConfig)
    (z : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) (m : ℕ) :
    schurLruState cfg z (m + 1) =
      ∑ s ∈ Finset.range (m + 1), (cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (z s).ofLp) := by
  induction m with
  | zero =>
    rw [schurLruState_succ, schurLruState_zero, Matrix.mulVec_zero, zero_add,
      Finset.range_one, Finset.sum_singleton, tsub_self, pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [schurLruState_succ, ih]
    have hmap : cfg.A *ᵥ ∑ s ∈ Finset.range (k + 1), (cfg.A ^ (k - s)) *ᵥ (cfg.B *ᵥ (z s).ofLp) =
        ∑ s ∈ Finset.range (k + 1), cfg.A *ᵥ ((cfg.A ^ (k - s)) *ᵥ (cfg.B *ᵥ (z s).ofLp)) :=
      map_sum (Matrix.mulVecLin cfg.A) _ (Finset.range (k + 1))
    rw [hmap,
      Finset.sum_range_succ (fun s ↦ (cfg.A ^ (k + 1 - s)) *ᵥ (cfg.B *ᵥ (z s).ofLp)) (k + 1),
      tsub_self, pow_zero, Matrix.one_mulVec]
    congr 1
    refine Finset.sum_congr (M := Fin cfg.d_state → ℝ) rfl fun s hs ↦ ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hexp : k + 1 - s = (k - s) + 1 := by omega
    rw [Matrix.mulVec_mulVec, ← pow_succ', ← hexp]

/-- Every real Schur-stable `SchurLRUConfig` admits a finite incremental `L^p`-gain for `1 ≤ p`,
proved via `Matrix.isSchurStable_iff_exists_mulVec_norm_bound` and `lpNorm_causalGeomConv_le`. -/
theorem exists_hasIncrementalLpGain_schurLruOp (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    (hσ : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : SchurLRUConfig) :
    ∃ γLRU : ℝ, HasIncrementalLpGain p (schurLruOp (p := p) σ_NN cfg) γLRU := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  obtain ⟨M, hM, r, hr, hpow⟩ :=
    (Matrix.isSchurStable_iff_exists_mulVec_norm_bound (A := cfg.A)).mp cfg.hA
  let K_state : ℝ := lruDirectGain cfg.C * (cfg.d_state : ℝ) * M * lruDirectGain cfg.B
  have hK_state : 0 ≤ K_state :=
    mul_nonneg (mul_nonneg (mul_nonneg (lruDirectGain_nonneg cfg.C) (Nat.cast_nonneg cfg.d_state))
      hM.le) (lruDirectGain_nonneg cfg.B)
  have hK_div : 0 ≤ K_state / (1 - r) := div_nonneg hK_state (sub_pos.mpr hr.2).le
  refine ⟨mlpGeneralLipBound p L_NN cfg.nn * (K_state / (1 - r) + lruDirectGain cfg.D) +
    lruDirectGain cfg.F, hasIncrementalLpGain_affineMLPReadout (p := p) cfg.hdim0 cfg.hdimL cfg.nn
    σ_NN hL hσ cfg.D cfg.F (fun z t ↦ cfg.C *ᵥ schurLruState (p := p) cfg z t)
    (by rw [isCausal_iff]; intro z₁ z₂ t hz; simp only [isCausal_schurLruState cfg z₁ z₂ t hz])
    (fun z₁ z₂ t ↦ by
      have hdz : schurLruState (p := p) cfg z₁ t - schurLruState (p := p) cfg z₂ t =
          schurLruState (p := p) cfg (fun s ↦ z₁ s - z₂ s) t := by
        induction t with
        | zero => exact sub_zero _
        | succ m ih =>
          have hst : schurLruState (p := p) cfg z₁ m =
              schurLruState (p := p) cfg (fun s ↦ z₁ s - z₂ s) m +
                schurLruState (p := p) cfg z₂ m :=
            eq_add_of_sub_eq ih
          ext j
          simp only [schurLruState_succ, hst, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
            WithLp.ofLp_sub, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          ring
      rw [← hdz, Matrix.mulVec_sub])
    hK_div
    (fun dz hdz ↦ lpNorm_linearState_le hp1 hr.1.le hr.2 hK_state dz hdz _ (by simp) (fun m ↦ by
      rw [schurLruState_succ_eq_sum]
      have hsum_j : ∑ j : Fin cfg.d_state,
          |(∑ s ∈ Finset.range (m + 1), (cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)) j| ≤
          ∑ s ∈ Finset.range (m + 1),
            r ^ (m - s) * ((cfg.d_state : ℝ) * M * lruDirectGain cfg.B * ‖dz s‖) := by
        calc
          ∑ j : Fin cfg.d_state,
              |(∑ s ∈ Finset.range (m + 1), (cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)) j|
              ≤ ∑ j : Fin cfg.d_state, ∑ s ∈ Finset.range (m + 1),
                  |((cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)) j| :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [Finset.sum_apply]; exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s ∈ Finset.range (m + 1), ∑ j : Fin cfg.d_state,
                |((cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)) j| := Finset.sum_comm
          _ ≤ ∑ s ∈ Finset.range (m + 1),
                r ^ (m - s) * ((cfg.d_state : ℝ) * M * lruDirectGain cfg.B * ‖dz s‖) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            set vec := (cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)
            have h1 : ∑ j : Fin cfg.d_state, |vec j| ≤
                (cfg.d_state : ℝ) * ‖WithLp.toLp 2 vec‖ :=
              (Finset.sum_le_sum fun j _ ↦ by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 vec) j).trans_eq
                (by simp)
            have h2 := hpow (m - s) (cfg.B *ᵥ (dz s).ofLp)
            have h3 : ‖WithLp.toLp (2 : ℝ≥0∞) (cfg.B *ᵥ (dz s).ofLp)‖ ≤
                lruDirectGain cfg.B * ‖dz s‖ := by
              have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
              rw [h2eq]
              refine (norm_piLp_le_sum_abs (by norm_num) _).trans ?_
              rw [lruDirectGain, Finset.sum_mul]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (dz s) k) (abs_nonneg _)
            calc
              ∑ j : Fin cfg.d_state, |vec j| ≤ (cfg.d_state : ℝ) * ‖WithLp.toLp 2 vec‖ := h1
              _ ≤ (cfg.d_state : ℝ) *
                    (M * r ^ (m - s) * ‖WithLp.toLp 2 (cfg.B *ᵥ (dz s).ofLp)‖) :=
                mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
              _ ≤ (cfg.d_state : ℝ) *
                    (M * r ^ (m - s) * (lruDirectGain cfg.B * ‖dz s‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
                  (mul_nonneg hM.le (pow_nonneg hr.1.le _))) (Nat.cast_nonneg _)
              _ = r ^ (m - s) *
                    ((cfg.d_state : ℝ) * M * lruDirectGain cfg.B * ‖dz s‖) := by ring
      calc
        ∑ i : Fin cfg.d_out,
            |(cfg.C *ᵥ ∑ s ∈ Finset.range (m + 1),
              (cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)) i|
            ≤ ∑ i : Fin cfg.d_out, ∑ j : Fin cfg.d_state,
                |cfg.C i j| *
                  |(∑ s ∈ Finset.range (m + 1),
                    (cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)) j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Matrix.mulVec, dotProduct]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).le)
        _ ≤ lruDirectGain cfg.C * ∑ j : Fin cfg.d_state,
              |(∑ s ∈ Finset.range (m + 1),
                (cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)) j| := by
          rw [lruDirectGain, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j' : Fin cfg.d_state ↦
              |(∑ s ∈ Finset.range (m + 1), (cfg.A ^ (m - s)) *ᵥ (cfg.B *ᵥ (dz s).ofLp)) j'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
            (abs_nonneg _)
        _ ≤ lruDirectGain cfg.C * ∑ s ∈ Finset.range (m + 1),
              r ^ (m - s) * ((cfg.d_state : ℝ) * M * lruDirectGain cfg.B * ‖dz s‖) :=
          mul_le_mul_of_nonneg_left hsum_j (lruDirectGain_nonneg cfg.C)
        _ = ∑ s ∈ Finset.range (m + 1), r ^ (m - s) * (K_state * ‖dz s‖) := by
          dsimp only [K_state]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring))⟩

/-- Every real Schur-stable `SchurLRUConfig` with `σ_NN 0 = 0` and `L_NN`-Lipschitz `σ_NN` admits a
finite `L^p`-gain for `1 ≤ p`. -/
theorem exists_hasLpGain_schurLruOp (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL : 0 ≤ L_NN)
    (hσ0 : σ_NN 0 = 0) (hσ : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : SchurLRUConfig) :
    ∃ γLRU : ℝ, HasLpGain p (schurLruOp (p := p) σ_NN cfg) γLRU := by
  obtain ⟨γLRU, hinc⟩ := exists_hasIncrementalLpGain_schurLruOp p σ_NN hL hσ cfg
  have hzero : schurLruOp (p := p) σ_NN cfg 0 = 0 := by
    have hst : ∀ t, schurLruState (p := p) cfg 0 t = 0 := fun t ↦ by
      induction t with
      | zero => rfl
      | succ m ih =>
        simp only [schurLruState_succ, ih, Matrix.mulVec_zero, Pi.zero_apply, WithLp.ofLp_zero,
          add_zero]
    ext t i
    have hmlp : mlpReadout (p := p) σ_NN cfg.hdim0 cfg.hdimL cfg.nn 0 = 0 := by
      ext j
      have hz0 : (WithLp.toLp (ENNReal.ofReal p)
          fun k ↦ (0 : PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_out ↦ ℝ))
            (Fin.cast cfg.hdim0 k)) = 0 := rfl
      dsimp only [mlpReadout]
      rw [PiLp.toLp_apply, hz0, mlpForward_zero hσ0 cfg.nn]
      rfl
    have hin : (WithLp.toLp (ENNReal.ofReal p)
        fun j ↦ (cfg.C *ᵥ schurLruState (p := p) cfg 0 t) j +
          (cfg.D *ᵥ ((0 : ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin cfg.d_in ↦ ℝ)) t).ofLp) j) =
        0 := by
      ext j
      simp only [hst t, Matrix.mulVec_zero, Pi.zero_apply, WithLp.ofLp_zero, add_zero,
        PiLp.zero_apply]
    rw [schurLruOp, hin, hmlp]
    simp only [PiLp.zero_apply, Pi.zero_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero]
  exact ⟨γLRU, hinc.hasLpGain_of_map_zero hzero⟩

/-- Every real diagonal matrix `Matrix.diagonal d` with `∀ j, |d j| < 1` is Schur stable. -/
theorem isSchurStable_diagonal_of_abs_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ j, |d j| < 1) :
    (Matrix.diagonal d).IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hpow : (fun k : ℕ ↦ (Matrix.diagonal d ^ k) i i) = fun k : ℕ ↦ (d i) ^ k := by
      ext k; simp [Matrix.diagonal_pow]
    rw [hpow, Matrix.zero_apply]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hd i)
  · have hpow : (fun k : ℕ ↦ (Matrix.diagonal d ^ k) i j) = fun _ : ℕ ↦ 0 := by
      ext k; simp [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hij]
    rw [hpow, Matrix.zero_apply]
    exact tendsto_const_nhds

end LinearRecurrentUnit

end Papers.arxiv_2512_18540
