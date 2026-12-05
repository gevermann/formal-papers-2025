module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.Phase2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Space-Time Tradeoff for Sparse Quantum State Preparation

This module proves **Theorem 1** (`thm:tradeoff`, `main.tex:159-161, 536-558`) of Luo–Li–Li
(`arXiv:2506.16964`), together with the degenerate `d = 1` companion result:

* `sparseStatePrep_d_eq_one`: any `n`-qubit `1`-sparse state (`n ≥ 1`) is prepared exactly with
  size `≤ n + 1`, depth `≤ 2`, and `m` clean ancillary qubits (for any `m : ℕ`).
* `sparseStatePrep_tradeoff` (**Theorem 1**): any `n`-qubit `d`-sparse state (`n ≥ 1`, `d ≥ 2`) is
  prepared exactly using `m ≥ 6 n` clean ancillary qubits by an elementary circuit of size
  `O(nd / log₂(m/n) + nd / log₂ d)` and depth `O((nd log₂ m) / (m log₂(m/n)) + log₂(nd))`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

/-! ### Elementary logarithm and power inequalities -/

private theorem sq_le_four_mul_two_pow : ∀ t : ℕ, t ^ 2 ≤ 4 * 2 ^ t
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | t + 4 => by
    have ih := sq_le_four_mul_two_pow (t + 3)
    have hstep : (t + 4) ^ 2 ≤ 2 * (t + 3) ^ 2 := by
      have : (t + 4) ^ 2 + (t ^ 2 + 4 * t + 2) = 2 * (t + 3) ^ 2 := by ring
      omega
    calc (t + 4) ^ 2 ≤ 2 * (t + 3) ^ 2 := hstep
      _ ≤ 2 * (4 * 2 ^ (t + 3)) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (t + 4) := by rw [pow_succ']; ring

private theorem two_pow_clog_lt_two_mul {d : ℕ} (hd : 2 ≤ d) :
    2 ^ Nat.clog 2 d < 2 * d := by
  have hpos : 0 < Nat.clog 2 d := Nat.clog_pos (by omega) (by omega)
  have hlt : 2 ^ (Nat.clog 2 d - 1) < d := by
    have h1 := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < d)
    simpa [Nat.pred_eq_sub_one] using h1
  have hpow : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
    have hsub : Nat.clog 2 d = (Nat.clog 2 d - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ']
  omega

private theorem logb_le_of_le_two_pow {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ k) :
    Real.logb 2 x ≤ (k : ℝ) := by
  calc Real.logb 2 x ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
        Real.logb_le_logb_of_le (by norm_num) hx h
    _ = (k : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem logb_lt_of_lt_two_pow {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x < (2 : ℝ) ^ k) :
    Real.logb 2 x < (k : ℝ) := by
  calc Real.logb 2 x < Real.logb 2 ((2 : ℝ) ^ k) :=
        Real.logb_lt_logb (by norm_num) hx h
    _ = (k : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem le_logb_of_two_pow_le {x : ℝ} {k : ℕ} (h : (2 : ℝ) ^ k ≤ x) :
    (k : ℝ) ≤ Real.logb 2 x := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ Real.logb 2 x := Real.logb_le_logb_of_le (by norm_num) hpos h

private theorem clog_le_logb_add_one {x : ℕ} (hx : 1 ≤ x) :
    (Nat.clog 2 x : ℝ) ≤ Real.logb 2 (x : ℝ) + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by omega) hgt
    have hlt : 2 ^ (Nat.clog 2 x - 1) < x := by
      have := Nat.pow_pred_clog_lt_self 2 hgt
      simpa [Nat.pred_eq_sub_one] using this
    have hle : ((2 : ℝ) ^ (Nat.clog 2 x - 1)) ≤ (x : ℝ) := by exact_mod_cast le_of_lt hlt
    have hlog := le_logb_of_two_pow_le hle
    have hsub : ((Nat.clog 2 x - 1 : ℕ) : ℝ) = (Nat.clog 2 x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 x), Nat.cast_one]
    linarith

private theorem clog_le_two_mul_logb {d : ℕ} (hd : 2 ≤ d) :
    (Nat.clog 2 d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) := by
  have h1 := clog_le_logb_add_one (by omega : 1 ≤ d)
  have h2 : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    have := le_logb_of_two_pow_le (x := (d : ℝ)) (k := 1) (by exact_mod_cast hd)
    simpa using this
  linarith

private theorem logb_le_self_nat {d : ℕ} (hd : 1 ≤ d) : Real.logb 2 (d : ℝ) ≤ (d : ℝ) := by
  have hpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  apply logb_le_of_le_two_pow hpos
  have : d ≤ 2 ^ d := le_of_lt Nat.lt_two_pow_self
  exact_mod_cast this

private theorem logb_two_six_gt_two : (2 : ℝ) < Real.logb 2 6 := by
  have hlt : (2 : ℝ) ^ (2 : ℕ) < 6 := by norm_num
  calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    _ < Real.logb 2 6 := Real.logb_lt_logb (by norm_num) (by norm_num) hlt

private theorem logb_four_mul {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (4 * x) = 2 + Real.logb 2 x := by
  rw [Real.logb_mul (by norm_num) (ne_of_gt hx)]
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  rw [h4]

private theorem logb_ge_two_of_ge_six {x : ℝ} (hx : 6 ≤ x) : 2 < Real.logb 2 x :=
  lt_of_lt_of_le logb_two_six_gt_two
    (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hx)

/-! ### Degenerate `d = 1` companion (`SparseState n 1`) -/

private theorem eval_notLayer_zero {n m : ℕ} (b : Fin n → Bool) :
    let L : List (Fin n) := (List.finRange n).filter (fun i => b i)
    let C : Circuit (n + m) :=
      (L.map fun i => [notGate (⟨i.val, by omega⟩ : Fin (n + m))]).flatten
    IsElementary C ∧
    circuitSize C ≤ n ∧
    circuitDepth C ≤ 1 ∧
    Circuit.eval C (ket (fun _ : Fin (n + m) => false)) = ket (padZeros (m := m) b) := by
  intro L C
  have hnd : L.Nodup := (List.nodup_finRange n).filter _
  have hel : IsElementary C := by
    rw [isElementary_flatten]
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact isElementary_notGate _
  have hsz : circuitSize C ≤ n := by
    have hgen : ∀ xs : List (Fin n),
        circuitSize (xs.map fun i => [notGate (⟨i.val, by omega⟩ : Fin (n + m))]).flatten =
          xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.flatten_cons, circuitSize_append, List.length_cons, ih,
          circuitSize_cons, circuitSize_nil]
        omega
    rw [hgen L]
    calc L.length ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  have hdp : circuitDepth C ≤ 1 := by
    apply circuitDepth_flatten_le_of_pairwise
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {i j} hne => ?_) hnd
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      rw [circuitTouches_notGate_iff] at h1 h2
      have hv := congrArg Fin.val (h1.symm.trans h2)
      exact hne (Fin.ext hv)
    · intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact circuitDepth_singleton_le _
  have hev : Circuit.eval C (ket (fun _ : Fin (n + m) => false)) = ket (padZeros (m := m) b) := by
    have hgen : ∀ xs : List (Fin n), xs.Nodup →
        Circuit.eval
            (xs.map fun i => [notGate (⟨i.val, by omega⟩ : Fin (n + m))]).flatten
            (ket (fun _ : Fin (n + m) => false)) =
          ket (fun q : Fin (n + m) =>
            if h : q.val < n then decide ((⟨q.val, h⟩ : Fin n) ∈ xs) else false) := by
      intro xs hxs
      induction xs using List.reverseRecOn with
      | nil => simp
      | append_singleton xs a ih =>
        have hnd' := (List.nodup_append.mp hxs).1
        have ha_not : a ∉ xs := fun hm =>
          (List.nodup_append.mp hxs).2.2 a hm a (by simp) rfl
        rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
          Circuit.eval_append, ih hnd', actsClassically_apply (actsClassically_notGate _)]
        congr 1; funext q
        by_cases hqa : q = ⟨a.val, by omega⟩
        · subst hqa
          have hlt : a.val < n := a.isLt
          have hfin : (⟨a.val, hlt⟩ : Fin n) = a := Fin.ext rfl
          simp [hlt, hfin, ha_not]
        · rw [Function.update_of_ne hqa]
          by_cases hq : q.val < n
          · have hne : (⟨q.val, hq⟩ : Fin n) ≠ a := by
              intro h
              have hv : q.val = a.val := congrArg Fin.val h
              exact hqa (Fin.ext hv)
            simp [hq, hne]
          · simp [hq]
    rw [hgen L hnd]
    congr 1; funext q
    by_cases hq : q.val < n
    · rw [padZeros_lt _ hq]
      simp [hq, L, List.mem_filter]
    · rw [padZeros_ge _ (by omega : n ≤ q.val)]
      simp [hq]
  exact ⟨hel, hsz, hdp, hev⟩

/-- Companion to **Theorem 1** for `1`-sparse states (`d = 1`, where `log₂ d = 0`): any `n`-qubit
`1`-sparse state (`n ≥ 1`) is prepared exactly with size `≤ n + 1`, depth `≤ 2`, and `m` clean
ancillary qubits (for any `m : ℕ`). -/
theorem sparseStatePrep_d_eq_one {n m : ℕ} (hn : 1 ≤ n) (ψ : SparseState n 1) :
    ∃ C : Circuit (n + m),
      IsElementary C ∧
      PreparesWithAncillas C ψ.toQubits ∧
      circuitSize C ≤ n + 1 ∧
      circuitDepth C ≤ 2 := by
  let θ : ℝ := Complex.arg (ψ.amp 0)
  let gPhase : Circuit (n + m) := [singleGate (gateGlobalPhase θ) ⟨0, by omega⟩]
  let L : List (Fin n) := (List.finRange n).filter (fun i => ψ.basis 0 i)
  let notLayer : Circuit (n + m) :=
    (L.map fun i => [notGate (⟨i.val, by omega⟩ : Fin (n + m))]).flatten
  let C : Circuit (n + m) := gPhase ++ notLayer
  have hnl := eval_notLayer_zero (m := m) (ψ.basis 0)
  have hnorm : ‖ψ.amp 0‖ = 1 := by
    have hsq : ‖ψ.amp 0‖ ^ 2 = 1 := by
      have := ψ.norm_sq_eq_one
      simpa using this
    nlinarith [norm_nonneg (ψ.amp 0)]
  have hexp : Complex.exp (Complex.I * ↑θ) = ψ.amp 0 := by
    have h := Complex.norm_mul_exp_arg_mul_I (ψ.amp 0)
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · exact isElementary_append.mpr ⟨isElementary_singleGate _ _, hnl.1⟩
  · rw [preparesWithAncillas_iff, SparseState.toQubits_eq_sum]
    simp only [Fin.sum_univ_one, map_smul, embedState_blockEmb_zero_ket]
    dsimp only [C, gPhase]
    rw [Circuit.eval_append, actsDiagonally_apply (actsDiagonally_gateGlobalPhase θ _),
      hexp, map_smul, hnl.2.2.2]
  · have hnl_sz : circuitSize notLayer ≤ n := hnl.2.1
    dsimp only [C, gPhase]
    rw [circuitSize_append, circuitSize_cons, circuitSize_nil]
    omega
  · have hnl_dp : circuitDepth notLayer ≤ 1 := hnl.2.2.1
    dsimp only [C, gPhase]
    have h1 := circuitDepth_append_le
      [singleGate (gateGlobalPhase θ) (⟨0, by omega⟩ : Fin (n + m))] notLayer
    have h2 := circuitDepth_singleton_le
      (singleGate (gateGlobalPhase θ) (⟨0, by omega⟩ : Fin (n + m)))
    omega

/-! ### Case 1 (`n = 1`) of Theorem 1 -/

private theorem sparseStatePrep_tradeoff_n1 {d m : ℕ}
    (hd : 2 ≤ d) (hm : 6 ≤ m) (ψ : SparseState 1 d) :
    ∃ C : Circuit (1 + m),
      IsElementary C ∧
      PreparesWithAncillas C ψ.toQubits ∧
      (circuitSize C : ℝ) ≤
        1000000 * ((1 : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (1 : ℝ)) +
          (1 : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ)) ∧
      (circuitDepth C : ℝ) ≤
        50000000 * ((1 : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ) /
            ((m : ℝ) * Real.logb 2 ((m : ℝ) / (1 : ℝ))) +
          Real.logb 2 ((1 : ℝ) * (d : ℝ))) := by
  have hd2 : d = 2 := by
    have := ψ.card_le_two_pow
    omega
  subst hd2
  have hbij : Function.Bijective ψ.basis :=
    (Fintype.bijective_iff_injective_and_card ψ.basis).mpr ⟨ψ.basis.injective, by simp⟩
  let e : Fin 2 ≃ (Fin 1 → Bool) := Equiv.ofBijective ψ.basis hbij
  let α : (Fin 1 → Bool) → ℂ := fun z => ψ.amp (e.symm z)
  have hα : ∑ z : Fin 1 → Bool, ‖α z‖ ^ 2 = 1 := by
    dsimp only [α]
    rw [Equiv.sum_comp e.symm (fun i => ‖ψ.amp i‖ ^ 2)]
    exact ψ.norm_sq_eq_one
  obtain ⟨C, hEl, hSz, hDp, hEv⟩ := generalQSP_exists (by omega : 1 ≤ 1) (by omega : 3 * 1 + 2 ≤ m)
    α hα
  have hPrep : PreparesWithAncillas C ψ.toQubits := by
    rw [preparesWithAncillas_iff, hEv, SparseState.toQubits_eq_sum, map_sum]
    simp_rw [map_smul, embedState_blockEmb_zero_ket]
    dsimp only [α]
    have hcomp := Equiv.sum_comp e.symm (fun i : Fin 2 => ψ.amp i • ket (padZeros (m := m) (e i)))
    have hEq : (fun z : Fin 1 → Bool => ψ.amp (e.symm z) • ket (padZeros (m := m) z)) =
        fun z => ψ.amp (e.symm z) • ket (padZeros (m := m) (e (e.symm z))) := by
      funext z; simp
    rw [hEq, hcomp]
    rfl
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hm_ge6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by linarith [logb_ge_two_of_ge_six hm_ge6]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  refine ⟨C, hEl, hPrep, ?_, ?_⟩
  · have hsz_r : (circuitSize C : ℝ) ≤ 440 := by exact_mod_cast hSz
    have hterm1 : 0 ≤ (1 : ℝ) * (2 : ℝ) / Real.logb 2 ((m : ℝ) / 1) := by
      rw [div_one]; positivity
    rw [Nat.cast_ofNat, hlog2]
    linarith
  · have hdiv_le : (72 * (1 : ℝ) + 48) * (2 ^ 1 : ℝ) / (m : ℝ) ≤ 40 := by
      rw [div_le_iff₀ hm_pos]; linarith
    have hdp_r : (circuitDepth C : ℝ) ≤ 290 := by
      simp only [Nat.cast_one, pow_one] at hDp hdiv_le
      linarith
    have hterm1 : 0 ≤ (1 : ℝ) * (2 : ℝ) * Real.logb 2 (m : ℝ) /
        ((m : ℝ) * Real.logb 2 ((m : ℝ) / 1)) := by
      rw [div_one]; positivity
    rw [Nat.cast_ofNat, one_mul, hlog2]
    linarith

/-! ### Case 2 (`2 ≤ n`, `6 * n ≤ m < 128 * n`) of Theorem 1 -/

private theorem small_depth_bound {n d m ℓ_n : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 6 * n ≤ m) (hm_lt : m < 128 * n)
    (hℓn_le_n : ℓ_n ≤ n) (hpow_le : 2 ^ ℓ_n ≤ 2 * d)
    (hℓn_le_2logd : (ℓ_n : ℝ) ≤ 2 * Real.logb 2 (d : ℝ)) :
    ((72 * (ℓ_n : ℝ) + 48) * (2 ^ ℓ_n : ℝ) / ((m - ℓ_n : ℕ) : ℝ) + 120 * (ℓ_n : ℝ) + 130) +
      ((33240 * (d * (Nat.clog 2 n + 1)) : ℕ) : ℝ) + ((100 * 1 + 4 : ℕ) : ℝ) ≤
      50000000 * ((n : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ) /
          ((m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ))) +
        Real.logb 2 ((n : ℝ) * (d : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn_ge6 : (6 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; exact_mod_cast hm
  have hmn_lt128 : (m : ℝ) / (n : ℝ) < (2 : ℝ) ^ (7 : ℕ) := by
    rw [div_lt_iff₀ hn_pos]
    have : (m : ℝ) < 128 * (n : ℝ) := by exact_mod_cast hm_lt
    linarith
  have hlog_mn_pos : 0 < Real.logb 2 ((m : ℝ) / (n : ℝ)) := by
    linarith [logb_ge_two_of_ge_six hmn_ge6]
  have hlog_mn_lt7 : Real.logb 2 ((m : ℝ) / (n : ℝ)) < 7 := by
    have := logb_lt_of_lt_two_pow (by positivity) hmn_lt128
    simpa using this
  have hlog_m_gt2 : (2 : ℝ) < Real.logb 2 (m : ℝ) :=
    logb_ge_two_of_ge_six (by exact_mod_cast (show 6 ≤ m by omega))
  let T1 : ℝ := (n : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ) /
    ((m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ)))
  let T2 : ℝ := Real.logb 2 ((n : ℝ) * (d : ℝ))
  have hT2_ge2 : (2 : ℝ) ≤ T2 := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) * (d : ℝ) := by
      have : 4 ≤ n * d := by nlinarith
      exact_mod_cast this
    simpa [T2] using le_logb_of_two_pow_le h4
  have hlogd_le_T2 : Real.logb 2 (d : ℝ) ≤ T2 := by
    apply Real.logb_le_logb_of_le (by norm_num) hd_pos
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hmul_lt : (m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ)) < 896 * (n : ℝ) := by
    have hm_r : (m : ℝ) < 128 * (n : ℝ) := by exact_mod_cast hm_lt
    nlinarith
  have hdlogm_le : (d : ℝ) * Real.logb 2 (m : ℝ) ≤ 896 * T1 := by
    dsimp only [T1]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hpos_dl : 0 ≤ (d : ℝ) * Real.logb 2 (m : ℝ) := by positivity
    nlinarith
  have hd_le_T1 : (d : ℝ) ≤ 448 * T1 := by nlinarith
  have hm_sub : (5 : ℝ) * (n : ℝ) ≤ ((m - ℓ_n : ℕ) : ℝ) := by
    have : 5 * n ≤ m - ℓ_n := by omega
    exact_mod_cast this
  have hm_sub_pos : (0 : ℝ) < ((m - ℓ_n : ℕ) : ℝ) := by linarith
  have hstep1_div :
      (72 * (ℓ_n : ℝ) + 48) * (2 ^ ℓ_n : ℝ) / ((m - ℓ_n : ℕ) : ℝ) ≤ 48 * (d : ℝ) := by
    rw [div_le_iff₀ hm_sub_pos]
    have h1 : 72 * (ℓ_n : ℝ) + 48 ≤ 120 * (n : ℝ) := by
      have hln_r : (ℓ_n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓn_le_n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    have h2 : (2 ^ ℓ_n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hpow_le
    nlinarith
  have hclog_n_le : (Nat.clog 2 n : ℝ) + 1 ≤ Real.logb 2 (m : ℝ) := by
    have h1 := clog_le_logb_add_one (by omega : 1 ≤ n)
    have h4n : (4 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
      have : 4 * n ≤ m := by omega
      exact_mod_cast this
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4n
    rw [logb_four_mul hn_pos] at h2
    linarith
  have hp1_le : ((33240 * (d * (Nat.clog 2 n + 1)) : ℕ) : ℝ) ≤
      33240 * ((d : ℝ) * Real.logb 2 (m : ℝ)) := by
    push_cast; nlinarith
  have hp2_le : ((100 * 1 + 4 : ℕ) : ℝ) ≤ 104 * T2 := by
    push_cast; linarith
  change _ ≤ 50000000 * (T1 + T2)
  linarith

private theorem sparseStatePrep_tradeoff_small {n d m : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 6 * n ≤ m) (hm_lt : m < 128 * n) (ψ : SparseState n d) :
    ∃ C : Circuit (n + m),
      IsElementary C ∧
      PreparesWithAncillas C ψ.toQubits ∧
      (circuitSize C : ℝ) ≤
        1000000 * ((n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) +
          (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ)) ∧
      (circuitDepth C : ℝ) ≤
        50000000 * ((n : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ) /
            ((m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ))) +
          Real.logb 2 ((n : ℝ) * (d : ℝ))) := by
  let ℓ_n := Nat.clog 2 d
  have hℓn_le_n : ℓ_n ≤ n := Nat.clog_le_of_le_pow ψ.card_le_two_pow
  have hL1 : nrUnaryLen n 1 = 2 * n := by
    rw [nrUnaryLen_of_dvd (one_dvd n)]; simp [mul_comm]
  have hm_step1 : 3 * ℓ_n + 2 ≤ m - ℓ_n := by omega
  have hm_p1 : ℓ_n + 3 * 2 ^ 0 + (if n % 1 = 0 then n / 1 else n / 1 + 1) * 2 ^ 0 +
      nrUnaryLen n 1 ≤ m := by
    rw [hL1]; simp only [Nat.mod_one, ↓reduceIte, Nat.div_one, pow_zero, mul_one]; omega
  have hm_p2 : 2 * nrUnaryLen n 1 ≤ m := by rw [hL1]; omega
  obtain ⟨C, hEl, hPrep, hSz, hDp⟩ := sparsePrepParam_exists (r := 1) (ℓ_k := 0)
    (by omega) hd (by omega) (by omega) (by simp; omega) ψ hm_step1 hm_p1 hm_p2
  simp only [Nat.mod_one, ↓reduceIte, Nat.div_one, pow_zero, mul_one, hL1] at hSz hDp
  have hpow_le : 2 ^ ℓ_n ≤ 2 * d := le_of_lt (two_pow_clog_lt_two_mul hd)
  refine ⟨C, hEl, hPrep, ?_, ?_⟩
  · -- Size bound
    have hsz_nat : circuitSize C ≤ 30682 * (n * d) := by
      have h1 : 220 * 2 ^ ℓ_n ≤ 440 * (n * d) := by
        calc 220 * 2 ^ ℓ_n ≤ 220 * (2 * d) := Nat.mul_le_mul_left _ hpow_le
          _ = 440 * d := by ring
          _ ≤ 440 * (n * d) := by nlinarith
      have h2 : 10008 * d * ℓ_n ≤ 10008 * (n * d) := by
        calc 10008 * d * ℓ_n ≤ 10008 * d * n := Nat.mul_le_mul_left _ hℓn_le_n
          _ = 10008 * (n * d) := by ring
      have h3 : 100 * (2 * n) ≤ 200 * (n * d) := by nlinarith
      have h4 : 20034 * n * d = 20034 * (n * d) := by ring
      change circuitSize C ≤ 220 * 2 ^ ℓ_n + (20034 * n * d + 10008 * d * ℓ_n) +
        100 * (2 * n) at hSz
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmn_ge6 : (6 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; exact_mod_cast hm
    have hmn_lt128 : (m : ℝ) / (n : ℝ) < (2 : ℝ) ^ (7 : ℕ) := by
      rw [div_lt_iff₀ hn_pos]
      have : (m : ℝ) < 128 * (n : ℝ) := by exact_mod_cast hm_lt
      linarith
    have hlog_mn_pos : 0 < Real.logb 2 ((m : ℝ) / (n : ℝ)) := by
      linarith [logb_ge_two_of_ge_six hmn_ge6]
    have hlog_mn_lt7 : Real.logb 2 ((m : ℝ) / (n : ℝ)) < 7 := by
      have := logb_lt_of_lt_two_pow (by positivity) hmn_lt128
      simpa using this
    have hlog_d_pos : 0 < Real.logb 2 (d : ℝ) := by
      have := le_logb_of_two_pow_le (x := (d : ℝ)) (k := 1) (by exact_mod_cast hd)
      simp only [Nat.cast_one] at this; linarith
    have hsz_r : (circuitSize C : ℝ) ≤ 30682 * ((n : ℝ) * (d : ℝ)) := by exact_mod_cast hsz_nat
    have hinv : (n : ℝ) * (d : ℝ) ≤
        7 * ((n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ hlog_mn_pos]
      nlinarith
    have hterm2_nonneg : 0 ≤ (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ) := by positivity
    linarith
  · -- Depth bound
    exact le_trans hDp (small_depth_bound hn hd hm hm_lt hℓn_le_n hpow_le (clog_le_two_mul_logb hd))

/-! ### Case 3 (`2 ≤ n`, `128 * n ≤ m`) arithmetic helpers -/

private theorem cap_mul_clog_ge {n d ℓ_n cap : ℕ} (hℓn_pos : 1 ≤ ℓ_n) (hℓn_le_n : ℓ_n ≤ n)
    (hd : 2 ≤ d) (hcap_ge : 64 * n * d / ℓ_n ≤ cap) :
    32 * n * d ≤ cap * ℓ_n := by
  have hdiv : ℓ_n * (64 * n * d / ℓ_n) + (64 * n * d) % ℓ_n = 64 * n * d :=
    Nat.div_add_mod (64 * n * d) ℓ_n
  have hmod : (64 * n * d) % ℓ_n < ℓ_n := Nat.mod_lt _ (by omega)
  have hℓn_nd : ℓ_n ≤ n * d := le_trans hℓn_le_n (Nat.le_mul_of_pos_right _ (by omega : 0 < d))
  have h64 : 64 * n * d = 64 * (n * d) := by ring
  have h32 : 32 * n * d = 32 * (n * d) := by ring
  have hcomm : ℓ_n * (64 * n * d / ℓ_n) = (64 * n * d / ℓ_n) * ℓ_n := mul_comm _ _
  have h1 : 32 * n * d ≤ (64 * n * d / ℓ_n) * ℓ_n := by omega
  exact le_trans h1 (Nat.mul_le_mul_right ℓ_n hcap_ge)

private theorem logd_le_two_log_cap_div {n d ℓ_n cap : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hpow_le : 2 ^ ℓ_n ≤ 2 * d)
    (hcap_mul : 32 * n * d ≤ cap * ℓ_n) :
    Real.logb 2 (d : ℝ) ≤ 2 * Real.logb 2 ((cap : ℝ) / (n : ℝ)) := by
  have hsq_ℓn : ℓ_n ^ 2 ≤ 8 * d := by
    calc ℓ_n ^ 2 ≤ 4 * 2 ^ ℓ_n := sq_le_four_mul_two_pow ℓ_n
      _ ≤ 4 * (2 * d) := Nat.mul_le_mul_left 4 hpow_le
      _ = 8 * d := by ring
  have hcap2 : d * n ^ 2 ≤ cap ^ 2 := by
    have h1 : (32 * n * d) ^ 2 ≤ (cap * ℓ_n) ^ 2 := Nat.pow_le_pow_left hcap_mul 2
    have h2 : (cap * ℓ_n) ^ 2 ≤ cap ^ 2 * (8 * d) := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ hsq_ℓn
    have h3 : (d * n ^ 2) * (8 * d) ≤ (32 * n * d) ^ 2 := by
      have : (32 * n * d) ^ 2 = 128 * ((d * n ^ 2) * (8 * d)) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right (le_trans h3 (le_trans h1 h2)) (by omega : 0 < 8 * d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_r : (d : ℝ) ≤ ((cap : ℝ) / (n : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hcap2
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hd_pos hle_r
  rw [Real.logb_pow] at hlog
  simpa using hlog

private theorem log_M_div_le_four_r {n M r : ℕ}
    (hn : 2 ≤ n) (hM_pos : 1 ≤ M) (hr2 : 2 ≤ r) (hr_eq : r = Nat.log 2 (M / (32 * n))) :
    Real.logb 2 ((M : ℝ) / (n : ℝ)) ≤ 4 * (r : ℝ) := by
  have hdiv_lt : M / (32 * n) < 2 ^ (r + 1) := by
    rw [hr_eq]; exact Nat.lt_pow_succ_log_self (by omega) _
  have hdm : 32 * n * (M / (32 * n)) + M % (32 * n) = M := Nat.div_add_mod M (32 * n)
  have hmod : M % (32 * n) < 32 * n := Nat.mod_lt M (by omega)
  have hstep : M < 32 * n * (M / (32 * n) + 1) := by
    have hmul : 32 * n * (M / (32 * n) + 1) = 32 * n * (M / (32 * n)) + 32 * n := by ring
    omega
  have hM_lt : M < 2 ^ (r + 6) * n := by
    calc M < 32 * n * (M / (32 * n) + 1) := hstep
      _ ≤ 32 * n * 2 ^ (r + 1) := Nat.mul_le_mul_left _ hdiv_lt
      _ = 2 ^ (r + 6) * n := by
        have : 2 ^ (r + 6) = 32 * 2 ^ (r + 1) := by
          rw [show r + 6 = (r + 1) + 5 by omega, pow_add]; norm_num; ring
        rw [this]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_r : (M : ℝ) / (n : ℝ) < (2 : ℝ) ^ (r + 6) := by
    rw [div_lt_iff₀ hn_pos]; exact_mod_cast hM_lt
  have hlog := logb_lt_of_lt_two_pow (by positivity) hdiv_r
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  push_cast at hlog
  linarith

private theorem nd_div_r_le_eight_S {n d m M cap r : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 6 * n ≤ m) (hr2 : 2 ≤ r) (hr_le_n : r ≤ n)
    (hM_eq : M = min m cap) (hd_pow : d ≤ 2 ^ n)
    (hlogMn : r < n → Real.logb 2 ((M : ℝ) / (n : ℝ)) ≤ 4 * (r : ℝ))
    (hlogcap : Real.logb 2 (d : ℝ) ≤ 2 * Real.logb 2 ((cap : ℝ) / (n : ℝ))) :
    (n : ℝ) * (d : ℝ) / (r : ℝ) ≤
      8 * ((n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) +
        (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_mn_pos : 0 < Real.logb 2 ((m : ℝ) / (n : ℝ)) := by
    have h6 : (6 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; exact_mod_cast hm
    linarith [logb_ge_two_of_ge_six h6]
  have hlog_d_pos : 0 < Real.logb 2 (d : ℝ) := by
    have := le_logb_of_two_pow_le (x := (d : ℝ)) (k := 1) (by exact_mod_cast hd)
    simp only [Nat.cast_one] at this; linarith
  have hlog_d_le_n : Real.logb 2 (d : ℝ) ≤ (n : ℝ) :=
    logb_le_of_le_two_pow hd_pos (by exact_mod_cast hd_pow)
  have ht1 : 0 ≤ (n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) := by positivity
  have ht2 : 0 ≤ (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ) := by positivity
  by_cases hrn : r = n
  · have h1 : (n : ℝ) * (d : ℝ) / (r : ℝ) = (d : ℝ) := by
      rw [hrn, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
    rw [h1]
    have h2 : (d : ℝ) ≤ (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ) := by
      rw [le_div_iff₀ hlog_d_pos]
      have := mul_le_mul_of_nonneg_left hlog_d_le_n (le_of_lt hd_pos)
      linarith
    linarith
  · have h4r := hlogMn (lt_of_le_of_ne hr_le_n hrn)
    by_cases hmcap : m ≤ cap
    · have hMm : M = m := by rw [hM_eq, min_eq_left hmcap]
      rw [hMm] at h4r
      have h1 : (n : ℝ) * (d : ℝ) / (r : ℝ) ≤
          4 * ((n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ))) := by
        rw [mul_div_assoc', div_le_div_iff₀ hr_pos hlog_mn_pos]
        have := mul_le_mul_of_nonneg_left h4r (by positivity : 0 ≤ (n : ℝ) * (d : ℝ))
        linarith
      linarith
    · have hMc : M = cap := by rw [hM_eq, min_eq_right (le_of_not_ge hmcap)]
      rw [hMc] at h4r
      have h8r : Real.logb 2 (d : ℝ) ≤ 8 * (r : ℝ) := by linarith
      have h1 : (n : ℝ) * (d : ℝ) / (r : ℝ) ≤
          8 * ((n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hr_pos hlog_d_pos]
        have := mul_le_mul_of_nonneg_left h8r (by positivity : 0 ≤ (n : ℝ) * (d : ℝ))
        linarith
      linarith

private theorem large_size_bound {n d m ℓ_n r k B L M : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 6 * n ≤ m)
    (hℓn_le_n : ℓ_n ≤ n) (hpow_le : 2 ^ ℓ_n ≤ 2 * d)
    (hr2 : 2 ≤ r) (hk_pos : 1 ≤ k) (hM_ge : 128 * n ≤ M) (hd_pow : d ≤ 2 ^ n)
    (hBr : B * r ≤ 2 * n) (hLr : L * r ≤ 4 * n * d)
    (hk_cases : d < 2 * k ∨ M * r < 64 * n * k)
    (hnd_r : (n : ℝ) * (d : ℝ) / (r : ℝ) ≤
      8 * ((n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) +
        (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ))) :
    (220 * 2 ^ ℓ_n : ℝ) + (20034 * (B : ℝ) * (d : ℝ)) +
      ((10008 * d * ℓ_n / k : ℕ) : ℝ) + (100 * (L : ℝ)) ≤
      1000000 * ((n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) +
        (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ)) := by
  let S : ℝ := (n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) +
    (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_mn_pos : 0 < Real.logb 2 ((m : ℝ) / (n : ℝ)) := by
    have h6 : (6 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; exact_mod_cast hm
    linarith [logb_ge_two_of_ge_six h6]
  have hlog_d_pos : 0 < Real.logb 2 (d : ℝ) := by
    have := le_logb_of_two_pow_le (x := (d : ℝ)) (k := 1) (by exact_mod_cast hd)
    simp only [Nat.cast_one] at this; linarith
  have hS1 : 0 ≤ (n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) := by positivity
  have hd_le_S : (d : ℝ) ≤ S := by
    have hlog_d_le_n : Real.logb 2 (d : ℝ) ≤ (n : ℝ) :=
      logb_le_of_le_two_pow hd_pos (by exact_mod_cast hd_pow)
    have h1 : (d : ℝ) ≤ (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ) := by
      rw [le_div_iff₀ hlog_d_pos]
      have := mul_le_mul_of_nonneg_left hlog_d_le_n (le_of_lt hd_pos)
      linarith
    dsimp only [S]; linarith
  have ht1 : (220 * 2 ^ ℓ_n : ℝ) ≤ 440 * S := by
    have h1 : (2 ^ ℓ_n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hpow_le
    linarith
  have ht2 : 20034 * (B : ℝ) * (d : ℝ) ≤ 320544 * S := by
    have hB_r : (B : ℝ) ≤ 2 * (n : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]; exact_mod_cast hBr
    have hmul := mul_le_mul_of_nonneg_right hB_r (by positivity : 0 ≤ 20034 * (d : ℝ))
    have hring : 2 * (n : ℝ) / (r : ℝ) * (20034 * (d : ℝ)) =
        40068 * ((n : ℝ) * (d : ℝ) / (r : ℝ)) := by ring
    change (n : ℝ) * (d : ℝ) / (r : ℝ) ≤ 8 * S at hnd_r
    linarith
  have ht3 : ((10008 * d * ℓ_n / k : ℕ) : ℝ) ≤ 40032 * S := by
    have hdiv_r : ((10008 * d * ℓ_n / k : ℕ) : ℝ) ≤ 10008 * (d : ℝ) * (ℓ_n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos_r]
      have : (10008 * d * ℓ_n / k) * k ≤ 10008 * d * ℓ_n := Nat.div_mul_le_self _ _
      exact_mod_cast this
    rcases hk_cases with hd_lt | hMr_lt
    · have hd_div_k : (d : ℝ) / (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hk_pos_r]; exact_mod_cast le_of_lt hd_lt
      have hℓn_le_S : (ℓ_n : ℝ) ≤ S := by
        have h1 : (ℓ_n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓn_le_n
        have hlog_le_d : Real.logb 2 (d : ℝ) ≤ (d : ℝ) := logb_le_self_nat (by omega)
        have h2 : (n : ℝ) ≤ (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ) := by
          rw [le_div_iff₀ hlog_d_pos]
          exact mul_le_mul_of_nonneg_left hlog_le_d (le_of_lt hn_pos)
        dsimp only [S]; linarith
      have hmul := mul_le_mul_of_nonneg_right hd_div_k (by positivity : 0 ≤ 10008 * (ℓ_n : ℝ))
      have hring : (d : ℝ) / (k : ℝ) * (10008 * (ℓ_n : ℝ)) =
          10008 * (d : ℝ) * (ℓ_n : ℝ) / (k : ℝ) := by ring
      linarith
    · have h128ℓ : 128 * ℓ_n ≤ M := le_trans (Nat.mul_le_mul_left 128 hℓn_le_n) hM_ge
      have hkey : 2 * (ℓ_n * r) ≤ n * k := by
        have h1 : 64 * (2 * (ℓ_n * r)) = (128 * ℓ_n) * r := by ring
        have h2 : (128 * ℓ_n) * r ≤ M * r := Nat.mul_le_mul_right r h128ℓ
        have h3 : 64 * n * k = 64 * (n * k) := by ring
        omega
      have hkey_r : (ℓ_n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (2 * (r : ℝ)) := by
        rw [div_le_div_iff₀ hk_pos_r (by positivity)]
        have : (2 : ℝ) * ((ℓ_n : ℝ) * (r : ℝ)) ≤ (n : ℝ) * (k : ℝ) := by exact_mod_cast hkey
        linarith
      have hmul := mul_le_mul_of_nonneg_left hkey_r (by positivity : 0 ≤ 10008 * (d : ℝ))
      have hring1 : 10008 * (d : ℝ) * ((ℓ_n : ℝ) / (k : ℝ)) =
          10008 * (d : ℝ) * (ℓ_n : ℝ) / (k : ℝ) := by ring
      have hring2 : 10008 * (d : ℝ) * ((n : ℝ) / (2 * (r : ℝ))) =
          5004 * ((n : ℝ) * (d : ℝ) / (r : ℝ)) := by ring
      change (n : ℝ) * (d : ℝ) / (r : ℝ) ≤ 8 * S at hnd_r
      linarith
  have ht4 : 100 * (L : ℝ) ≤ 3200 * S := by
    have hL_r : (L : ℝ) ≤ 4 * ((n : ℝ) * (d : ℝ) / (r : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hr_pos]
      have hLr' : L * r ≤ 4 * (n * d) := by rw [← mul_assoc]; exact hLr
      exact_mod_cast hLr'
    change (n : ℝ) * (d : ℝ) / (r : ℝ) ≤ 8 * S at hnd_r
    linarith
  change _ ≤ 1000000 * S
  linarith

private theorem large_depth_bound {n d m ℓ_n r k M cap : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 128 * n ≤ m)
    (hℓn_le_n : ℓ_n ≤ n) (hpow_le : 2 ^ ℓ_n ≤ 2 * d)
    (hℓn_le_2logd : (ℓ_n : ℝ) ≤ 2 * Real.logb 2 (d : ℝ))
    (hr_le_n : r ≤ n) (h2r_le_4d : 2 ^ r ≤ 4 * d)
    (hk_pos : 1 ≤ k) (hk_le_d : k ≤ d) (h32nk_le_Mr : 32 * n * k ≤ M * r)
    (hM_eq : M = min m cap) (hM_le_m : M ≤ m) (hcap_mul : 32 * n * d ≤ cap * ℓ_n)
    (hk_cases : d < 2 * k ∨
      (M * r < 64 * n * k ∧ Real.logb 2 ((M : ℝ) / (n : ℝ)) ≤ 4 * (r : ℝ)))
    (hlogcap : Real.logb 2 (d : ℝ) ≤ 2 * Real.logb 2 ((cap : ℝ) / (n : ℝ))) :
    ((72 * (ℓ_n : ℝ) + 48) * (2 ^ ℓ_n : ℝ) / ((m - ℓ_n : ℕ) : ℝ) + 120 * (ℓ_n : ℝ) + 130) +
      ((33240 * (d * (Nat.clog 2 (n * k) + 1)) / k : ℕ) : ℝ) + ((100 * r + 4 : ℕ) : ℝ) ≤
      50000000 * ((n : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ) /
          ((m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ))) +
        Real.logb 2 ((n : ℝ) * (d : ℝ))) := by
  let T1 : ℝ := (n : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ) /
    ((m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ)))
  let T2 : ℝ := Real.logb 2 ((n : ℝ) * (d : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_mn_pos : 0 < Real.logb 2 ((m : ℝ) / (n : ℝ)) := by
    have h6 : (6 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; exact_mod_cast (show 6 * n ≤ m by omega)
    linarith [logb_ge_two_of_ge_six h6]
  have hlog_m_ge8 : (8 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (m : ℝ) := by exact_mod_cast (show 256 ≤ m by omega)
    simpa using le_logb_of_two_pow_le h256
  have hT1_nonneg : 0 ≤ T1 := by positivity
  have hT2_ge2 : (2 : ℝ) ≤ T2 := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) * (d : ℝ) := by
      have : 4 ≤ n * d := by nlinarith
      exact_mod_cast this
    simpa [T2] using le_logb_of_two_pow_le h4
  have hlogd_le_T2 : Real.logb 2 (d : ℝ) ≤ T2 := by
    apply Real.logb_le_logb_of_le (by norm_num) hd_pos
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hℓn_le_2T2 : (ℓ_n : ℝ) ≤ 2 * T2 := by linarith
  -- Step 1 depth
  have hstep1_div :
      (72 * (ℓ_n : ℝ) + 48) * (2 ^ ℓ_n : ℝ) / ((m - ℓ_n : ℕ) : ℝ) ≤ 480 * T1 := by
    have hm_half : (m : ℝ) / 2 ≤ ((m - ℓ_n : ℕ) : ℝ) := by
      have : m ≤ 2 * (m - ℓ_n) := by omega
      have h1 : (m : ℝ) ≤ 2 * ((m - ℓ_n : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hm_sub_pos : (0 : ℝ) < ((m - ℓ_n : ℕ) : ℝ) := by linarith
    have h1 : (72 * (ℓ_n : ℝ) + 48) * (2 ^ ℓ_n : ℝ) / ((m - ℓ_n : ℕ) : ℝ) ≤
        480 * ((n : ℝ) * (d : ℝ) / (m : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hm_sub_pos hm_pos]
      have hnum : 72 * (ℓ_n : ℝ) + 48 ≤ 120 * (n : ℝ) := by
        have hln_r : (ℓ_n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓn_le_n
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      have h2pow : (2 ^ ℓ_n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hpow_le
      have hprod : (72 * (ℓ_n : ℝ) + 48) * (2 ^ ℓ_n : ℝ) ≤ (120 * (n : ℝ)) * (2 * (d : ℝ)) :=
        mul_le_mul hnum h2pow (by positivity) (by positivity)
      have hmul1 := mul_le_mul_of_nonneg_right hprod (le_of_lt hm_pos)
      have hmul2 := mul_le_mul_of_nonneg_left hm_half (by positivity : 0 ≤
        480 * ((n : ℝ) * (d : ℝ)))
      linarith
    have hlog_ratio : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) := by
      rw [one_le_div hlog_mn_pos]
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      rw [div_le_iff₀ hn_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have := mul_le_mul_of_nonneg_left hn1 (le_of_lt hm_pos)
      linarith
    have hnd_m_le_T1 : (n : ℝ) * (d : ℝ) / (m : ℝ) ≤ T1 := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ratio
        (by positivity : 0 ≤ (n : ℝ) * (d : ℝ) / (m : ℝ))
      have hring : (n : ℝ) * (d : ℝ) / (m : ℝ) *
          (Real.logb 2 (m : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ))) = T1 := by
        dsimp only [T1]; ring
      linarith
    linarith
  -- Phase 2 depth
  have hp2_tot : ((100 * r + 4 : ℕ) : ℝ) ≤ 204 * T2 := by
    have hlog : (r : ℝ) ≤ Real.logb 2 ((4 : ℝ) * (d : ℝ)) :=
      le_logb_of_two_pow_le (by exact_mod_cast h2r_le_4d)
    rw [logb_four_mul hd_pos] at hlog
    push_cast; linarith
  -- Phase 1 depth
  have hclog_nk_T2 : (Nat.clog 2 (n * k) : ℝ) + 1 ≤ 2 * T2 := by
    have hmono : Nat.clog 2 (n * k) ≤ Nat.clog 2 (n * d) :=
      Nat.clog_mono_right 2 (Nat.mul_le_mul_left n hk_le_d)
    have h1 : (Nat.clog 2 (n * k) : ℝ) ≤ (Nat.clog 2 (n * d) : ℝ) := by exact_mod_cast hmono
    have h2 := clog_le_logb_add_one (show 1 ≤ n * d by nlinarith)
    rw [Nat.cast_mul] at h2
    linarith
  have hclog_nk_m : (Nat.clog 2 (n * k) : ℝ) + 1 ≤ 3 * Real.logb 2 (m : ℝ) := by
    have hnk_le_m2 : n * k ≤ m ^ 2 := by
      have h1 : 32 * (n * k) ≤ m * m := by
        calc 32 * (n * k) = 32 * n * k := by ring
          _ ≤ M * r := h32nk_le_Mr
          _ ≤ m * m := Nat.mul_le_mul hM_le_m (le_trans hr_le_n (by omega))
      rw [sq]; omega
    have h1 := clog_le_logb_add_one (show 1 ≤ n * k by nlinarith)
    rw [Nat.cast_mul] at h1
    have h2 : Real.logb 2 ((n * k : ℕ) : ℝ) ≤ Real.logb 2 ((m : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (by nlinarith))
        (by exact_mod_cast hnk_le_m2)
    rw [Real.logb_pow] at h2
    push_cast at h2
    linarith
  have hp1_div : ((33240 * (d * (Nat.clog 2 (n * k) + 1)) / k : ℕ) : ℝ) ≤
      33240 * ((d : ℝ) * ((Nat.clog 2 (n * k) : ℝ) + 1) / (k : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hk_pos_r]
    have : (33240 * (d * (Nat.clog 2 (n * k) + 1)) / k) * k ≤
        33240 * (d * (Nat.clog 2 (n * k) + 1)) := Nat.div_mul_le_self _ _
    have hcast : (((33240 * (d * (Nat.clog 2 (n * k) + 1)) / k : ℕ) : ℝ) * (k : ℝ)) ≤
        33240 * ((d : ℝ) * ((Nat.clog 2 (n * k) : ℝ) + 1)) := by exact_mod_cast this
    linarith
  have hp1_tot : ((33240 * (d * (Nat.clog 2 (n * k) + 1)) / k : ℕ) : ℝ) ≤
      25528320 * T1 + 2127360 * T2 := by
    rcases hk_cases with hd_lt | ⟨hMr_lt, h4r⟩
    · have hd_div_k : (d : ℝ) / (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hk_pos_r]; exact_mod_cast le_of_lt hd_lt
      have hmul := mul_le_mul hd_div_k hclog_nk_T2 (by positivity) (by positivity)
      have hring : (d : ℝ) / (k : ℝ) * ((Nat.clog 2 (n * k) : ℝ) + 1) =
          (d : ℝ) * ((Nat.clog 2 (n * k) : ℝ) + 1) / (k : ℝ) := by ring
      linarith
    · by_cases hmcap : m ≤ cap
      · have hMm : M = m := by rw [hM_eq, min_eq_left hmcap]
        rw [hMm] at h4r hMr_lt
        have hkr : (m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ)) ≤ 256 * (n : ℝ) * (k : ℝ) := by
          have h1 : (m : ℝ) * (r : ℝ) ≤ 64 * (n : ℝ) * (k : ℝ) := by exact_mod_cast le_of_lt hMr_lt
          have h2 := mul_le_mul_of_nonneg_left h4r (le_of_lt hm_pos)
          linarith
        have hcore : (d : ℝ) * ((Nat.clog 2 (n * k) : ℝ) + 1) / (k : ℝ) ≤ 768 * T1 := by
          dsimp only [T1]
          rw [mul_div_assoc', div_le_div_iff₀ hk_pos_r (by positivity)]
          have h1 : (d : ℝ) * ((Nat.clog 2 (n * k) : ℝ) + 1) ≤
              3 * ((d : ℝ) * Real.logb 2 (m : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hclog_nk_m (le_of_lt hd_pos); linarith
          have h2 := mul_le_mul h1 hkr (by positivity) (by positivity)
          have hring : 3 * ((d : ℝ) * Real.logb 2 (m : ℝ)) * (256 * (n : ℝ) * (k : ℝ)) =
              768 * ((n : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ)) * (k : ℝ) := by ring
          linarith
        linarith
      · have hMc : M = cap := by rw [hM_eq, min_eq_right (le_of_not_ge hmcap)]
        rw [hMc] at h4r hMr_lt
        have hℓn_le_16r : (ℓ_n : ℝ) ≤ 16 * (r : ℝ) := by linarith
        have hd_le_32k : (d : ℝ) ≤ 32 * (k : ℝ) := by
          have h1 : (32 : ℝ) * (n : ℝ) * (d : ℝ) ≤ (cap : ℝ) * (ℓ_n : ℝ) := by
            exact_mod_cast hcap_mul
          have h2 := mul_le_mul_of_nonneg_left hℓn_le_16r (by positivity : 0 ≤ (cap : ℝ))
          have h3 : (cap : ℝ) * (r : ℝ) ≤ 64 * (n : ℝ) * (k : ℝ) := by
            exact_mod_cast le_of_lt hMr_lt
          have h4 : (32 : ℝ) * (n : ℝ) * (d : ℝ) ≤ 32 * (n : ℝ) * (32 * (k : ℝ)) := by linarith
          exact le_of_mul_le_mul_left h4 (by positivity : 0 < (32 : ℝ) * (n : ℝ))
        have hd_div_k : (d : ℝ) / (k : ℝ) ≤ 32 := by
          rw [div_le_iff₀ hk_pos_r]; exact hd_le_32k
        have hmul := mul_le_mul hd_div_k hclog_nk_T2 (by positivity) (by positivity)
        have hring : (d : ℝ) / (k : ℝ) * ((Nat.clog 2 (n * k) : ℝ) + 1) =
            (d : ℝ) * ((Nat.clog 2 (n * k) : ℝ) + 1) / (k : ℝ) := by ring
        linarith
  change _ ≤ 50000000 * (T1 + T2)
  linarith

private theorem sparseStatePrep_tradeoff_large {n d m : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : 128 * n ≤ m) (ψ : SparseState n d) :
    ∃ C : Circuit (n + m),
      IsElementary C ∧
      PreparesWithAncillas C ψ.toQubits ∧
      (circuitSize C : ℝ) ≤
        1000000 * ((n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) +
          (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ)) ∧
      (circuitDepth C : ℝ) ≤
        50000000 * ((n : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ) /
            ((m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ))) +
          Real.logb 2 ((n : ℝ) * (d : ℝ))) := by
  let ℓ_n := Nat.clog 2 d
  have hℓn_pos : 1 ≤ ℓ_n := Nat.clog_pos (by omega) (by omega)
  have hℓn_le_n : ℓ_n ≤ n := Nat.clog_le_of_le_pow ψ.card_le_two_pow
  have hpow_le : 2 ^ ℓ_n ≤ 2 * d := le_of_lt (two_pow_clog_lt_two_mul hd)
  -- Effective ancilla cap `M = min m (max (128 n) (64 n d / ℓ_n))`
  let cap := max (128 * n) (64 * n * d / ℓ_n)
  have hcap_ge : 128 * n ≤ cap := le_max_left _ _
  have hcap_le : cap ≤ 128 * n * d := by
    apply max_le
    · exact Nat.le_mul_of_pos_right _ (by omega : 0 < d)
    · calc 64 * n * d / ℓ_n ≤ 64 * n * d := Nat.div_le_self _ _
        _ ≤ 128 * n * d := by nlinarith
  have hcap_mul_ℓn : 32 * n * d ≤ cap * ℓ_n :=
    cap_mul_clog_ge hℓn_pos hℓn_le_n hd (le_max_right _ _)
  let M := min m cap
  have hM_ge : 128 * n ≤ M := le_min hm hcap_ge
  have hM_le_m : M ≤ m := min_le_left _ _
  have hM_le_cap : M ≤ cap := min_le_right _ _
  have hM_le_128nd : M ≤ 128 * n * d := le_trans hM_le_cap hcap_le
  -- Choose `r = min n ⌊log₂(M / (32 n))⌋` and `ℓ_k = min ⌊log₂ d⌋ ⌊log₂(M r / (32 n))⌋`
  let r := min n (Nat.log 2 (M / (32 * n)))
  have hM_div_ge4 : 4 ≤ M / (32 * n) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 32 * n)]; omega
  have hr_ge2 : 2 ≤ r := by
    refine le_min hn ?_
    have hlog4 := Nat.log_mono_right (b := 2) hM_div_ge4
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  have hr_le_n : r ≤ n := min_le_left _ _
  have h2r_le_div : 2 ^ r ≤ M / (32 * n) :=
    le_trans (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
      (Nat.pow_log_le_self 2 (by omega))
  have h32n2r_le_M : 32 * n * 2 ^ r ≤ M :=
    le_trans (Nat.mul_le_mul_left (32 * n) h2r_le_div) (Nat.mul_div_le M (32 * n))
  let ℓ_k := min (Nat.log 2 d) (Nat.log 2 (M * r / (32 * n)))
  let k := 2 ^ ℓ_k
  have hk_pos : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hk_le_d : k ≤ d :=
    le_trans (Nat.pow_le_pow_right (by omega) (min_le_left _ _))
      (Nat.pow_log_le_self 2 (by omega))
  have hMr_div_pos : 1 ≤ M * r / (32 * n) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 32 * n)]
    have : 128 * n * 2 ≤ M * r := Nat.mul_le_mul hM_ge hr_ge2
    omega
  have hk_le_div : k ≤ M * r / (32 * n) :=
    le_trans (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
      (Nat.pow_log_le_self 2 (by omega))
  have h32nk_le_Mr : 32 * n * k ≤ M * r :=
    le_trans (Nat.mul_le_mul_left (32 * n) hk_le_div) (Nat.mul_div_le (M * r) (32 * n))
  -- Budget checks for `sparsePrepParam_exists`
  let B := if n % r = 0 then n / r else n / r + 1
  let L := nrUnaryLen n r
  have hBr_le_2n : B * r ≤ 2 * n := by
    have hdiv_pos : 1 ≤ n / r := Nat.div_pos hr_le_n (by omega)
    have hB_le : B ≤ 2 * (n / r) := by dsimp only [B]; split_ifs <;> omega
    calc B * r ≤ 2 * (n / r) * r := Nat.mul_le_mul_right r hB_le
      _ = 2 * ((n / r) * r) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n r)
  have h32Lr_le_M : 32 * L * r ≤ M := by
    calc 32 * L * r = 32 * (L * r) := by ring
      _ ≤ 32 * (n * 2 ^ r) := Nat.mul_le_mul_left 32 (nrUnaryLen_le (by omega))
      _ = 32 * n * 2 ^ r := by ring
      _ ≤ M := h32n2r_le_M
  have h64L_le_M : 64 * L ≤ M := by
    calc 64 * L = 32 * L * 2 := by ring
      _ ≤ 32 * L * r := Nat.mul_le_mul_left _ hr_ge2
      _ ≤ M := h32Lr_le_M
  have h16Bk_le_M : 16 * (B * k) ≤ M := by
    have hmul : 16 * (B * k) * r ≤ M * r := by
      calc 16 * (B * k) * r = 16 * (B * r) * k := by ring
        _ ≤ 16 * (2 * n) * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 16 hBr_le_2n)
        _ = 32 * n * k := by ring
        _ ≤ M * r := h32nk_le_Mr
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < r)
  have h32k_le_M : 32 * k ≤ M := by
    have hmul : 32 * k * n ≤ M * n := by
      calc 32 * k * n = 32 * n * k := by ring
        _ ≤ M * r := h32nk_le_Mr
        _ ≤ M * n := Nat.mul_le_mul_left M hr_le_n
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < n)
  have hm_step1 : 3 * ℓ_n + 2 ≤ m - ℓ_n := by omega
  have hm_p1 : ℓ_n + 3 * k + B * k + L ≤ m := by
    have hℓ128 : 128 * ℓ_n ≤ M := le_trans (Nat.mul_le_mul_left 128 hℓn_le_n) hM_ge
    have : 128 * (ℓ_n + 3 * k + B * k + L) ≤ 128 * M := by omega
    omega
  have hm_p2 : 2 * L ≤ m := by omega
  obtain ⟨C, hEl, hPrep, hSz, hDp⟩ := sparsePrepParam_exists (r := r) (ℓ_k := ℓ_k)
    (by omega) hd (by omega) hr_le_n hk_le_d ψ hm_step1 hm_p1 hm_p2
  -- Key dichotomy facts
  have hlogMn_le_4r : r < n → Real.logb 2 ((M : ℝ) / (n : ℝ)) ≤ 4 * (r : ℝ) := fun hr_lt => by
    have hr_eq : r = Nat.log 2 (M / (32 * n)) := by
      rcases min_choice n (Nat.log 2 (M / (32 * n))) with h1 | h2
      · omega
      · exact h2
    exact log_M_div_le_four_r hn (by omega) hr_ge2 hr_eq
  have hlogcap := logd_le_two_log_cap_div hn hd hpow_le hcap_mul_ℓn
  have hnd_r := nd_div_r_le_eight_S hn hd (by omega) hr_ge2 hr_le_n rfl ψ.card_le_two_pow
    hlogMn_le_4r hlogcap
  have hk_cases_full : d < 2 * k ∨
      (M * r < 64 * n * k ∧ Real.logb 2 ((M : ℝ) / (n : ℝ)) ≤ 4 * (r : ℝ)) := by
    by_cases hkd : ℓ_k = Nat.log 2 d
    · left
      dsimp only [k]; rw [hkd, ← pow_succ']
      exact Nat.lt_pow_succ_log_self (by omega) d
    · right
      have hr_lt : r < n := by
        apply lt_of_le_of_ne hr_le_n
        intro hrn
        have h2n : 32 * n * 2 ^ n ≤ M := hrn ▸ h32n2r_le_M
        have hd_le_div : d ≤ M * r / (32 * n) := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 32 * n)]
          calc d * (32 * n) = 32 * n * d := by ring
            _ ≤ 32 * n * 2 ^ n := Nat.mul_le_mul_left _ ψ.card_le_two_pow
            _ ≤ M := h2n
            _ ≤ M * r := Nat.le_mul_of_pos_right M (by omega)
        exact hkd (min_eq_left (Nat.log_mono_right hd_le_div))
      have hℓk_eq : ℓ_k = Nat.log 2 (M * r / (32 * n)) := by
        rcases min_choice (Nat.log 2 d) (Nat.log 2 (M * r / (32 * n))) with h1 | h2
        · exact absurd h1 hkd
        · exact h2
      have hdiv_lt : M * r / (32 * n) < 2 * k := by
        dsimp only [k]
        have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (M * r / (32 * n))
        rw [← hℓk_eq, pow_succ'] at this
        exact this
      have hdm := Nat.div_add_mod (M * r) (32 * n)
      have hmod := Nat.mod_lt (M * r) (by omega : 0 < 32 * n)
      have hMr_lt : M * r < 64 * n * k := by
        have hmul : 32 * n * (M * r / (32 * n) + 1) = 32 * n * (M * r / (32 * n)) + 32 * n := by
          ring
        calc M * r < 32 * n * (M * r / (32 * n) + 1) := by omega
          _ ≤ 32 * n * (2 * k) := Nat.mul_le_mul_left _ hdiv_lt
          _ = 64 * n * k := by ring
      exact ⟨hMr_lt, hlogMn_le_4r hr_lt⟩
  have h2r_le_4d : 2 ^ r ≤ 4 * d := by
    have h1 : 32 * n * 2 ^ r ≤ 32 * n * (4 * d) := by
      have : 32 * n * (4 * d) = 128 * n * d := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < 32 * n)
  have hLr : L * r ≤ 4 * n * d := by
    have h1 : 32 * (L * r) ≤ 32 * (4 * n * d) := by
      have h2 : 32 * (L * r) = 32 * L * r := by ring
      have h3 : 32 * (4 * n * d) = 128 * n * d := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < 32)
  refine ⟨C, hEl, hPrep, ?_, ?_⟩
  · have hsz_cast : (circuitSize C : ℝ) ≤ (220 * 2 ^ ℓ_n : ℝ) +
        (20034 * (B : ℝ) * (d : ℝ)) + ((10008 * d * ℓ_n / k : ℕ) : ℝ) + (100 * (L : ℝ)) := by
      have h1 : circuitSize C ≤ 220 * 2 ^ ℓ_n + 20034 * B * d +
          10008 * d * ℓ_n / k + 100 * L := by
        change circuitSize C ≤ 220 * 2 ^ ℓ_n + (20034 * B * d + 10008 * d * ℓ_n / k) +
          100 * L at hSz
        omega
      exact_mod_cast h1
    exact le_trans hsz_cast
      (large_size_bound hn hd (by omega) hℓn_le_n hpow_le hr_ge2 hk_pos hM_ge ψ.card_le_two_pow
        hBr_le_2n hLr (hk_cases_full.imp id And.left) hnd_r)
  · exact le_trans hDp
      (large_depth_bound hn hd hm hℓn_le_n hpow_le (clog_le_two_mul_logb hd) hr_le_n
        h2r_le_4d hk_pos hk_le_d h32nk_le_Mr rfl hM_le_m hcap_mul_ℓn hk_cases_full hlogcap)

/-! ### Main Theorem (`thm:tradeoff`, `main.tex:159-161, 536-558`) -/

/-- **Theorem 1** (`thm:tradeoff`, `main.tex:159-161, 536-558`): any `n`-qubit `d`-sparse quantum
state (`n ≥ 1`, `d ≥ 2`) can be prepared exactly by an elementary quantum circuit using `m ≥ 6 n`
clean ancillary qubits with circuit size `O(nd / log₂(m/n) + nd / log₂ d)` and circuit depth
`O((nd log₂ m) / (m log₂(m/n)) + log₂(nd))`. -/
theorem sparseStatePrep_tradeoff {n d m : ℕ}
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hm : 6 * n ≤ m) (ψ : SparseState n d) :
    ∃ C : Circuit (n + m),
      IsElementary C ∧
      PreparesWithAncillas C ψ.toQubits ∧
      (circuitSize C : ℝ) ≤
        1000000 * ((n : ℝ) * (d : ℝ) / Real.logb 2 ((m : ℝ) / (n : ℝ)) +
          (n : ℝ) * (d : ℝ) / Real.logb 2 (d : ℝ)) ∧
      (circuitDepth C : ℝ) ≤
        50000000 * ((n : ℝ) * (d : ℝ) * Real.logb 2 (m : ℝ) /
            ((m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ))) +
          Real.logb 2 ((n : ℝ) * (d : ℝ))) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa only [Nat.cast_one] using sparseStatePrep_tradeoff_n1 hd (by omega) ψ
  · by_cases hm128 : m < 128 * n
    · exact sparseStatePrep_tradeoff_small (by omega) hd hm hm128 ψ
    · exact sparseStatePrep_tradeoff_large (by omega) hd (by omega) ψ

end Papers.arxiv_2506_16964
