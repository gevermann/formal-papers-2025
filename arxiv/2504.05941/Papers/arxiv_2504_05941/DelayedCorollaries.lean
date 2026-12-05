module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Self-sustained oscillations in discrete-time relay feedback systems",
   arXiv:2504.05941, https://arxiv.org/abs/2504.05941. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_05941/README.md.
-/

public import Papers.arxiv_2504_05941.DelayedOscillations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Data.Fin.Basic

/-!
# Delayed Oscillation Corollaries: Subharmonic Multiplicity and Convex Period Bounds

This module formalizes the two main corollaries of `thm_bound_max_osc` from Section 5.3 of Kang
Tong, Christian Grussler, and Michelle S. Chong, *Self-sustained oscillations in discrete-time
relay feedback systems* (`arXiv:2504.05941`):

* `twoBlockSign_half_eq` and `cor_max_per_to_other` (`\label{cor:max_per_to_other}`,
  `main.tex:346-352`): whenever `1 ≤ P_d`, `IsMonoDecImpulse g₀`, `0 < g₀ 0`, and there exists a
  unimodal delayed self-oscillation of period `2 * P_d`, every period `P > 0` satisfying
  `(2 * n + 1) * P = 2 * P_d` is even and admits a unimodal delayed self-oscillation with
  square-wave relay pattern `[1_{P/2}, -1_{P/2}]`.
* `cor_max_per_to_other_without_unimodal_counterexample`: explicit counterexample showing why
  `cor_max_per_to_other` requires `IsUnimodalOscillationPattern`
  on the period-`2 * P_d` self-oscillation.
* `cor_convex_bound` (`\label{cor:convex_bound}`, `main.tex:509-515`): sharper upper bound
  `P ≤ 4 * P_d + 2` when `1 < P_d` and `g₀` satisfies `IsConvexImpulse`.

## Source correspondence

* `main.tex`:
  - Corollary `cor:max_per_to_other` (`main.tex:346-352`, proof `main.tex:801-834`) ->
    `cor_max_per_to_other`
  - Corollary `cor:convex_bound` (`main.tex:509-515`, proof `main.tex:837-887`) ->
    `cor_convex_bound`

## Formalization Notes

* `cor_max_per_to_other_without_unimodal_counterexample` shows that Corollary `cor:max_per_to_other`
  (`main.tex:346-352`) omits `ass:osci_constr_1` (`IsUnimodalOscillationPattern`) on the given
  period-`2 * P_d` self-oscillation (invoked via `thm:bound_max_osc` at `main.tex:802`); the
  repaired statement `cor_max_per_to_other` carries `IsUnimodalOscillationPattern (2 * P_d) u₀`
  inside `hex`. In addition, `main.tex:866, 879, 885` contain minor sign/ceiling typos in
  intermediate inequalities; `cor_convex_bound` holds as stated.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_05941

private lemma periodic_add_mul {x : ℤ → ℝ} {P : ℕ} (hx : Function.Periodic x (P : ℤ))
    (t m : ℤ) : x (t + m * (P : ℤ)) = x t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : t + (k + 1) * (P : ℤ) = (t + k * (P : ℤ)) + (P : ℤ) := by ring
    rw [heq, hx]
    exact ih
  | pred k ih =>
    have hstep := hx (t + (-k - 1) * (P : ℤ))
    have heq : t + (-k - 1) * (P : ℤ) + (P : ℤ) = t + (-k) * (P : ℤ) := by ring
    rw [heq] at hstep
    exact hstep.symm.trans ih

/-! ### 1. Corollary `cor_max_per_to_other`: Coexistence of Subharmonic Square Waves -/

section SubharmonicMultiplicity

/-- Matching lemma equating `twoBlockSign (P / 2) (P / 2)` (cast via `P / 2 + P / 2 = P`) with
the piecewise sign indicator `fun i : Fin P ↦ if i.1 < P / 2 then 1 else -1`. -/
theorem twoBlockSign_half_eq {P : ℕ} (hsum : P / 2 + P / 2 = P) (i : Fin P) :
    twoBlockSign (P / 2) (P / 2) (Fin.cast hsum.symm i) = if i.1 < P / 2 then 1 else -1 := by
  simp [twoBlockSign_apply]

/-- Corollary `\label{cor:max_per_to_other}` (`main.tex:346-352`): if `1 ≤ P_d`,
`IsMonoDecImpulse g₀`, `0 < g₀ 0`, and there exists a unimodal delayed self-oscillation of period
`2 * P_d`, then for every `n P : ℕ` with `0 < P` and `(2 * n + 1) * P = 2 * P_d`, `P` is even
and there exists a unimodal delayed self-oscillation `u` of period `P` with square-wave relay
sign pattern `[1_{P/2}, -1_{P/2}]`. -/
theorem cor_max_per_to_other {P_d : ℕ} (hPd : 1 ≤ P_d) {g₀ : ℤ → ℝ}
    (hg₀ : IsMonoDecImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hex : ∃ u₀ : ℤ → ℝ, IsDelayedSelfOscillation (2 * P_d) P_d g₀ u₀ ∧
      IsUnimodalOscillationPattern (2 * P_d) u₀)
    {n P : ℕ} (hP : 0 < P) (hdiv : (2 * n + 1) * P = 2 * P_d) :
    Even P ∧ ∃ u : ℤ → ℝ, IsDelayedSelfOscillation P P_d g₀ u ∧
      IsUnimodalOscillationPattern P u ∧
      ∀ i : Fin P, relay (truncation P u i) = if i.1 < P / 2 then 1 else -1 := by
  have hP_mod2 : P % 2 = 0 := by
    have hmod := congrArg (· % 2) hdiv
    rw [Nat.mul_mod, show (2 * n + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod,
      Nat.mul_mod_right] at hmod
    exact hmod
  have hP_even : Even P := Nat.even_iff.mpr hP_mod2
  let h := P / 2
  have hh_sum : h + h = P := by dsimp [h]; omega
  have hh : 0 < h := by dsimp [h]; omega
  have hPd_mul : P_d = (2 * n + 1) * h := by
    have h1 : 2 * P_d = 2 * ((2 * n + 1) * h) := by
      calc 2 * P_d = (2 * n + 1) * P := hdiv.symm
        _ = (2 * n + 1) * (2 * h) := by rw [show P = 2 * h by omega]
        _ = 2 * ((2 * n + 1) * h) := by ring
    omega
  have hPd_mod : P_d % (h + h) = h := by
    rw [show P_d = h + n * (h + h) by rw [hPd_mul]; ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  let N := P_d + P_d
  have hN : 0 < N := by omega
  have : NeZero N := ⟨hN.ne'⟩
  have hN_mul : N = (2 * n + 1) * (h + h) := by dsimp [N]; rw [hPd_mul]; ring
  let sP := periodicExt (by omega : 0 < h + h) (twoBlockSign h h)
  let sN := periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)
  have hsN_pos : 0 < conv g₀ sN 0 := (thm_bound_max_osc_two_mul_iff hPd hg₀ hg₀0).mp hex
  have hsP_perN : Function.Periodic sP (N : ℤ) := fun t ↦ by
    rw [show t + (N : ℤ) = t + (2 * n + 1 : ℤ) * ((h + h : ℕ) : ℤ) by rw [hN_mul]; push_cast; ring]
    exact periodic_add_mul (periodic_periodicExt (by omega : 0 < h + h) (twoBlockSign h h)) t _
  have hsN_perN : Function.Periodic sN (N : ℤ) :=
    periodic_periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)
  have hconvP := conv_eq_sum_periodicSum hg₀.memℓp hN hsP_perN 0
  have hconvN := conv_eq_sum_periodicSum hg₀.memℓp hN hsN_perN 0
  have hgbarN_neg : ∀ k : Fin N,
      periodicSum g₀ N (0 - (k.1 : ℤ)) = periodicSum g₀ N ((-k : Fin N).1 : ℤ) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq; simp
    · have hk_neg : (-k : Fin N).1 = N - k.1 := by
        rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := k.2; omega)]
      have heq : 0 - (k.1 : ℤ) = ((-k : Fin N).1 : ℤ) + (-1 : ℤ) * (N : ℤ) := by
        rw [hk_neg]; have hkN := k.2; omega
      rw [heq]
      exact periodic_add_mul (periodic_periodicSum g₀ N) ((-k : Fin N).1 : ℤ) (-1)
  let wP : Fin N → ℝ := fun k ↦ sP ((-k : Fin N).1 : ℤ)
  let wN : Fin N → ℝ := fun k ↦ sN ((-k : Fin N).1 : ℤ)
  let gbarN : Fin N → ℝ := fun k ↦ periodicSum g₀ N (k.1 : ℤ)
  have hdiff_conv : conv g₀ sP 0 - conv g₀ sN 0 = ∑ k : Fin N, (wP k - wN k) * gbarN k := by
    have heqP : conv g₀ sP 0 = ∑ k : Fin N, wP k * gbarN k := by
      rw [hconvP]
      refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ (fun k ↦ wP k * gbarN k) fun k ↦ ?_
      dsimp [wP, gbarN]
      simp only [Equiv.neg_apply, neg_neg, hgbarN_neg k]
    have heqN : conv g₀ sN 0 = ∑ k : Fin N, wN k * gbarN k := by
      rw [hconvN]
      refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ (fun k ↦ wN k * gbarN k) fun k ↦ ?_
      dsimp [wN, gbarN]
      simp only [Equiv.neg_apply, neg_neg, hgbarN_neg k]
    rw [heqP, heqN, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_wN : ∑ k : Fin N, wN k = 0 := by
    rw [Fintype.sum_equiv (Equiv.neg (Fin N)) wN (fun j ↦ sN (j : ℤ)) (fun _ ↦ rfl)]
    have htr : ∑ j : Fin N, sN (j : ℤ) = ∑ j : Fin (P_d + P_d), twoBlockSign P_d P_d j :=
      Finset.sum_congr rfl fun j _ ↦ by
        simpa [truncation_apply, sN] using
          congrFun (truncation_periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)) j
    rw [htr, Fin.sum_univ_add]
    have h1 : ∑ j : Fin P_d, twoBlockSign P_d P_d (Fin.castAdd P_d j) = (P_d : ℝ) := by
      trans ∑ _j : Fin P_d, (1 : ℝ)
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [twoBlockSign_apply, j.2]
      · simp
    have h2 : ∑ j : Fin P_d, twoBlockSign P_d P_d (Fin.natAdd P_d j) = -(P_d : ℝ) := by
      trans ∑ _j : Fin P_d, (-1 : ℝ)
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [twoBlockSign_apply]
      · simp
    rw [h1, h2, add_neg_cancel]
  have hsum_wP : ∑ k : Fin N, wP k = 0 := by
    rw [Fintype.sum_equiv (Equiv.neg (Fin N)) wP (fun j ↦ sP (j : ℤ)) (fun _ ↦ rfl),
      Fin.sum_univ_eq_sum_range (fun j ↦ sP (j : ℤ)) N, hN_mul]
    have hper_sP := periodic_periodicExt (by omega : 0 < h + h) (twoBlockSign h h)
    have hsum_one : ∑ j ∈ Finset.range (h + h), sP (j : ℤ) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ sP (j : ℤ)) (h + h)]
      have htr : ∑ j : Fin (h + h), sP (j : ℤ) = ∑ j : Fin (h + h), twoBlockSign h h j :=
        Finset.sum_congr rfl fun j _ ↦ by
          simpa [truncation_apply, sP] using
            congrFun (truncation_periodicExt (by omega : 0 < h + h) (twoBlockSign h h)) j
      rw [htr, Fin.sum_univ_add]
      have h1 : ∑ j : Fin h, twoBlockSign h h (Fin.castAdd h j) = (h : ℝ) := by
        trans ∑ _j : Fin h, (1 : ℝ)
        · exact Finset.sum_congr rfl fun j _ ↦ by simp [twoBlockSign_apply, j.2]
        · simp
      have h2 : ∑ j : Fin h, twoBlockSign h h (Fin.natAdd h j) = -(h : ℝ) := by
        trans ∑ _j : Fin h, (-1 : ℝ)
        · exact Finset.sum_congr rfl fun j _ ↦ by simp [twoBlockSign_apply]
        · simp
      rw [h1, h2, add_neg_cancel]
    have hind : ∀ m : ℕ, ∑ j ∈ Finset.range (m * (h + h)), sP (j : ℤ) = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
        have hshift : ∑ j ∈ Finset.range (h + h), sP ((m * (h + h) + j : ℕ) : ℤ) =
            ∑ j ∈ Finset.range (h + h), sP (j : ℤ) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [show ((m * (h + h) + j : ℕ) : ℤ) = (j : ℤ) + (m : ℤ) * ((h + h : ℕ) : ℤ)
              by push_cast; ring]
            exact periodic_add_mul hper_sP (j : ℤ) (m : ℤ)
        rw [hshift, hsum_one]
    exact hind (2 * n + 1)
  have hwP_bounds : ∀ k : Fin N, -1 ≤ wP k ∧ wP k ≤ 1 := fun k ↦ by
    dsimp [wP, sP]
    have hP0 : ((h + h : ℕ) : ℤ) ≠ 0 := by omega
    have hPz : (0 : ℤ) < ((h + h : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < h + h)
    have hlt := (Int.toNat_lt (Int.emod_nonneg _ hP0)).mpr
      (Int.emod_lt_of_pos ((-k : Fin N).1 : ℤ) hPz)
    rw [periodicExt_apply (by omega : 0 < h + h) _ _ hlt, twoBlockSign_apply]
    split_ifs <;> norm_num
  have hantiN : StrictAnti (truncation N (periodicSum g₀ N)) :=
    hg₀.strictAnti_periodicSum_of_zero_lt hg₀0 hN
  let mid : Fin N := ⟨P_d, by dsimp [N]; omega⟩
  have hterm_ge : ∀ k : Fin N, (wP k - wN k) * gbarN mid ≤ (wP k - wN k) * gbarN k := fun k ↦ by
    have hwN_val : ∀ j : Fin N, wN j = if j = 0 then 1 else if j.1 ≤ P_d then -1 else 1 := by
      intro j
      dsimp [wN, sN]
      have hN0 : (N : ℤ) ≠ 0 := by omega
      have hNz : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
      have hlt_N : (((-j : Fin N).1 : ℤ) % (N : ℤ)).toNat < N :=
        (Int.toNat_lt (Int.emod_nonneg _ hN0)).mpr (Int.emod_lt_of_pos ((-j : Fin N).1 : ℤ) hNz)
      rw [periodicExt_apply hN _ _ hlt_N]
      have htoNat : (((-j : Fin N).1 : ℤ) % (N : ℤ)).toNat = (-j : Fin N).1 := by
        have h0 : (0 : ℤ) ≤ ((-j : Fin N).1 : ℤ) := Int.natCast_nonneg _
        have h1 : ((-j : Fin N).1 : ℤ) < (N : ℤ) := by exact_mod_cast (-j : Fin N).2
        rw [Int.emod_eq_of_lt h0 h1, Int.toNat_natCast]
      have hfin : (⟨(((-j : Fin N).1 : ℤ) % (N : ℤ)).toNat, hlt_N⟩ : Fin N) = -j := Fin.ext htoNat
      rw [hfin, twoBlockSign_apply]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [(by omega : 0 < P_d)]
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)
        have hneg_val : (-j : Fin N).1 = N - j.1 := by
          rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := j.2; omega)]
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hj0, hneg_val]
        rcases le_or_gt j.1 P_d with hj_le | hj_gt
        · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hj_le hnot]
          have hnot : ¬ N - j.1 < P_d := by dsimp [N]; omega
          rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot]
        · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hj_gt)]
          have hlt : N - j.1 < P_d := by have := j.2; dsimp [N] at this ⊢; omega
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
    rcases le_or_gt k.1 P_d with hk_le | hk_gt
    · have hd_nn : 0 ≤ wP k - wN k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [hwN_val 0, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
          have hwP0 : wP 0 = 1 := by
            dsimp [wP, sP]
            have h0 : ((-0 : Fin N).1 : ℤ) = 0 := by simp
            have hlt0 : ((0 : ℤ) % ((h + h : ℕ) : ℤ)).toNat < h + h := by simp; omega
            rw [h0, periodicExt_apply (by omega : 0 < h + h) _ _ hlt0, twoBlockSign_apply]
            simp [hh]
          linarith
        · rw [hwN_val k, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk0,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hk_le hnot]
          linarith [(hwP_bounds k).1]
      have hgbar_ge : gbarN mid ≤ gbarN k := by
        have h1 := hantiN.antitone (show k ≤ mid from hk_le)
        simpa [gbarN, truncation_apply] using h1
      exact mul_le_mul_of_nonneg_left hgbar_ge hd_nn
    · have hd_np : wP k - wN k ≤ 0 := by
        have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0] at hk_gt; simp at hk_gt
        rw [hwN_val k, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk0,
          ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hk_gt)]
        linarith [(hwP_bounds k).2]
      have hgbar_le : gbarN k ≤ gbarN mid := by
        have h1 := hantiN.antitone (show mid ≤ k from hk_gt.le)
        simpa [gbarN, truncation_apply] using h1
      exact mul_le_mul_of_nonpos_left hgbar_le hd_np
  have hdiff_nn : 0 ≤ conv g₀ sP 0 - conv g₀ sN 0 := by
    rw [hdiff_conv]
    have hzero : ∑ k : Fin N, (wP k - wN k) * gbarN mid = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum_wP, hsum_wN, sub_self, zero_mul]
    rw [← hzero]
    exact Finset.sum_le_sum fun k _ ↦ hterm_ge k
  have hsP_pos : 0 < conv g₀ sP 0 := by linarith
  obtain ⟨hdel, huni, hrel⟩ := delayed_twoBlockSign_witness hh hPd_mod hg₀ hg₀0 hsP_pos
  refine ⟨hP_even, _, by rw [← hh_sum]; exact hdel, by rw [← hh_sum]; exact huni, fun i ↦ ?_⟩
  have hi := congrFun hrel (Fin.cast hh_sum.symm i)
  simpa [relayVec_apply, truncation_apply, twoBlockSign_apply] using hi

/-- Counterexample showing `cor_max_per_to_other` requires `IsUnimodalOscillationPattern` at period
`2 * P_d` (`main.tex:347`): for `P_d = 3` and `g₀(t) = 0.9^t`, the period-`2` square wave is
`6`-periodic (`= 2 * P_d`) and satisfies `IsDelayedSelfOscillation 6 3 g₀ u₀`, yet at `n = 0, P = 6`
no delayed self-oscillation has sign pattern `[1, 1, 1, -1, -1, -1]`. -/
theorem cor_max_per_to_other_without_unimodal_counterexample :
    let g₀ := geomImpulse (9 / 10)
    IsMonoDecImpulse g₀ ∧ 0 < g₀ 0 ∧
      (∃ u₀ : ℤ → ℝ, IsDelayedSelfOscillation (2 * 3) 3 g₀ u₀) ∧
      ¬ ∃ u : ℤ → ℝ, IsDelayedSelfOscillation 6 3 g₀ u ∧
        ∀ i : Fin 6, relay (truncation 6 u i) = if i.1 < 6 / 2 then 1 else -1 := by
  let g₀ := geomImpulse (9 / 10)
  have hg₀ : IsMonoDecImpulse g₀ := geomImpulse_isMonoDecImpulse (by norm_num) (by norm_num)
  have hg₀0 : 0 < g₀ 0 := by
    have h0 : g₀ 0 = 1 := by simpa [g₀] using geomImpulse_nat (9 / 10) 0
    linarith
  let s₁ := periodicExt (by norm_num : 0 < 1 + 1) (twoBlockSign 1 1)
  have hs₁_pos : 0 < conv g₀ s₁ 0 := by
    rw [conv_eq_sum_periodicSum hg₀.memℓp (by norm_num : 0 < 2)
      (periodic_periodicExt (by norm_num) _) 0, Fin.sum_univ_two]
    have hs := congrFun (truncation_periodicExt (by norm_num : 0 < 2) (twoBlockSign 1 1))
    have h0 := hs 0; have h1 := hs 1
    simp only [truncation_apply, twoBlockSign_apply] at h0 h1
    norm_num at h0 h1
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.cast_zero, Nat.cast_one,
      sub_zero]
    have hp2_step := periodic_add_mul (periodic_periodicSum g₀ 2) 1 (-1)
    simp only [Nat.cast_ofNat] at hp2_step
    rw [h0, h1, one_mul, neg_one_mul, show (0 : ℤ) - 1 = 1 + (-1 : ℤ) * 2 by ring, hp2_step]
    have hlt := hg₀.strictAnti_periodicSum_of_zero_lt hg₀0 (by norm_num : 0 < 2)
      (by decide : (0 : Fin 2) < 1)
    simpa [truncation_apply] using sub_pos.mpr hlt
  obtain ⟨hdel₂, _, hrel₂⟩ :=
    delayed_twoBlockSign_witness (h := 1) (P_d := 3) (by norm_num) (by norm_num) hg₀ hg₀0 hs₁_pos
  simp only [Nat.cast_ofNat] at hdel₂ hrel₂
  let u₀ : ℤ → ℝ := fun t ↦ -conv g₀ s₁ (t - 3)
  have hu₀_del6 : IsDelayedSelfOscillation (2 * 3) 3 g₀ u₀ := by
    have hper6 : Function.Periodic u₀ ((2 * 3 : ℕ) : ℤ) := fun t ↦ by
      rw [show t + ((2 * 3 : ℕ) : ℤ) = t + 3 * (2 : ℤ) by norm_num]
      exact periodic_add_mul hdel₂.periodic t 3
    have hu0_pos : 0 < u₀ 0 := by
      have h := congrFun hrel₂ 0
      simp only [relayVec_apply, truncation_apply, twoBlockSign_apply] at h
      exact relay_pos_iff.mp (h ▸ by norm_num)
    have hu1_neg : u₀ 1 < 0 := by
      have h := congrFun hrel₂ 1
      simp only [relayVec_apply, truncation_apply, twoBlockSign_apply] at h
      exact relay_neg_iff.mp (h ▸ by norm_num)
    have hu2_pos : 0 < u₀ 2 := by
      have hp := hdel₂.periodic 0
      simp only [zero_add, Nat.cast_add, Nat.cast_one] at hp
      norm_num at hp
      change 0 < -conv g₀ s₁ (2 - 3)
      rw [show (2 : ℤ) - 3 = -1 by ring, hp]
      exact hu0_pos
    have hd_pos : 0 < Matrix.cyclicForwardDiff (truncation (2 * 3) u₀) 1 := by
      rw [Matrix.cyclicForwardDiff_apply, show finRotate (2 * 3) 1 = 2 by decide]
      simp only [truncation_apply, Fin.coe_ofNat_eq_mod,
        Nat.mod_eq_of_lt (by omega : 2 < 6), Nat.one_mod, Nat.cast_one, Nat.cast_ofNat]
      linarith
    have hd_neg : Matrix.cyclicForwardDiff (truncation (2 * 3) u₀) 0 < 0 := by
      rw [Matrix.cyclicForwardDiff_apply, show finRotate (2 * 3) 0 = 1 by decide]
      simp only [truncation_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod,
        Nat.cast_zero, Nat.cast_one]
      linarith
    rw [isDelayedSelfOscillation_def]
    refine ⟨by omega, hper6, hdel₂.fixed_point, ?_⟩
    exact (Matrix.two_le_cyclicWeakSignChanges_iff _).mpr
      ⟨1, 0, 1, by simpa using sign_eq_one_iff.mpr hd_pos,
        by simpa using sign_eq_neg_one_iff.mpr hd_neg⟩
  refine ⟨hg₀, hg₀0, ⟨u₀, hu₀_del6⟩, ?_⟩
  rintro ⟨u, hu_del, hpat⟩
  let s₃ := periodicExt (by norm_num : 0 < 6) (twoBlockSign 3 3)
  have hs₃_eq : ∀ t : ℤ, relay (u t) = s₃ t := fun t ↦ by
    have hr_per : Function.Periodic (fun r ↦ relay (u r)) ((6 : ℕ) : ℤ) :=
      fun r ↦ congrArg relay (hu_del.periodic r)
    rw [periodic_eq_mod hr_per t,
      show s₃ t = s₃ (t % ((6 : ℕ) : ℤ)) from
        periodic_eq_mod (periodic_periodicExt (by norm_num : 0 < 6) _) t]
    have hnn := Int.emod_nonneg t (by norm_num : ((6 : ℕ) : ℤ) ≠ 0)
    let i : Fin 6 :=
      ⟨(t % ((6 : ℕ) : ℤ)).toNat,
        (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos t (by norm_num))⟩
    have hi_eq : t % ((6 : ℕ) : ℤ) = (i : ℤ) := (Int.toNat_of_nonneg hnn).symm
    rw [hi_eq]
    have h1 := hpat i
    have h2 := congrFun (truncation_periodicExt (by norm_num : 0 < 6) (twoBlockSign 3 3)) i
    simp only [truncation_apply, twoBlockSign_apply] at h1 h2
    change relay (u (i : ℤ)) = periodicExt (by norm_num : 0 < 6) (twoBlockSign 3 3) (i : ℤ)
    exact h1.trans h2.symm
  have hu3_neg : u 3 < 0 := by
    have h := hpat ⟨3, by omega⟩; simp only [truncation_apply] at h
    exact relay_neg_iff.mp (h ▸ by norm_num)
  have hconv_pos : 0 < conv g₀ s₃ 0 := by
    have hfp := hu_del.fixed_point 3
    rw [show (fun r : ℤ ↦ relay (u r)) = s₃ from funext hs₃_eq] at hfp
    simp only [Nat.cast_ofNat, sub_self] at hfp
    linarith
  have hconv_eq : conv g₀ s₃ 0 =
      (periodicSum g₀ 6 0 + periodicSum g₀ 6 5 + periodicSum g₀ 6 4) -
        (periodicSum g₀ 6 3 + periodicSum g₀ 6 2 + periodicSum g₀ 6 1) := by
    rw [conv_eq_sum_periodicSum hg₀.memℓp (by norm_num : 0 < 6)
      (periodic_periodicExt (by norm_num : 0 < 6) (twoBlockSign 3 3)) 0, Fin.sum_univ_six]
    have hs := congrFun (truncation_periodicExt (by norm_num : 0 < 6) (twoBlockSign 3 3))
    have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2
    have hs3 := hs 3; have hs4 := hs 4; have hs5 := hs 5
    simp only [truncation_apply, twoBlockSign_apply] at hs0 hs1 hs2 hs3 hs4 hs5
    norm_num at hs0 hs1 hs2 hs3 hs4 hs5
    have hsh : ∀ a b : ℤ, (0 : ℤ) - a = b + (-1 : ℤ) * 6 →
        periodicSum g₀ 6 ((0 : ℤ) - a) = periodicSum g₀ 6 b := fun a b heq ↦ by
      have hp6 := periodic_periodicSum g₀ 6
      simp only [Nat.cast_ofNat] at hp6
      rw [heq]; exact periodic_add_mul hp6 b (-1)
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod,
      Nat.mod_eq_of_lt (by omega : 2 < 6), Nat.mod_eq_of_lt (by omega : 3 < 6),
      Nat.mod_eq_of_lt (by omega : 4 < 6), Nat.mod_eq_of_lt (by omega : 5 < 6),
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hsh 1 5 (by norm_num), hsh 2 4 (by norm_num),
      hsh 3 3 (by norm_num), hsh 4 2 (by norm_num), hsh 5 1 (by norm_num)]
    ring
  have hs6 := fun (r : ℕ) ↦ summable_periodicSum hg₀.memℓp (by norm_num : 0 < 6) (r : ℤ)
  have h0 := hs6 0; have h5 := hs6 5; have h4 := hs6 4
  have h3 := hs6 3; have h2 := hs6 2; have h1 := hs6 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h5 h4 h3 h2 h1
  have hsumL := (h0.add h5).add h4
  have hsumR := (h3.add h2).add h1
  have hlt_sum : (∑' m : ℤ, (g₀ (0 + m * 6) + g₀ (5 + m * 6) + g₀ (4 + m * 6))) <
      ∑' m : ℤ, (g₀ (3 + m * 6) + g₀ (2 + m * 6) + g₀ (1 + m * 6)) := by
    refine hsumL.tsum_lt_tsum (i := (0 : ℤ)) (fun m ↦ ?_) ?_ hsumR
    · rcases lt_or_ge m 0 with hm | hm
      · dsimp only [g₀]
        rw [geomImpulse_of_neg (by omega), geomImpulse_of_neg (by omega),
          geomImpulse_of_neg (by omega), geomImpulse_of_neg (by omega),
          geomImpulse_of_neg (by omega), geomImpulse_of_neg (by omega)]
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
        have hf (a : ℕ) :
            g₀ ((a : ℤ) + (k : ℤ) * 6) = (9 / 10 : ℝ) ^ a * (9 / 10 : ℝ) ^ (6 * k) := by
          dsimp only [g₀]
          rw [show ((a : ℤ) + (k : ℤ) * 6) = ((a + 6 * k : ℕ) : ℤ) by push_cast; ring,
            geomImpulse_nat, pow_add]
        have hf0 := hf 0; have hf5 := hf 5; have hf4 := hf 4
        have hf3 := hf 3; have hf2 := hf 2; have hf1 := hf 1
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hf0 hf5 hf4 hf3 hf2 hf1
        rw [hf0, hf5, hf4, hf3, hf2, hf1]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9 / 10) (6 * k)]
    · have hg : ∀ a : ℕ, g₀ (a : ℤ) = (9 / 10 : ℝ) ^ a := fun a ↦ geomImpulse_nat _ a
      have hg0' := hg 0; have hg5 := hg 5; have hg4 := hg 4
      have hg3 := hg 3; have hg2 := hg 2; have hg1 := hg 1
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hg0' hg5 hg4 hg3 hg2 hg1
      simp only [zero_mul, add_zero]
      rw [hg0', hg5, hg4, hg3, hg2, hg1]
      norm_num
  have hL_eq : periodicSum g₀ 6 0 + periodicSum g₀ 6 5 + periodicSum g₀ 6 4 =
      ∑' m : ℤ, (g₀ (0 + m * 6) + g₀ (5 + m * 6) + g₀ (4 + m * 6)) := by
    simp only [periodicSum_def, Nat.cast_ofNat]
    rw [← h0.tsum_add h5, ← (h0.add h5).tsum_add h4]
  have hR_eq : periodicSum g₀ 6 3 + periodicSum g₀ 6 2 + periodicSum g₀ 6 1 =
      ∑' m : ℤ, (g₀ (3 + m * 6) + g₀ (2 + m * 6) + g₀ (1 + m * 6)) := by
    simp only [periodicSum_def, Nat.cast_ofNat]
    rw [← h3.tsum_add h2, ← (h3.add h2).tsum_add h1]
  linarith

end SubharmonicMultiplicity

/-! ### 2. Corollary `cor_convex_bound`: Sharper Upper Bound for Convex Impulses -/

section ConvexBound

private lemma circulant_fourBlockSign_convex_pos {p z₁ z₂ : ℕ}
    (hp5 : 5 ≤ p) (hz1 : z₁ ≤ 1) (hz2 : z₂ ≤ 1)
    {gbar : Fin (p + z₁ + p + z₂) → ℝ} (hanti : StrictAnti gbar)
    (hquad : ∀ {i a b j : ℕ} (_hia : i ≤ a) (_hab : a ≤ b) (_hbj : b ≤ j)
      (_hj : j < p + z₁ + p + z₂), i + j = a + b →
      gbar ⟨a, by omega⟩ + gbar ⟨b, by omega⟩ ≤ gbar ⟨i, by omega⟩ + gbar ⟨j, by omega⟩) :
    0 < (Matrix.circulant (fourBlockSign p z₁ p z₂) *ᵥ gbar) ⟨p / 2, by omega⟩ := by
  let P := p + z₁ + p + z₂
  let m := p / 2
  let k := p - m - 1
  have hP : 0 < P := by dsimp [P]; omega
  let m₀ : Fin P := ⟨m, by dsimp [P, m]; omega⟩
  let idx : ℕ → Fin P := fun x ↦ ⟨x % P, Nat.mod_lt x hP⟩
  have hidx : ∀ {x : ℕ} (hx : x < P), idx x = ⟨x, hx⟩ := fun hx ↦ Fin.ext (Nat.mod_eq_of_lt hx)
  rw [circulant_fourBlockSign_mulVec_apply]
  have hpos_sum_eq : (∑ j : Fin p, gbar (m₀ - ⟨j.1, by omega⟩)) =
      ∑ j ∈ Finset.range p, gbar (m₀ - idx j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ gbar (m₀ - idx j)) p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    exact (hidx (by have := j.2; dsimp [P]; omega)).symm
  have hneg_sum_eq : (∑ j : Fin p, gbar (m₀ - ⟨p + z₁ + j.1, by omega⟩)) =
      ∑ j ∈ Finset.range p, gbar (m₀ - idx (p + z₁ + j)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ gbar (m₀ - idx (p + z₁ + j))) p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    exact (hidx (by have := j.2; dsimp [P]; omega)).symm
  have hpos_split : (∑ j : Fin p, gbar (m₀ - ⟨j.1, by omega⟩)) =
      (∑ r ∈ Finset.range k, gbar (idx r)) +
        (∑ t ∈ Finset.Ico k (m + 1), gbar (idx t)) +
        ∑ r ∈ Finset.range k, gbar (idx (P - 1 - r)) := by
    rw [hpos_sum_eq, show p = (m + 1) + k by dsimp [k, m]; omega, Finset.sum_range_add]
    have hleft : ∑ j ∈ Finset.range (m + 1), gbar (m₀ - idx j) =
        ∑ i ∈ Finset.range (m + 1), gbar (idx i) := by
      have hcongr : ∑ j ∈ Finset.range (m + 1), gbar (m₀ - idx j) =
          ∑ j ∈ Finset.range (m + 1), gbar (idx (m + 1 - 1 - j)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          congr 1; ext
          have hle : (idx j).1 ≤ m₀.1 := by
            dsimp [idx, m₀]; rw [Nat.mod_eq_of_lt (by dsimp [P, m]; omega)]; omega
          rw [Fin.coe_sub_iff_le.mpr hle]
          dsimp [idx, m₀]
          rw [Nat.mod_eq_of_lt (by dsimp [P, m]; omega),
            Nat.mod_eq_of_lt (by dsimp [P, m]; omega)]
      rw [hcongr]
      exact Finset.sum_range_reflect (fun i ↦ gbar (idx i)) (m + 1)
    have hright : ∑ r ∈ Finset.range k, gbar (m₀ - idx (m + 1 + r)) =
        ∑ r ∈ Finset.range k, gbar (idx (P - 1 - r)) :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hr' := Finset.mem_range.mp hr
        congr 1; ext
        have hlt : m₀.1 < (idx (m + 1 + r)).1 := by
          dsimp [idx, m₀]; rw [Nat.mod_eq_of_lt (by dsimp [P, k, m] at hr' ⊢; omega)]; omega
        rw [Fin.coe_sub_iff_lt.mpr hlt]
        dsimp [idx, m₀]
        rw [Nat.mod_eq_of_lt (by dsimp [P, k, m] at hr' ⊢; omega),
          Nat.mod_eq_of_lt (by dsimp [P]; omega)]
        dsimp [P, m] at hr' ⊢; omega
    rw [hleft, hright, ← Finset.sum_range_add_sum_Ico _ (by dsimp [k, m]; omega : k ≤ m + 1)]
  have hneg_split : (∑ j : Fin p, gbar (m₀ - ⟨p + z₁ + j.1, by omega⟩)) =
      (∑ r ∈ Finset.range k, gbar (idx (m + z₂ + 1 + r))) +
        (∑ t ∈ Finset.Ico k (m + 1), gbar (idx (m + z₂ + 1 + t))) +
        ∑ r ∈ Finset.range k, gbar (idx (m + z₂ + p - r)) := by
    rw [hneg_sum_eq]
    have hrefl : ∑ j ∈ Finset.range p, gbar (m₀ - idx (p + z₁ + j)) =
        ∑ s ∈ Finset.range p, gbar (idx (m + z₂ + 1 + s)) := by
      have hcongr : ∑ j ∈ Finset.range p, gbar (m₀ - idx (p + z₁ + j)) =
          ∑ j ∈ Finset.range p, gbar (idx (m + z₂ + 1 + (p - 1 - j))) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          congr 1; ext
          have hlt : m₀.1 < (idx (p + z₁ + j)).1 := by
            dsimp [idx, m₀]; rw [Nat.mod_eq_of_lt (by dsimp [P]; omega)]; dsimp [m]; omega
          rw [Fin.coe_sub_iff_lt.mpr hlt]
          dsimp [idx, m₀]
          rw [Nat.mod_eq_of_lt (by dsimp [P]; omega),
            Nat.mod_eq_of_lt (by dsimp [P, m]; omega)]
          dsimp [P, m]; omega
      rw [hcongr]
      exact Finset.sum_range_reflect (fun s ↦ gbar (idx (m + z₂ + 1 + s))) p
    rw [hrefl, ← Finset.sum_range_add_sum_Ico _ (by dsimp [m]; omega : m + 1 ≤ p),
      ← Finset.sum_range_add_sum_Ico _ (by dsimp [k, m]; omega : k ≤ m + 1)]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : p - (m + 1) = k := by dsimp [k]; omega
    rw [hlen]
    have hcongr : ∑ x ∈ Finset.range k, gbar (idx (m + z₂ + 1 + (m + 1 + x))) =
        ∑ r ∈ Finset.range k, gbar (idx (m + z₂ + p - (k - 1 - r))) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hx' := Finset.mem_range.mp hx
        congr 2; dsimp [k, m] at hx' ⊢; omega
    rw [hcongr]
    exact Finset.sum_range_reflect (fun r ↦ gbar (idx (m + z₂ + p - r))) k
  rw [hpos_split, hneg_split]
  have hpiece1 : 0 ≤ ∑ r ∈ Finset.range k,
      ((gbar (idx r) + gbar (idx (P - 1 - r))) -
        (gbar (idx (m + z₂ + 1 + r)) + gbar (idx (m + z₂ + p - r)))) := by
    refine Finset.sum_nonneg fun r hr ↦ sub_nonneg.mpr ?_
    have hr_lt := Finset.mem_range.mp hr
    let i := r
    let a := m + z₂ + 1 + r
    let b := m + z₂ + p - r
    let j := P - 1 - r
    let a' := i + j - b
    have hi_P : i < P := by dsimp [i, P, m, k] at hr_lt ⊢; omega
    have ha_P : a < P := by dsimp [a, P, m, k] at hr_lt ⊢; omega
    have hb_P : b < P := by dsimp [b, P, m, k] at hr_lt ⊢; omega
    have hj_P : j < P := by dsimp [j, P] at hr_lt ⊢; omega
    have hi_a' : i ≤ a' := by dsimp [i, a', j, b, P, m, k] at hr_lt ⊢; omega
    have ha'_a : a' ≤ a := by dsimp [a', i, j, b, a, P, m, k] at hr_lt ⊢; omega
    have ha_b : a ≤ b := by dsimp [a, b, m, k] at hr_lt ⊢; omega
    have ha'_b : a' ≤ b := ha'_a.trans ha_b
    have hb_j : b ≤ j := by dsimp [b, j, P, m, k] at hr_lt ⊢; omega
    have hsum_eq : i + j = a' + b := by dsimp [a', i, j, b, P, m, k] at hr_lt ⊢; omega
    have ha'_P : a' < P := lt_of_le_of_lt ha'_a ha_P
    rw [hidx hi_P, hidx hj_P, hidx ha_P, hidx hb_P]
    have hq := hquad hi_a' ha'_b hb_j hj_P hsum_eq
    have hmono : gbar ⟨a, ha_P⟩ ≤ gbar ⟨a', ha'_P⟩ :=
      hanti.antitone (show (⟨a', ha'_P⟩ : Fin P) ≤ ⟨a, ha_P⟩ from ha'_a)
    linarith
  have hpiece2 : 0 < ∑ t ∈ Finset.Ico k (m + 1),
      (gbar (idx t) - gbar (idx (m + z₂ + 1 + t))) := by
    refine Finset.sum_pos (fun t ht ↦ ?_)
      ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, by dsimp [k, m]; omega⟩⟩
    have ht' := Finset.mem_Ico.mp ht
    have ht_P : t < P := by dsimp [P, m] at ht' ⊢; omega
    have hnt_P : m + z₂ + 1 + t < P := by dsimp [P, m] at ht' ⊢; omega
    rw [hidx ht_P, hidx hnt_P]
    refine sub_pos.mpr (hanti ?_)
    change t < m + z₂ + 1 + t
    omega
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hpiece1
  rw [Finset.sum_sub_distrib] at hpiece2
  linarith

/-- Corollary `\label{cor:convex_bound}` (`main.tex:509-515`): if `1 < P_d`, `IsConvexImpulse g₀`,
`0 < g₀ 0`, and `P_d ≤ P`, then any unimodal delayed self-oscillation of period `P` satisfies
`2 * P_d ≤ P ≤ 4 * P_d + 2`. -/
theorem cor_convex_bound {P P_d : ℕ} (hPd : 1 < P_d) {g₀ u : ℤ → ℝ}
    (hg₀ : IsConvexImpulse g₀) (hg₀0 : 0 < g₀ 0)
    (hu_del : IsDelayedSelfOscillation P P_d g₀ u)
    (hu_uni : IsUnimodalOscillationPattern P u) (hPdP : P_d ≤ P) :
    2 * P_d ≤ P ∧ P ≤ 4 * P_d + 2 := by
  have hlow : 2 * P_d ≤ P :=
    (thm_bound_max_osc (by omega) hg₀.isMonoDecImpulse hg₀0 hu_del hu_uni hPdP).1
  refine ⟨hlow, ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨k, p, z₁, z₂, hsum, hp, hz1, hz2, hu_del', _, hsign⟩ :=
    exists_fourBlockSign_of_isDelayedSelfOscillation hg₀.isMonoDecImpulse hu_del hu_uni
  subst hsum
  have hsign' : relayVec (truncation (p + z₁ + p + z₂) (fun t ↦ u (t + (k.1 : ℤ)))) =
      fourBlockSign p z₁ p z₂ := by ext i; exact congrFun hsign i
  have hp5 : 5 ≤ p := by omega
  let m := p / 2
  have hm_Pd : m + P_d < p := by dsimp [m]; omega
  have hu_pos : 0 < (fun t ↦ u (t + (k.1 : ℤ))) ((m + P_d : ℕ) : ℤ) := by
    refine delayed_fourBlock_pos_of_lt hu_del' hsign' ?_
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hm_Pd
  have hu_neg : (fun t ↦ u (t + (k.1 : ℤ))) ((m + P_d : ℕ) : ℤ) < 0 := by
    have hev := delayed_fourBlock_eval hg₀.isMonoDecImpulse hu_del' hsign' ⟨m, by omega⟩
    dsimp only at hev ⊢
    rw [hev, neg_lt_zero]
    have hP : 0 < p + z₁ + p + z₂ := by omega
    have hanti : StrictAnti (truncation (p + z₁ + p + z₂) (periodicSum g₀ (p + z₁ + p + z₂))) :=
      hg₀.isMonoDecImpulse.strictAnti_periodicSum_of_zero_lt hg₀0 hP
    have hquad : ∀ {i a b j : ℕ} (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j)
        (hjP : j < p + z₁ + p + z₂), i + j = a + b →
        truncation (p + z₁ + p + z₂) (periodicSum g₀ (p + z₁ + p + z₂)) ⟨a, by omega⟩ +
          truncation (p + z₁ + p + z₂) (periodicSum g₀ (p + z₁ + p + z₂)) ⟨b, by omega⟩ ≤
        truncation (p + z₁ + p + z₂) (periodicSum g₀ (p + z₁ + p + z₂)) ⟨i, by omega⟩ +
          truncation (p + z₁ + p + z₂) (periodicSum g₀ (p + z₁ + p + z₂)) ⟨j, by omega⟩ :=
      fun hia hab hbj hjP hsum_ij ↦ by
        simp only [truncation_apply]
        exact hg₀.periodicSum_quad_ineq hg₀0 hP hia hab hbj hjP hsum_ij
    exact circulant_fourBlockSign_convex_pos hp5 hz1 hz2 hanti hquad
  exact not_lt_of_gt hu_pos hu_neg

end ConvexBound

end Papers.arxiv_2504_05941
