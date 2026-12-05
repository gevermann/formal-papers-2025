module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05853.SchurShiftAndSFraction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Outer Shift Identities, Asymptotic Growth Helpers, and Iterated J-Fraction Algorithm

This module lifts the one-step Schur reductions (`OneDimSchurStep`) and normal-index transitions
(`SchurShiftAndSFraction`) to outer-step shift identities for continued fractions and resolvent
matrices, polynomial nonvanishing lemmas under inverse-power asymptotics, and the full iterated
J-fraction Schur algorithm (`\label{14p.int.th_ind}`) of `arXiv:2501.05853v1`, Section 1.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `jFraction_succ_eq_step`, `resolventMatrix_even_succ_shift`,
  `resolventMatrix_odd_succ_shift`, `evenSFraction_succ_eq_step`, `oddSFraction_succ_eq_step`:
  outer-step shift identities for `jFraction`, `evenSFraction`, `oddSFraction`, and
  `resolventMatrix`.
* `tendsto_norm_sum_pow_add_ne_zero`, `tendsto_zero_of_hasInvPowerAsymptotic`,
  `eventually_aeval_hankelOrthoPoly_add_ne_zero`,
  `eventually_w_mul_sFracAtomM_add_ne_zero_of_isLittleO_w`,
  `eventually_w_mul_sFracAtomM_add_ne_zero_of_isBigO_one`,
  `eventually_sFracAtomL_add_ne_zero_of_littleO`, `inv_sFracAtomL_add_isBigO_one`:
  asymptotic denominator nonvanishing and boundedness helpers for continued-fraction recursion.
* `jFractionStepSeqBy`, `jAtomAOf`, `jAtomBOf`,
  `hasInvPowerAsymptotic_iterated_jFraction_spec`,
  `hasInvPowerAsymptotic_iterated_jFraction_iff`, `jFraction_stepSpecs_of_normalIndices`:
  iterated J-fraction algorithm (`\label{14p.int.th_ind}`).

## Source correspondence

* `\label{14p.int.th_ind}` (iterated) — `jFractionStepSeqBy`, `jAtomAOf`, `jAtomBOf`,
  `hasInvPowerAsymptotic_iterated_jFraction_iff`, `jFraction_stepSpecs_of_normalIndices`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix Polynomial
open scoped OnePoint Topology

/-! ### 1. Outer-Step Shift Identities for Continued Fractions and Resolvent Matrices -/

section ShiftIdentities

/-- Outer-step peeling identity for `jFraction`: peeling the first step `(a 0, b 0)` leaves
`jFraction` of the shifted atom sequences `(a (· + 1), b (· + 1))`. -/
theorem jFraction_succ_eq_step (a : ℕ → Polynomial ℝ) (b : ℕ → ℝ) (N : ℕ) (w : ℂ)
    (τ : OnePoint ℂ) :
    jFraction a b (N + 1) w τ =
      jStep (a 0) (b 0) w
        (jFraction (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)) N w τ) := by
  induction N generalizing τ with
  | zero => simp
  | succ N ih =>
    rw [jFraction_succ, jFraction_succ (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)), ih]

private lemma resolventMatrix_pair_shift (m l : ℕ → Polynomial ℝ) (N : ℕ) (w : ℂ) :
    resolventMatrix m l (2 * (N + 1)) w =
        (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
          resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) (2 * N) w ∧
      resolventMatrix m l (2 * (N + 1) + 1) w =
        (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
          resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) (2 * N + 1) w := by
  induction N with
  | zero =>
    have hev : resolventMatrix m l 2 w = stepMatrixM (m 1) w * stepMatrixL (l 1) w := by
      calc
        resolventMatrix m l 2 w = resolventMatrix m l (2 * 0 + 2) w := rfl
        _ = resolventMatrix m l (2 * 0 + 1) w * stepMatrixL (l (0 + 1)) w :=
          resolventMatrix_two_mul_add_two m l 0 w
        _ = (resolventMatrix m l (2 * 0) w * stepMatrixM (m (0 + 1)) w) *
            stepMatrixL (l (0 + 1)) w := by rw [resolventMatrix_two_mul_add_one]
        _ = stepMatrixM (m 1) w * stepMatrixL (l 1) w := by simp
    have hodd : resolventMatrix m l 3 w =
        (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
          resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) 1 w := by
      calc
        resolventMatrix m l 3 w = resolventMatrix m l (2 * 1 + 1) w := rfl
        _ = resolventMatrix m l 2 w * stepMatrixM (m 2) w :=
          resolventMatrix_two_mul_add_one m l 1 w
        _ = (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
            (resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) (2 * 0) w *
              stepMatrixM (m (0 + 1 + 1)) w) := by rw [hev, resolventMatrix_zero, one_mul]
        _ = (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
            resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) 1 w := by
          rw [← resolventMatrix_two_mul_add_one]
    simpa [mul_one] using ⟨hev, hodd⟩
  | succ N ih =>
    have hev : resolventMatrix m l (2 * (N + 1 + 1)) w =
        (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
          resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) (2 * (N + 1)) w := by
      rw [show 2 * (N + 1 + 1) = 2 * (N + 1) + 2 by omega, resolventMatrix_two_mul_add_two,
        ih.2, Matrix.mul_assoc, show 2 * (N + 1) = 2 * N + 2 by omega,
        resolventMatrix_two_mul_add_two]
    have hodd : resolventMatrix m l (2 * (N + 1 + 1) + 1) w =
        (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
          resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) (2 * (N + 1) + 1) w := by
      rw [resolventMatrix_two_mul_add_one, hev, Matrix.mul_assoc, resolventMatrix_two_mul_add_one]
    exact ⟨hev, hodd⟩

/-- Even resolvent matrix shift identity: peeling `M_1 L_1` on the left shifts `(m, l)`. -/
theorem resolventMatrix_even_succ_shift (m l : ℕ → Polynomial ℝ) (N : ℕ) (w : ℂ) :
    resolventMatrix m l (2 * (N + 1)) w =
      (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
        resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) (2 * N) w :=
  (resolventMatrix_pair_shift m l N w).1

/-- Odd resolvent matrix shift identity: peeling `M_1 L_1` on the left shifts `(m, l)`. -/
theorem resolventMatrix_odd_succ_shift (m l : ℕ → Polynomial ℝ) (N : ℕ) (w : ℂ) :
    resolventMatrix m l (2 * (N + 1) + 1) w =
      (stepMatrixM (m 1) w * stepMatrixL (l 1) w) *
        resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) (2 * N + 1) w :=
  (resolventMatrix_pair_shift m l N w).2

/-- Outer-step peeling identity for `evenSFraction`. -/
theorem evenSFraction_succ_eq_step (m l : ℕ → Polynomial ℝ) (N : ℕ) (w : ℂ)
    (τ : OnePoint ℂ) :
    evenSFraction m l (N + 1) w τ =
      mobiusAct (stepMatrixM (m 1) w * stepMatrixL (l 1) w)
        (evenSFraction (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) N w τ) := by
  rw [evenSFraction_eq_mobiusAct_resolventMatrix _ _ (Nat.succ_pos N),
    resolventMatrix_even_succ_shift]
  cases N with
  | zero => simp [evenSFraction_zero, resolventMatrix_zero]
  | succ k =>
    have hdet : (resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1))
        (2 * (k + 1)) w).det ≠ 0 := by simp
    rw [mobiusAct_mul hdet,
      evenSFraction_eq_mobiusAct_resolventMatrix _ _ (Nat.succ_pos k)]

/-- Outer-step peeling identity for `oddSFraction` when `1 ≤ N`. -/
theorem oddSFraction_succ_eq_step (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N) (w : ℂ)
    (τ : OnePoint ℂ) :
    oddSFraction m l (N + 1) w τ =
      mobiusAct (stepMatrixM (m 1) w * stepMatrixL (l 1) w)
        (oddSFraction (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) N w τ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [oddSFraction_eq_mobiusAct_resolventMatrix _ _ (by omega : 1 ≤ k + 1 + 1),
    show 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 by omega,
    resolventMatrix_odd_succ_shift]
  have hdet : (resolventMatrix (fun j ↦ m (j + 1)) (fun j ↦ l (j + 1)) (2 * k + 1) w).det ≠ 0 :=
    by simp
  rw [mobiusAct_mul hdet, oddSFraction_eq_mobiusAct_resolventMatrix _ _ hN,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

end ShiftIdentities

/-! ### 2. Asymptotic Growth Helpers for Schur Polynomials -/

section GrowthHelpers

private lemma eventually_norm_ge_one_and_ne_zero'' {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) : ∀ᶠ x in ℱ, 1 ≤ ‖w x‖ ∧ w x ≠ 0 :=
  (hw.eventually (eventually_ge_atTop (1 : ℝ))).mono fun x hx ↦
    ⟨hx, fun h0 ↦ by rw [h0, norm_zero] at hx; linarith⟩

private lemma isLittleO_one_of_isLittleO_pow {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (d : ℕ) {f : α → ℂ}
    (hf : f =o[ℱ] (fun _ ↦ (1 : ℂ))) : f =o[ℱ] (fun x ↦ w x ^ d) := by
  refine hf.trans_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_norm_ge_one_and_ne_zero'' hw] with x ⟨hx1, _⟩
  rw [one_mul, norm_one, norm_pow]
  exact one_le_pow₀ hx1

private lemma isLittleO_w_of_isLittleO_pow {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {d : ℕ} (hd : 1 ≤ d) {f : α → ℂ}
    (hf : f =o[ℱ] w) : f =o[ℱ] (fun x ↦ w x ^ d) := by
  refine hf.trans_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_norm_ge_one_and_ne_zero'' hw] with x ⟨hx1, _⟩
  rw [one_mul, norm_pow]
  calc
    ‖w x‖ = ‖w x‖ ^ 1 := (pow_one _).symm
    _ ≤ ‖w x‖ ^ d := pow_le_pow_right₀ hx1 hd

/-- Any polynomial sum `∑_{k<m} c_k w^{d-k}` with `c 0 ≠ 0`, `1 ≤ m ≤ d + 1`, perturbed
by `f = o(w^d)`, is eventually nonzero along any filter where `‖w x‖ → ∞`. -/
theorem tendsto_norm_sum_pow_add_ne_zero {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {d : ℕ} {c : ℕ → ℝ} (hc0 : c 0 ≠ 0)
    (m : ℕ) (hm : m ≤ d + 1) (hm1 : 1 ≤ m) {f : α → ℂ}
    (hf : f =o[ℱ] (fun x ↦ w x ^ d)) :
    ∀ᶠ x in ℱ, (∑ k ∈ Finset.range m, (c k : ℂ) * w x ^ (d - k)) + f x ≠ 0 := by
  let Q : α → ℂ := fun x ↦ (c 0 : ℂ) + ∑ k ∈ Finset.Ico 1 m, (c k : ℂ) * (w x)⁻¹ ^ k
  have hQ_tend : Tendsto Q ℱ (𝓝 (c 0 : ℂ)) := by
    have hsum0 : Tendsto (fun x ↦ ∑ k ∈ Finset.Ico 1 m, (c k : ℂ) * (w x)⁻¹ ^ k) ℱ (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _ ∈ Finset.Ico 1 m, (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow0 : Tendsto (fun x ↦ (w x)⁻¹ ^ k) ℱ (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun x ↦ ‖w x‖⁻¹ ^ k) ℱ (𝓝 (0 ^ k)) :=
          (tendsto_inv_atTop_zero.comp hw).pow k
        rw [zero_pow (Nat.ne_of_gt hk1)] at h2
        exact h2.congr fun x ↦ by simp
      simpa using hpow0.const_mul (c k : ℂ)
    simpa [Q] using tendsto_const_nhds.add hsum0
  have hpos4 : 0 < |c 0| / 4 := by positivity
  have hQ_near := (tendsto_iff_norm_sub_tendsto_zero.mp hQ_tend).eventually (gt_mem_nhds hpos4)
  have hf_tend : Tendsto (fun x ↦ f x / w x ^ d) ℱ (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(isLittleO_iff.mp hf) (half_pos hε),
      eventually_norm_ge_one_and_ne_zero'' hw] with x hfx ⟨_, hwx⟩
    have hpow_pos : 0 < ‖w x ^ d‖ := norm_pos_iff.mpr (pow_ne_zero _ hwx)
    have hlt : ‖f x / w x ^ d‖ < ε := by
      rw [norm_div]
      refine (div_lt_iff₀ hpow_pos).mpr ?_
      have : ‖f x‖ ≤ ε / 2 * ‖w x ^ d‖ := hfx
      nlinarith [hε, hpow_pos]
    simpa [Real.dist_eq] using hlt
  have hf_near := (tendsto_iff_norm_sub_tendsto_zero.mp hf_tend).eventually (gt_mem_nhds hpos4)
  filter_upwards [eventually_norm_ge_one_and_ne_zero'' hw, hQ_near, hf_near]
    with x ⟨_, hwx⟩ hQx hfx
  have hwd_ne : w x ^ d ≠ 0 := pow_ne_zero _ hwx
  have hsum_eq : (∑ k ∈ Finset.range m, (c k : ℂ) * w x ^ (d - k)) + f x =
      w x ^ d * (Q x + f x / w x ^ d) := by
    dsimp only [Q]
    rw [← Finset.sum_range_add_sum_Ico _ hm1, Finset.sum_range_one, Nat.sub_zero,
      mul_add, mul_add, Finset.mul_sum, mul_div_cancel₀ _ hwd_ne]
    congr 1; congr 1
    · rw [mul_comm]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < m := (Finset.mem_Ico.mp hk).2
      have hk_le : k ≤ d := by omega
      rw [inv_pow, ← div_eq_mul_inv, mul_comm (w x ^ d), div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero _ hwx), mul_assoc, ← pow_add, show d - k + k = d by omega]
  have hQ_lb : 3 * |c 0| / 4 ≤ ‖Q x‖ := by
    have htri := norm_sub_norm_le (c 0 : ℂ) (Q x)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at htri; linarith
  have hf_ub : ‖f x / w x ^ d‖ < |c 0| / 4 := by simpa using hfx
  have htot : |c 0| / 2 < ‖Q x + f x / w x ^ d‖ := by
    have htri := norm_sub_norm_le (Q x) (-(f x / w x ^ d))
    rw [sub_neg_eq_add, norm_neg] at htri; linarith
  rw [hsum_eq]
  refine mul_ne_zero hwd_ne fun h0 ↦ ?_
  rw [h0, norm_zero] at htot; linarith

/-- Any function satisfying `HasInvPowerAsymptotic ℱ w s ℓ f` with `‖w x‖ → ∞` is `o(1)`. -/
theorem tendsto_zero_of_hasInvPowerAsymptotic {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {ℓ : ℕ} {f : α → ℂ}
    (hf : HasInvPowerAsymptotic ℱ w s ℓ f) : f =o[ℱ] (fun _ ↦ (1 : ℂ)) := by
  have h0 : HasInvPowerAsymptotic ℱ w s 0 f := hf.mono hw (Nat.zero_le ℓ)
  rw [hasInvPowerAsymptotic_iff] at h0
  have hinv0 : Tendsto (fun x ↦ (w x)⁻¹) ℱ (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_inv_atTop_zero.comp hw).congr fun x ↦ (norm_inv (w x)).symm
  have hsum : (fun x ↦ invPowerPartialSum s 0 (w x)) =o[ℱ] (fun _ ↦ (1 : ℂ)) := by
    have heq : (fun x ↦ invPowerPartialSum s 0 (w x)) = fun x ↦ -(s 0 : ℂ) * (w x)⁻¹ := by
      ext x; simp [invPowerPartialSum_def, div_eq_mul_inv]
    rw [heq]
    exact (isLittleO_one_iff ℂ).mpr (by simpa using hinv0.const_mul (-(s 0 : ℂ)))
  have hrem : (fun x ↦ f x - invPowerPartialSum s 0 (w x)) =o[ℱ] (fun _ ↦ (1 : ℂ)) := by
    refine h0.trans ((isLittleO_one_iff ℂ).mpr ?_)
    simpa [pow_one, one_div] using hinv0
  have hadd := hrem.add hsum
  exact hadd.congr_left fun x ↦ by ring

/-- Denominator nonvanishing for a single J-fraction step perturbed by `f = o(1)`. -/
theorem eventually_aeval_hankelOrthoPoly_add_ne_zero {α : Type*} {ℱ : Filter α}
    {w : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hzero : ∀ j < n₁ - 1, s j = 0) (hne : s (n₁ - 1) ≠ 0) {f : α → ℂ}
    (hf : f =o[ℱ] (fun _ ↦ (1 : ℂ))) :
    ∀ᶠ x in ℱ, Polynomial.aeval (w x) (hankelOrthoPoly s n₁) + f x ≠ 0 := by
  let c : ℕ → ℝ := fun k ↦ s (n₁ - 1) * cauchyInv (fun r ↦ s (n₁ - 1 + r)) k
  have hc0 : c 0 ≠ 0 := by simp [c, cauchyInv_zero, mul_inv_cancel₀ hne]
  have hev := tendsto_norm_sum_pow_add_ne_zero hw hc0 (n₁ + 1) le_rfl (by omega)
    (isLittleO_one_of_isLittleO_pow hw n₁ hf)
  refine hev.mono fun x hx ↦ ?_
  rwa [hankelOrthoPoly_eq_sum_cauchyInv hn₁ hzero hne, map_sum,
    show (∑ k ∈ Finset.range (n₁ + 1), Polynomial.aeval (w x)
        (Polynomial.C (c k) * Polynomial.X ^ (n₁ - k))) =
      ∑ k ∈ Finset.range (n₁ + 1), (c k : ℂ) * w x ^ (n₁ - k) by
    refine Finset.sum_congr rfl fun k _ ↦ by simp [c]]

/-- Denominator nonvanishing for `-w * m₁(w) + f(w)` when `f = o(w)`. -/
theorem eventually_w_mul_sFracAtomM_add_ne_zero_of_isLittleO_w {α : Type*} {ℱ : Filter α}
    {w : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) {f : α → ℂ} (hf : f =o[ℱ] w) :
    ∀ᶠ x in ℱ, -w x * Polynomial.aeval (w x) (sFracAtomM s ν) + f x ≠ 0 := by
  let c : ℕ → ℝ := fun k ↦ -cauchyInv (fun r ↦ s (ν - 1 + r)) k
  have hc0 : c 0 ≠ 0 := by simp [c, cauchyInv_zero, inv_ne_zero hne]
  have hev := tendsto_norm_sum_pow_add_ne_zero hw hc0 ν (Nat.le_succ ν) hν
    (isLittleO_w_of_isLittleO_pow hw hν hf)
  filter_upwards [hev] with x hx
  have hsum : -w x * Polynomial.aeval (w x) (sFracAtomM s ν) =
      ∑ k ∈ Finset.range ν, (c k : ℂ) * w x ^ (ν - k) := by
    rw [sFracAtomM_eq_sum_cauchyInv hν hzero hne, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < ν := Finset.mem_range.mp hk
    simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Complex.coe_algebraMap]
    dsimp only [c]
    rw [ofReal_neg]
    have hpow : w x * w x ^ (ν - 1 - k) = w x ^ (ν - k) := by
      rw [← pow_succ' (w x) (ν - 1 - k)]; congr 1; omega
    set a : ℝ := cauchyInv (fun r ↦ s (ν - 1 + r)) k
    calc
      -w x * ((a : ℂ) * w x ^ (ν - 1 - k)) =
          -(a : ℂ) * (w x * w x ^ (ν - 1 - k)) := by ring
      _ = -(a : ℂ) * w x ^ (ν - k) := by rw [hpow]
  rwa [hsum]

/-- Denominator nonvanishing for `-w * m₁(w) + f(w)` when `f = O(1)`. -/
theorem eventually_w_mul_sFracAtomM_add_ne_zero_of_isBigO_one {α : Type*} {ℱ : Filter α}
    {w : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) {f : α → ℂ}
    (hf : f =O[ℱ] (fun _ ↦ (1 : ℂ))) :
    ∀ᶠ x in ℱ, -w x * Polynomial.aeval (w x) (sFracAtomM s ν) + f x ≠ 0 := by
  refine eventually_w_mul_sFracAtomM_add_ne_zero_of_isLittleO_w hw hν hzero hne ?_
  refine hf.trans_isLittleO ?_
  rw [isLittleO_iff]; intro c hc
  filter_upwards [hw.eventually (eventually_gt_atTop (c⁻¹))] with x hx
  have h1 : 1 < c * ‖w x‖ := (inv_lt_iff_one_lt_mul₀' hc).mp hx
  simpa using h1.le

/-- Denominator nonvanishing for `l₁(w) + f(w)` when `f = o(1)`. -/
theorem eventually_sFracAtomL_add_ne_zero_of_littleO {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {ν μGap : ℕ}
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    {f : α → ℂ} (hf : f =o[ℱ] (fun _ ↦ (1 : ℂ))) :
    ∀ᶠ x in ℱ, Polynomial.aeval (w x) (sFracAtomL s ν μGap) + f x ≠ 0 := by
  let c : ℕ → ℝ := fun k ↦ cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) k
  have hc0 : c 0 ≠ 0 := by simp [c, cauchyInv_zero, hgne]
  have hsum_eq : ∀ x, Polynomial.aeval (w x) (sFracAtomL s ν μGap) =
      ∑ k ∈ Finset.range (μGap + 1), (c k : ℂ) * w x ^ (μGap - k) := fun x ↦ by
    rw [sFracAtomL_eq_sum_cauchyInv hg0 hgne, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [c]
  simp_rw [hsum_eq]
  rcases Nat.eq_zero_or_pos μGap with rfl | _hμ0
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
    have hf_tend : Tendsto f ℱ (𝓝 0) := (isLittleO_one_iff ℂ).mp hf
    have hpos2 : 0 < |c 0| / 2 := by positivity
    have hf_near := (tendsto_iff_norm_sub_tendsto_zero.mp hf_tend).eventually (gt_mem_nhds hpos2)
    refine hf_near.mono fun x hx h0 ↦ ?_
    have hfx : f x = -(c 0 : ℂ) := eq_neg_of_add_eq_zero_right h0
    have hnorm : ‖f x - 0‖ = |c 0| := by simp [hfx]
    rw [hnorm] at hx; linarith
  · exact tendsto_norm_sum_pow_add_ne_zero hw hc0 (μGap + 1) le_rfl (by omega)
      (isLittleO_one_of_isLittleO_pow hw μGap hf)

/-- Boundedness `(l₁(w) + f(w))⁻¹ = O(1)` when `f = o(1)`. -/
theorem inv_sFracAtomL_add_isBigO_one {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {ν μGap : ℕ}
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    {f : α → ℂ} (hf : f =o[ℱ] (fun _ ↦ (1 : ℂ))) :
    (fun x ↦ (Polynomial.aeval (w x) (sFracAtomL s ν μGap) + f x)⁻¹) =O[ℱ]
      (fun _ ↦ (1 : ℂ)) := by
  let c : ℕ → ℝ := fun k ↦ cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) k
  have hc0 : c 0 ≠ 0 := by simp [c, cauchyInv_zero, hgne]
  let Q : α → ℂ := fun x ↦ (c 0 : ℂ) +
    ∑ k ∈ Finset.Ico 1 (μGap + 1), (c k : ℂ) * (w x)⁻¹ ^ k
  have hQ_tend : Tendsto Q ℱ (𝓝 (c 0 : ℂ)) := by
    have hsum0 : Tendsto (fun x ↦ ∑ k ∈ Finset.Ico 1 (μGap + 1),
        (c k : ℂ) * (w x)⁻¹ ^ k) ℱ (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _ ∈ Finset.Ico 1 (μGap + 1), (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow0 : Tendsto (fun x ↦ (w x)⁻¹ ^ k) ℱ (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun x ↦ ‖w x‖⁻¹ ^ k) ℱ (𝓝 (0 ^ k)) :=
          (tendsto_inv_atTop_zero.comp hw).pow k
        rw [zero_pow (Nat.ne_of_gt hk1)] at h2
        exact h2.congr fun x ↦ by simp
      simpa using hpow0.const_mul (c k : ℂ)
    simpa [Q] using tendsto_const_nhds.add hsum0
  have hpos4 : 0 < |c 0| / 4 := by positivity
  have hQ_near := (tendsto_iff_norm_sub_tendsto_zero.mp hQ_tend).eventually (gt_mem_nhds hpos4)
  have hf_tend : Tendsto f ℱ (𝓝 0) := (isLittleO_one_iff ℂ).mp hf
  have hf_near := (tendsto_iff_norm_sub_tendsto_zero.mp hf_tend).eventually (gt_mem_nhds hpos4)
  refine IsBigO.of_bound (|c 0| / 2)⁻¹ ?_
  filter_upwards [eventually_norm_ge_one_and_ne_zero'' hw, hQ_near, hf_near]
    with x ⟨hx1, hwx⟩ hQx hfx
  have hsum_eq : Polynomial.aeval (w x) (sFracAtomL s ν μGap) = w x ^ μGap * Q x := by
    rw [sFracAtomL_eq_sum_cauchyInv hg0 hgne, map_sum]
    dsimp only [Q]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos μGap), Finset.sum_range_one,
      Nat.sub_zero, mul_add, Finset.mul_sum]
    congr 1
    · simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Complex.coe_algebraMap, c]; ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < μGap + 1 := (Finset.mem_Ico.mp hk).2
      simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Complex.coe_algebraMap, c]
      rw [inv_pow, ← div_eq_mul_inv, mul_div_assoc',
        eq_div_iff (pow_ne_zero _ hwx)]
      set a : ℝ := cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) k
      calc
        (a : ℂ) * w x ^ (μGap - k) * w x ^ k = (a : ℂ) * (w x ^ (μGap - k) * w x ^ k) := by ring
        _ = (a : ℂ) * w x ^ μGap := by rw [← pow_add, show μGap - k + k = μGap by omega]
        _ = w x ^ μGap * (a : ℂ) := by ring
  have hQ_lb : 3 * |c 0| / 4 ≤ ‖Q x‖ := by
    have htri := norm_sub_norm_le (c 0 : ℂ) (Q x)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at htri; linarith
  have hpow1 : 1 ≤ ‖w x ^ μGap‖ := by rw [norm_pow]; exact one_le_pow₀ hx1
  have hl_lb : 3 * |c 0| / 4 ≤ ‖Polynomial.aeval (w x) (sFracAtomL s ν μGap)‖ := by
    rw [hsum_eq, norm_mul]
    calc
      3 * |c 0| / 4 = 1 * (3 * |c 0| / 4) := (one_mul _).symm
      _ ≤ ‖w x ^ μGap‖ * ‖Q x‖ := mul_le_mul hpow1 hQ_lb (by positivity) (by positivity)
  have hf_ub : ‖f x‖ < |c 0| / 4 := by simpa using hfx
  have hden_lb : |c 0| / 2 ≤ ‖Polynomial.aeval (w x) (sFracAtomL s ν μGap) + f x‖ := by
    have htri := norm_sub_norm_le (Polynomial.aeval (w x) (sFracAtomL s ν μGap)) (-f x)
    rw [sub_neg_eq_add, norm_neg] at htri; linarith
  rw [norm_inv, norm_one, mul_one]
  exact inv_anti₀ (by positivity) hden_lb

end GrowthHelpers

/-! ### 3. Iterated J-Fraction Schur Algorithm (`\label{14p.int.th_ind}`) -/

section IteratedJFraction

/-- Iterated J-fraction Schur step sequence `s^{(j)}` with step widths `stepW : ℕ → ℕ`. -/
def jFractionStepSeqBy {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) : ℕ → ℕ → K
  | 0 => s
  | j + 1 => schurStepSeq (jFractionStepSeqBy stepW s j) (stepW j)

/-- Defining formula for `jFractionStepSeqBy`. -/
theorem jFractionStepSeqBy_def {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    jFractionStepSeqBy stepW s j =
      match j with
      | 0 => s
      | k + 1 => schurStepSeq (jFractionStepSeqBy stepW s k) (stepW k) := by
  cases j <;> rfl

@[simp, grind =]
theorem jFractionStepSeqBy_zero {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) :
    jFractionStepSeqBy stepW s 0 = s := by simp [jFractionStepSeqBy_def]

@[simp, grind =]
theorem jFractionStepSeqBy_succ {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    jFractionStepSeqBy stepW s (j + 1) =
      schurStepSeq (jFractionStepSeqBy stepW s j) (stepW j) := by
  rw [jFractionStepSeqBy_def]

/-- The `j`-th polynomial atom `a_j` in the iterated J-fraction (`\eqref{14.int.th_3}`). -/
def jAtomAOf {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) (j : ℕ) : K[X] :=
  hankelOrthoPoly (jFractionStepSeqBy stepW s j) (stepW j)

/-- Defining formula for `jAtomAOf`. -/
theorem jAtomAOf_def {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    jAtomAOf stepW s j = hankelOrthoPoly (jFractionStepSeqBy stepW s j) (stepW j) := by
  simp only [jAtomAOf]

/-- The `j`-th scalar atom `b_j` in the iterated J-fraction (`\eqref{14.int.th_3}`). -/
def jAtomBOf {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) (j : ℕ) : K :=
  jFractionStepSeqBy stepW s j (stepW j - 1)

/-- Defining formula for `jAtomBOf`. -/
theorem jAtomBOf_def {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    jAtomBOf stepW s j = jFractionStepSeqBy stepW s j (stepW j - 1) := by
  simp only [jAtomBOf]

private lemma jFractionStepSeqBy_shift {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K)
    (j : ℕ) :
    jFractionStepSeqBy (fun i ↦ stepW (i + 1)) (schurStepSeq s (stepW 0)) j =
      jFractionStepSeqBy stepW s (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih]

private lemma jAtomAOf_shift {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    jAtomAOf (fun i ↦ stepW (i + 1)) (schurStepSeq s (stepW 0)) j = jAtomAOf stepW s (j + 1) := by
  simp [jAtomAOf_def, jFractionStepSeqBy_shift]

private lemma jAtomBOf_shift {K : Type*} [Field K] (stepW : ℕ → ℕ) (s : ℕ → K) (j : ℕ) :
    jAtomBOf (fun i ↦ stepW (i + 1)) (schurStepSeq s (stepW 0)) j = jAtomBOf stepW s (j + 1) := by
  simp [jAtomBOf_def, jFractionStepSeqBy_shift]

/-- **Iterated J-fraction step invariance** (`\label{14p.int.th_ind}`): along `N ≥ 1` normal-index
steps of widths `stepW 0, ..., stepW (N - 1)`, a function `F` admits the inverse-power expansion of
order `2 * (∑ j ∈ range N, stepW j) - 1` iff `F` is represented by `jFraction` of depth `N` with
tail parameter `τ = o(1)`. Moreover, any such `jFraction` evaluates finitely eventually. -/
theorem hasInvPowerAsymptotic_iterated_jFraction_spec {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {N : ℕ} (hN : 1 ≤ N) :
    ∀ (s : ℕ → ℝ) (stepW : ℕ → ℕ),
      (∀ j < N, 1 ≤ stepW j ∧
        (∀ r < stepW j - 1, jFractionStepSeqBy stepW s j r = 0) ∧
        jFractionStepSeqBy stepW s j (stepW j - 1) ≠ 0) →
      (∀ F : α → ℂ,
        HasInvPowerAsymptotic ℱ w s (2 * (∑ j ∈ Finset.range N, stepW j) - 1) F ↔
          ∃ τ : α → ℂ, τ =o[ℱ] (fun _ ↦ (1 : ℂ)) ∧
            ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
              jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) N (w x) (τ x : OnePoint ℂ)) ∧
      (∀ τ : α → ℂ, τ =o[ℱ] (fun _ ↦ (1 : ℂ)) →
        (∀ᶠ x in ℱ, ∃ f : ℂ,
          jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) N (w x) (τ x : OnePoint ℂ) = ↑f) ∧
            HasInvPowerAsymptotic ℱ w s (2 * (∑ j ∈ Finset.range N, stepW j) - 1)
              (fun y ↦ ((jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) N (w y)
                (τ y : OnePoint ℂ)).elim 0 id))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction k with
  | zero =>
    intro s stepW hspec
    obtain ⟨hw0, hz0, hne0⟩ := hspec 0 Nat.one_pos
    rw [jFractionStepSeqBy_zero] at hz0 hne0
    have ha0_eq : jAtomAOf stepW s 0 = hankelOrthoPoly s (stepW 0) := by
      simp [jAtomAOf_def]
    have hb0_eq : jAtomBOf stepW s 0 = s (stepW 0 - 1) := by
      simp [jAtomBOf_def]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    constructor
    · intro F
      rw [hasInvPowerAsymptotic_jStep_boundary_iff hw hw0 hz0 hne0]
      constructor
      · rintro ⟨hFne, ho⟩
        let τ : α → ℂ := fun x ↦ -(s (stepW 0 - 1) : ℂ) / F x -
          Polynomial.aeval (w x) (hankelOrthoPoly s (stepW 0))
        refine ⟨τ, ho, ?_⟩
        filter_upwards [hFne,
          eventually_aeval_hankelOrthoPoly_add_ne_zero hw hw0 hz0 hne0 ho] with x hFx hden
        have hden' : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x ≠ 0 := by
          rw [ha0_eq]; exact hden
        rw [jFraction_succ, jFraction_zero, jStep_coe_of_ne_zero _ hden', OnePoint.coe_eq_coe]
        have hsum : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x =
            -(s (stepW 0 - 1) : ℂ) / F x := by dsimp [τ]; rw [ha0_eq]; ring
        rw [hsum, hb0_eq]; field_simp [hFx, Complex.ofReal_ne_zero.mpr hne0]
      · rintro ⟨τ, hτ, hEq⟩
        have hden := eventually_aeval_hankelOrthoPoly_add_ne_zero hw hw0 hz0 hne0 hτ
        have hbne : (s (stepW 0 - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne0
        have hrel : ∀ᶠ x in ℱ, F x ≠ 0 ∧
            -(s (stepW 0 - 1) : ℂ) / F x - Polynomial.aeval (w x) (hankelOrthoPoly s (stepW 0)) =
              τ x := by
          filter_upwards [hEq, hden] with x hx hdx
          have hdx' : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x ≠ 0 := by
            rw [ha0_eq]; exact hdx
          rw [jFraction_succ, jFraction_zero, jStep_coe_of_ne_zero _ hdx',
            OnePoint.coe_eq_coe, hb0_eq] at hx
          have hFx : F x ≠ 0 := by rw [hx]; exact div_ne_zero (neg_ne_zero.mpr hbne) hdx'
          refine ⟨hFx, ?_⟩
          have hmul : F x * (Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x) =
              -(s (stepW 0 - 1) : ℂ) := by rw [hx, div_mul_cancel₀ _ hdx']
          rw [← hmul, ha0_eq]; field_simp [hFx]; ring
        exact ⟨hrel.mono fun _ h ↦ h.1, hτ.congr' (hrel.mono fun _ h ↦ h.2.symm) EventuallyEq.rfl⟩
    · intro τ hτ
      have hden := eventually_aeval_hankelOrthoPoly_add_ne_zero hw hw0 hz0 hne0 hτ
      have hcoe : ∀ᶠ x in ℱ, ∃ f : ℂ,
          jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) 1 (w x) (τ x : OnePoint ℂ) = ↑f := by
        filter_upwards [hden] with x hdx
        have hdx' : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x ≠ 0 := by
          rw [ha0_eq]; exact hdx
        refine ⟨-((jAtomBOf stepW s 0 : ℝ) : ℂ) /
            (Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x), ?_⟩
        rw [jFraction_succ, jFraction_zero, jStep_coe_of_ne_zero _ hdx']
      refine ⟨hcoe, ?_⟩
      rw [hasInvPowerAsymptotic_jStep_boundary_iff hw hw0 hz0 hne0]
      have hbne : (s (stepW 0 - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne0
      have hrel : ∀ᶠ x in ℱ,
          (jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) 1 (w x)
              (τ x : OnePoint ℂ)).elim 0 id ≠ 0 ∧
            -(s (stepW 0 - 1) : ℂ) /
                (jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) 1 (w x)
                  (τ x : OnePoint ℂ)).elim 0 id -
              Polynomial.aeval (w x) (hankelOrthoPoly s (stepW 0)) = τ x := by
        filter_upwards [hden] with x hdx
        have hdx' : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x ≠ 0 := by
          rw [ha0_eq]; exact hdx
        have hj1 : jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) 1 (w x) (τ x : OnePoint ℂ) =
            ((-((jAtomBOf stepW s 0 : ℝ) : ℂ) /
              (Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x) : ℂ) : OnePoint ℂ) := by
          rw [jFraction_succ, jFraction_zero, jStep_coe_of_ne_zero _ hdx']
        rw [hj1, OnePoint.elim_some, id_eq, hb0_eq]
        have hFx : -(s (stepW 0 - 1) : ℂ) /
            (Polynomial.aeval (w x) (jAtomAOf stepW s 0) + τ x) ≠ 0 :=
          div_ne_zero (neg_ne_zero.mpr hbne) hdx'
        refine ⟨hFx, ?_⟩
        rw [ha0_eq]; field_simp [hdx', hbne]; ring
      exact ⟨hrel.mono fun _ h ↦ h.1, hτ.congr' (hrel.mono fun _ h ↦ h.2.symm) EventuallyEq.rfl⟩
  | succ k ih =>
    intro s stepW hspec
    obtain ⟨hw0, hz0, hne0⟩ := hspec 0 (Nat.zero_lt_succ _)
    rw [jFractionStepSeqBy_zero] at hz0 hne0
    let s₁ := schurStepSeq s (stepW 0)
    let stepW₁ : ℕ → ℕ := fun i ↦ stepW (i + 1)
    have hspec₁ : ∀ j < k + 1, 1 ≤ stepW₁ j ∧
        (∀ r < stepW₁ j - 1, jFractionStepSeqBy stepW₁ s₁ j r = 0) ∧
        jFractionStepSeqBy stepW₁ s₁ j (stepW₁ j - 1) ≠ 0 := fun j hj ↦ by
      simpa [stepW₁, s₁, jFractionStepSeqBy_shift] using hspec (j + 1) (by omega)
    obtain ⟨ihIff, ihFin⟩ := ih s₁ stepW₁ hspec₁
    have hsum_eq : ∑ j ∈ Finset.range (k + 1 + 1), stepW j =
        stepW 0 + ∑ j ∈ Finset.range (k + 1), stepW₁ j :=
      (Finset.sum_range_succ' stepW (k + 1)).trans (add_comm _ _)
    have hsum_pos : 1 ≤ ∑ j ∈ Finset.range (k + 1), stepW₁ j := by
      calc
        1 ≤ stepW₁ 0 := (hspec₁ 0 (Nat.zero_lt_succ _)).1
        _ ≤ ∑ j ∈ Finset.range (k + 1), stepW₁ j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    have hℓ_ge : 2 * stepW 0 ≤ 2 * (∑ j ∈ Finset.range (k + 1 + 1), stepW j) - 1 := by
      rw [hsum_eq]; omega
    have hℓ_sub : 2 * (∑ j ∈ Finset.range (k + 1 + 1), stepW j) - 1 - 2 * stepW 0 =
        2 * (∑ j ∈ Finset.range (k + 1), stepW₁ j) - 1 := by
      rw [hsum_eq]; omega
    have hA_sh : jAtomAOf stepW₁ s₁ = fun i ↦ jAtomAOf stepW s (i + 1) :=
      funext (jAtomAOf_shift stepW s)
    have hB_sh : jAtomBOf stepW₁ s₁ = fun i ↦ jAtomBOf stepW s (i + 1) :=
      funext (jAtomBOf_shift stepW s)
    have ha0_eq : jAtomAOf stepW s 0 = hankelOrthoPoly s (stepW 0) := by
      simp [jAtomAOf_def]
    have hb0_eq : jAtomBOf stepW s 0 = s (stepW 0 - 1) := by
      simp [jAtomBOf_def]
    constructor
    · intro F
      rw [hasInvPowerAsymptotic_jStep_iff hw hw0 hℓ_ge hz0 hne0, hℓ_sub, ihIff]
      constructor
      · rintro ⟨hFne, τ, hτ, hEq₁⟩
        refine ⟨τ, hτ, ?_⟩
        filter_upwards [hFne, hEq₁] with x hFx hx1
        rw [jFraction_succ_eq_step, ← hA_sh, ← hB_sh, ← hx1]
        have hsum_ne : Polynomial.aeval (w x) (jAtomAOf stepW s 0) +
            (-(s (stepW 0 - 1) : ℂ) / F x -
              Polynomial.aeval (w x) (hankelOrthoPoly s (stepW 0))) ≠ 0 := by
          rw [ha0_eq, add_sub_cancel]
          exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hne0)) hFx
        rw [jStep_coe_of_ne_zero _ hsum_ne, OnePoint.coe_eq_coe, ha0_eq, hb0_eq, add_sub_cancel]
        field_simp [hFx, Complex.ofReal_ne_zero.mpr hne0]
      · rintro ⟨τ, hτ, hEq⟩
        obtain ⟨hfin₁, hf₁⟩ := ihFin τ hτ
        have hf₁_o : (fun y ↦ (jFraction (jAtomAOf stepW₁ s₁) (jAtomBOf stepW₁ s₁) (k + 1)
            (w y) (τ y : OnePoint ℂ)).elim 0 id) =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
          tendsto_zero_of_hasInvPowerAsymptotic hw hf₁
        have hden := eventually_aeval_hankelOrthoPoly_add_ne_zero hw hw0 hz0 hne0 hf₁_o
        have hrel : ∀ᶠ x in ℱ, F x ≠ 0 ∧
            (-(s (stepW 0 - 1) : ℂ) / F x -
              Polynomial.aeval (w x) (hankelOrthoPoly s (stepW 0)) : OnePoint ℂ) =
              jFraction (jAtomAOf stepW₁ s₁) (jAtomBOf stepW₁ s₁) (k + 1)
                (w x) (τ x : OnePoint ℂ) := by
          filter_upwards [hEq, hfin₁, hden] with x hx ⟨f₁, hf₁x⟩ hdx
          rw [jFraction_succ_eq_step, ← hA_sh, ← hB_sh, hf₁x] at hx
          have hdx' : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + f₁ ≠ 0 := by
            rw [ha0_eq]; simpa only [hf₁x, OnePoint.elim_some, id_eq] using hdx
          rw [jStep_coe_of_ne_zero _ hdx', OnePoint.coe_eq_coe, hb0_eq] at hx
          have hFx : F x ≠ 0 := by
            rw [hx]
            exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hne0)) hdx'
          refine ⟨hFx, ?_⟩
          rw [hf₁x, OnePoint.coe_eq_coe]
          have hmul : F x * (Polynomial.aeval (w x) (jAtomAOf stepW s 0) + f₁) =
              -(s (stepW 0 - 1) : ℂ) := by rw [hx, div_mul_cancel₀ _ hdx']
          rw [← hmul, ha0_eq]; field_simp [hFx]; ring
        refine ⟨hrel.mono fun _ h ↦ h.1, τ, hτ, ?_⟩
        exact hrel.mono fun _ h ↦ h.2
    · intro τ hτ
      obtain ⟨hfin₁, hf₁⟩ := ihFin τ hτ
      have hf₁_o : (fun y ↦ (jFraction (jAtomAOf stepW₁ s₁) (jAtomBOf stepW₁ s₁) (k + 1)
          (w y) (τ y : OnePoint ℂ)).elim 0 id) =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
        tendsto_zero_of_hasInvPowerAsymptotic hw hf₁
      have hden := eventually_aeval_hankelOrthoPoly_add_ne_zero hw hw0 hz0 hne0 hf₁_o
      have hfin : ∀ᶠ x in ℱ, ∃ f : ℂ,
          jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) (k + 1 + 1) (w x) (τ x : OnePoint ℂ) =
            ↑f := by
        filter_upwards [hfin₁, hden] with x ⟨f₁, hf₁x⟩ hdx
        have hdx' : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + f₁ ≠ 0 := by
          rw [ha0_eq]; simpa only [hf₁x, OnePoint.elim_some, id_eq] using hdx
        rw [jFraction_succ_eq_step, ← hA_sh, ← hB_sh, hf₁x, jStep_coe_of_ne_zero _ hdx']
        exact ⟨_, rfl⟩
      refine ⟨hfin, ?_⟩
      rw [hasInvPowerAsymptotic_jStep_iff hw hw0 hℓ_ge hz0 hne0, hℓ_sub, ihIff]
      let fTot : α → ℂ := fun y ↦ (jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) (k + 1 + 1)
        (w y) (τ y : OnePoint ℂ)).elim 0 id
      have hFne : ∀ᶠ x in ℱ, fTot x ≠ 0 := by
        filter_upwards [hfin₁, hden] with x ⟨f₁, hf₁x⟩ hdx
        have hdx' : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + f₁ ≠ 0 := by
          rw [ha0_eq]; simpa only [hf₁x, OnePoint.elim_some, id_eq] using hdx
        have hj : jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) (k + 1 + 1)
            (w x) (τ x : OnePoint ℂ) =
            ((-((jAtomBOf stepW s 0 : ℝ) : ℂ) /
              (Polynomial.aeval (w x) (jAtomAOf stepW s 0) + f₁) : ℂ) : OnePoint ℂ) := by
          rw [jFraction_succ_eq_step, ← hA_sh, ← hB_sh, hf₁x, jStep_coe_of_ne_zero _ hdx']
        dsimp only [fTot]
        rw [hj, OnePoint.elim_some, id_eq, hb0_eq]
        exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hne0)) hdx'
      refine ⟨hFne, τ, hτ, ?_⟩
      filter_upwards [hfin₁, hden] with x ⟨f₁, hf₁x⟩ hdx
      have hdx' : Polynomial.aeval (w x) (jAtomAOf stepW s 0) + f₁ ≠ 0 := by
        rw [ha0_eq]; simpa only [hf₁x, OnePoint.elim_some, id_eq] using hdx
      have hj : jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) (k + 1 + 1)
          (w x) (τ x : OnePoint ℂ) =
          ((-((jAtomBOf stepW s 0 : ℝ) : ℂ) /
            (Polynomial.aeval (w x) (jAtomAOf stepW s 0) + f₁) : ℂ) : OnePoint ℂ) := by
        rw [jFraction_succ_eq_step, ← hA_sh, ← hB_sh, hf₁x, jStep_coe_of_ne_zero _ hdx']
      have hfTot_x : fTot x =
          -(s (stepW 0 - 1) : ℂ) / (Polynomial.aeval (w x) (jAtomAOf stepW s 0) + f₁) := by
        dsimp only [fTot]; rw [hj, OnePoint.elim_some, id_eq, hb0_eq]
      change (-(s (stepW 0 - 1) : ℂ) / fTot x -
          Polynomial.aeval (w x) (hankelOrthoPoly s (stepW 0)) : OnePoint ℂ) = _
      rw [hf₁x, OnePoint.coe_eq_coe, hfTot_x, ha0_eq]
      have hne_b : (s (stepW 0 - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne0
      field_simp [hne_b, hdx']; ring

/-- **Iterated J-fraction representation** (`\label{14p.int.th_ind}`): iff characterization of
solutions to the order-`2 * (∑ j ∈ range N, stepW j) - 1` moment expansion via `jFraction`. -/
theorem hasInvPowerAsymptotic_iterated_jFraction_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {stepW : ℕ → ℕ} {N : ℕ} {F : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (hN : 1 ≤ N)
    (hspec : ∀ j < N, 1 ≤ stepW j ∧
      (∀ r < stepW j - 1, jFractionStepSeqBy stepW s j r = 0) ∧
      jFractionStepSeqBy stepW s j (stepW j - 1) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s (2 * (∑ j ∈ Finset.range N, stepW j) - 1) F ↔
      ∃ τ : α → ℂ, τ =o[ℱ] (fun _ ↦ (1 : ℂ)) ∧
        ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
          jFraction (jAtomAOf stepW s) (jAtomBOf stepW s) N (w x) (τ x : OnePoint ℂ) :=
  (hasInvPowerAsymptotic_iterated_jFraction_spec hw hN s stepW hspec).1 F

/-- Canonical normal-index witness for the iterated J-fraction: if `nIdx 0 = 0` and
`nIdx 1 < ... < nIdx N` enumerate the normal indices of `s` up to `nIdx N`, then `stepW j =
nIdx (j + 1) - nIdx j` satisfies every step hypothesis and shifts normal indices cleanly. -/
theorem jFraction_stepSpecs_of_normalIndices {K : Type*} [Field K] {s : ℕ → K}
    (nIdx : ℕ → ℕ) (hn0 : nIdx 0 = 0) (N : ℕ)
    (hmono : ∀ j < N, nIdx j < nIdx (j + 1))
    (hnorm : ∀ j < N, IsNormalIndex s (nIdx (j + 1)))
    (hgap : ∀ j < N, ∀ k, nIdx j < k → k < nIdx (j + 1) → ¬ IsNormalIndex s k) :
    let stepW : ℕ → ℕ := fun j ↦ nIdx (j + 1) - nIdx j
    (∑ j ∈ Finset.range N, stepW j = nIdx N) ∧
      (∀ j < N, 1 ≤ stepW j ∧
        (∀ r < stepW j - 1, jFractionStepSeqBy stepW s j r = 0) ∧
        jFractionStepSeqBy stepW s j (stepW j - 1) ≠ 0) ∧
      (∀ m, 1 ≤ m → (IsNormalIndex s (nIdx N + m) ↔
        IsNormalIndex (jFractionStepSeqBy stepW s N) m)) := by
  intro stepW
  have hsum : ∀ M ≤ N, ∑ j ∈ Finset.range M, stepW j = nIdx M := by
    intro M hM
    induction M with
    | zero => simp [hn0]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      dsimp only [stepW]
      have := hmono M (by omega); omega
  have hmain : ∀ M ≤ N,
      (∀ j < M, 1 ≤ stepW j ∧
        (∀ r < stepW j - 1, jFractionStepSeqBy stepW s j r = 0) ∧
        jFractionStepSeqBy stepW s j (stepW j - 1) ≠ 0) ∧
      (∀ m, 1 ≤ m → (IsNormalIndex s (nIdx M + m) ↔
        IsNormalIndex (jFractionStepSeqBy stepW s M) m)) := by
    intro M hM
    induction M with
    | zero =>
      refine ⟨fun _ h ↦ False.elim (Nat.not_lt_zero _ h), fun m _ ↦ ?_⟩
      simp [hn0]
    | succ M ih =>
      obtain ⟨ihSpec, ihNorm⟩ := ih (by omega)
      have hlt := hmono M (by omega)
      have hwM : 1 ≤ stepW M := by dsimp only [stepW]; omega
      have hfirst : hankelDet (jFractionStepSeqBy stepW s M) (stepW M) ≠ 0 ∧
          ∀ k, 1 ≤ k → k < stepW M → hankelDet (jFractionStepSeqBy stepW s M) k = 0 := by
        refine ⟨((ihNorm (stepW M) hwM).mp ?_).hankelDet_ne_zero, fun k hk1 hklt ↦ ?_⟩
        · simpa [stepW, show nIdx M + (nIdx (M + 1) - nIdx M) = nIdx (M + 1) by omega] using
            hnorm M (by omega)
        · by_contra hk0
          have hnk := (ihNorm k hk1).mpr (isNormalIndex_iff.mpr ⟨hk1, hk0⟩)
          exact hgap M (by omega) (nIdx M + k) (by omega)
            (by dsimp only [stepW] at hklt; omega) hnk
      obtain ⟨hzM, hneM⟩ := (firstNormalIndex_iff hwM).mp hfirst
      refine ⟨fun j hj ↦ ?_, fun m hm ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjM | hj_eq
        · exact ihSpec j hjM
        · subst hj_eq; exact ⟨hwM, hzM, hneM⟩
      · rw [show nIdx (M + 1) + m = nIdx M + (stepW M + m) by dsimp only [stepW]; omega,
          ihNorm (stepW M + m) (by omega),
          isNormalIndex_add_iff_schurStepSeq hwM hzM hneM hm, jFractionStepSeqBy_succ]
  exact ⟨hsum N le_rfl, (hmain N le_rfl).1, (hmain N le_rfl).2⟩

end IteratedJFraction

end Papers.arxiv_2501_05853

end
end
