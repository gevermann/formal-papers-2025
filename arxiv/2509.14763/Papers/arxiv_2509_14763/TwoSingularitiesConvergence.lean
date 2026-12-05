module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesDefect
public import Papers.arxiv_2509_14763.TwoSingularitiesPass1

/-!
# Pass 2 Error Contraction and Eigenvalue Asymptotics for Section 5 (`arXiv:2509.14763`)

Completes the unconditional proof of `twoSingularityEigenvalueAsymptotic` (`\eqref{ex5:ans}`) by
controlling the error sequences `tsErrU` (`tsErrU_def`), `tsErrY` (`tsErrY_def`), `tsErrOmega`
(`tsErrOmega_def`), and normalized barrier error `tsNormErr` (`tsNormErr_def`):

1. **Exact error recurrence (`tsErrY_recurrence`)**: subtracts the composite WKB + boundary-layer
   ansatz `(tsUComp, tsYComp, tsOmegaComp)` from the exact `z`-Taylor recurrence.
2. **Fixed-`m` half-integer decay (`forall_tsErrY_whalf_bound`)**: proves by induction on `m ≥ 1`
   that `‖tsErrY b c m j‖ ≤ D_m * tsWHalf b c m j` for all `j : ℕ`, giving `O(1 / √(m + j))`
   tail decay relative to `tsW1 b c m j` at any fixed cutoff `m = M_1`.
3. **Decoupled `j ≥ 1` barrier contraction (`tendsto_tsErrY_one_div_tsW1`)**: propagates the
   two-part barrier `(ε' + M_top * √(S_1 / (m + j))) * tsPhi B₁ m j * tsW1 b c m j` across all
   `m ≥ M_1` and `j ≥ 1` without tail leakage, deduces `‖tsErrY b c m 0‖ / tsW1 b c m 0 → 0`
   (`tendsto_tsErrY_zero_div_tsW1`), and combines with `tendsto_tsOmegaComp_sub_asymptotic` and
   `b ↦ -b` parity to prove `twoSingularityEigenvalueAsymptotic` for all `b ≠ 0, c > 0`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Section 1: Error sequences and exact transport-convolution recurrence -/

/-- Outer Taylor error sequence `tsErrU b c m k = tsU b c m k - tsUComp b c m k`. -/
def tsErrU (b c : ℝ) (m k : ℕ) : ℂ :=
  tsU b c m k - tsUComp b c m k

/-- Branch-regularized derivative error sequence
`tsErrY b c m j = tsY b c m j - tsYComp b c m j`. -/
def tsErrY (b c : ℝ) (m j : ℕ) : ℂ :=
  tsY b c m j - tsYComp b c m j

/-- Eigenvalue error `tsErrOmega b c m = (tsEigenvalue b c m : ℂ) - tsOmegaComp b c m`. -/
def tsErrOmega (b c : ℝ) (m : ℕ) : ℂ :=
  (tsEigenvalue b c m : ℂ) - tsOmegaComp b c m

/-- Barrier-normalized error `‖tsErrY b c m j‖ / (tsPhi B₁ m j * tsW1 b c m j)`. -/
def tsNormErr (B₁ b c : ℝ) (m j : ℕ) : ℝ :=
  ‖tsErrY b c m j‖ / (tsPhi B₁ m j * tsW1 b c m j)

theorem tsErrU_def (b c : ℝ) (m k : ℕ) :
    tsErrU b c m k = tsU b c m k - tsUComp b c m k := by
  rw [tsErrU]

theorem tsErrY_def (b c : ℝ) (m j : ℕ) :
    tsErrY b c m j = tsY b c m j - tsYComp b c m j := by
  rw [tsErrY]

theorem tsErrOmega_def (b c : ℝ) (m : ℕ) :
    tsErrOmega b c m = (tsEigenvalue b c m : ℂ) - tsOmegaComp b c m := by
  rw [tsErrOmega]

theorem tsNormErr_def (B₁ b c : ℝ) (m j : ℕ) :
    tsNormErr B₁ b c m j = ‖tsErrY b c m j‖ / (tsPhi B₁ m j * tsW1 b c m j) := by
  rw [tsNormErr]

theorem tsErrU_one (b c : ℝ) (k : ℕ) : tsErrU b c 1 k = 0 := by
  rw [tsErrU_def, tsUComp_def]
  simp

theorem tsErrY_one (b c : ℝ) (j : ℕ) : tsErrY b c 1 j = 0 := by
  rw [tsErrY_def, tsYComp_def]
  simp

theorem tsErrOmega_one (b c : ℝ) : tsErrOmega b c 1 = 0 := by
  rw [tsErrOmega_def, tsOmegaComp_def]
  simp

theorem tsErrU_succ_eq_conv {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ((r + 1 : ℕ) : ℂ) * tsErrU b c m (r + 1) =
      ∑ s ∈ Finset.range (r + 1), tsP2InvCoeff b c s * tsErrY b c m (r - s) := by
  rw [tsErrU_def, mul_sub, tsU_succ_eq_conv hb hc m r, tsUComp_succ_eq_conv hb hc hm r,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tsErrY_def, mul_sub]

theorem tsErrOmega_eq_neg_tsErrY_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m) :
    tsErrOmega b c m = -tsErrY b c (m - 1) 0 := by
  have h1 : (tsEigenvalue b c m : ℂ) = -tsY b c (m - 1) 0 := by
    simpa [show m - 1 + 1 = m by omega] using
      tsEigenvalue_eq_neg_tsY_zero hb hc (by omega : 1 ≤ m - 1)
  have h2 : tsOmegaComp b c m = -tsYComp b c (m - 1) 0 := by
    rw [tsOmegaComp_def]
    simp [show m ≠ 0 by omega, show m ≠ 1 by omega]
  rw [tsErrOmega_def, tsErrY_def, h1, h2]
  ring

theorem tsErrOmega_two {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : tsErrOmega b c 2 = 0 := by
  rw [tsErrOmega_eq_neg_tsErrY_zero hb hc (le_refl 2), show 2 - 1 = 1 by omega, tsErrY_one,
    neg_zero]

/-- Exact transport-convolution recurrence for `tsErrY b c m j` (`m ≥ 2`). -/
theorem tsErrY_recurrence {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    tsErrY b c m j =
      ((j + 2 : ℕ) : ℂ) * tsErrY b c (m - 1) (j + 1) +
        (∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsErrY b c (m - 1) (j - r)) +
        (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsErrU b c (m - 1) (j - r + 1)) +
        tsErrOmega b c m * tsPCoeff b c (j + 1) +
        (∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)) -
        tsCompDefect b c m j := by
  have hy := tsY_recurrence_tsQ0 hb hc hm j
  have hd := tsCompDefect_def b c m j
  have hom1 : tsOmegaComp b c 1 = (tsEigenvalue b c 1 : ℂ) := by
    rw [tsOmegaComp_def]
    simp
  have hq0_comp : (∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsUComp b c (m - 1) (j - r + 1)) +
      tsOmegaComp b c 1 *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsUComp b c (m - 1) (j - r + 1) =
      ∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUComp b c (m - 1) (j - r + 1) := by
    rw [hom1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsTaylorCoeff_tsQ0 hb hc r]
    ring
  have hsub_a1 : (∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)) -
      (∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsYComp b c (m - 1) (j - r)) =
      ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsErrY b c (m - 1) (j - r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsErrY_def, mul_sub]
  have hsub_q0 :
      (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsU b c (m - 1) (j - r + 1)) -
      (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsUComp b c (m - 1) (j - r + 1)) =
      ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsErrU b c (m - 1) (j - r + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsErrU_def, mul_sub]
  have hsub_tr : ((j + 2 : ℕ) : ℂ) * tsY b c (m - 1) (j + 1) -
      ((j + 2 : ℕ) : ℂ) * tsYComp b c (m - 1) (j + 1) =
      ((j + 2 : ℕ) : ℂ) * tsErrY b c (m - 1) (j + 1) := by
    rw [tsErrY_def, mul_sub]
  have hsub_om : (tsEigenvalue b c m : ℂ) * tsPCoeff b c (j + 1) -
      tsOmegaComp b c m * tsPCoeff b c (j + 1) =
      tsErrOmega b c m * tsPCoeff b c (j + 1) := by
    rw [tsErrOmega_def, sub_mul]
  rw [tsErrY_def]
  linear_combination hy + hd - hq0_comp + hsub_a1 + hsub_q0 + hsub_tr + hsub_om

/-- Uniform global `tsW1` majorant on `tsErrY` (`m ≥ 1, j ≥ 0`). -/
theorem exists_tsErrY_global_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_tot > 0, ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, ‖tsErrY b c m j‖ ≤ C_tot * tsW1 b c m j := by
  obtain ⟨C_glob, hCg_pos, hCg⟩ := exists_tsY_global_bound hb hc
  obtain ⟨C_comp, hCc_pos, hCc⟩ := exists_tsYComp_bound hb hc
  refine ⟨C_glob + C_comp, add_pos hCg_pos hCc_pos, fun m hm j ↦ ?_⟩
  rw [tsErrY_def]
  exact (norm_sub_le _ _).trans ((add_le_add (hCg m hm j) (hCc m hm j)).trans_eq (by ring))

/-! ### Section 2: Fixed-`m` half-integer Darboux bound `forall_tsErrY_whalf_bound` -/

private lemma tsErrU_bound_of_whalf_bound {b c C_P2 D_prev : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hCP2_nn : 0 ≤ C_P2) (hDp_nn : 0 ≤ D_prev)
    (hCP2 : ∀ r : ℕ, ‖tsP2InvCoeff b c r‖ ≤ C_P2 / ‖tsSingulant₀ b c‖ ^ r)
    {n : ℕ} (hn : 2 ≤ n)
    (hy_bd : ∀ q : ℕ, ‖tsErrY b c n q‖ ≤ D_prev * tsWHalf b c n q) (k : ℕ) :
    let B := (n : ℝ) - 1 / 2
    ‖tsErrU b c n (k + 1)‖ ≤
      (2 * C_P2 * D_prev / (B * ‖tsSingulant₀ b c‖ ^ (n + k + 1))) *
        (Real.Gamma (B + ((k + 2 : ℕ) : ℝ)) / (((k + 2).factorial : ℕ) : ℝ)) := by
  intro B
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hB_pos : 0 < B := by
    dsimp only [B]
    linarith
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsum_bd : ‖((k + 1 : ℕ) : ℂ) * tsErrU b c n (k + 1)‖ ≤
      (C_P2 * D_prev / ‖χ₀‖ ^ (n + k + 1)) *
        (Real.Gamma (B + ((k + 1 : ℕ) : ℝ) + 1) / ((((k + 1).factorial : ℕ) : ℝ) * B)) := by
    rw [tsErrU_succ_eq_conv hb hc (by omega : 1 ≤ n) k]
    refine (norm_sum_le _ _).trans ?_
    have ht_s : ∀ s ∈ Finset.range (k + 1),
        ‖tsP2InvCoeff b c s * tsErrY b c n (k - s)‖ ≤
          (C_P2 * D_prev / ‖χ₀‖ ^ (n + k + 1)) *
            (Real.Gamma (B + (((k - s) + 1 : ℕ) : ℝ)) / ((((k - s) + 1).factorial : ℕ) : ℝ)) := by
      intro s hs
      have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [norm_mul]
      have h1 := hCP2 s
      have h2 := hy_bd (k - s)
      rw [tsWHalf_def] at h2
      have harg : ((n + (k - s) : ℕ) : ℝ) + 1 / 2 = B + (((k - s) + 1 : ℕ) : ℝ) := by
        dsimp only [B]
        push_cast
        ring
      rw [harg] at h2
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [hχ'] at h2
      refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
      have hp : ‖χ₀‖ ^ s * ‖χ₀‖ ^ (n + (k - s) + 1) = ‖χ₀‖ ^ (n + k + 1) := by
        rw [← pow_add, show s + (n + (k - s) + 1) = n + k + 1 by omega]
      have hf_ne : ((((k - s) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hp]
      field_simp [hR₀.ne', hf_ne]
    have hsub_sum : ∑ s ∈ Finset.range (k + 1),
        Real.Gamma (B + (((k - s) + 1 : ℕ) : ℝ)) / ((((k - s) + 1).factorial : ℕ) : ℝ) ≤
        ∑ v ∈ Finset.range (k + 2), Real.Gamma (B + (v : ℝ)) / (v.factorial : ℝ) := by
      have hrefl := Finset.sum_range_reflect
        (fun u ↦ Real.Gamma (B + ((u + 1 : ℕ) : ℝ)) / ((((u + 1).factorial : ℕ) : ℝ))) (k + 1)
      simp only [Nat.add_sub_cancel] at hrefl
      rw [hrefl, Finset.sum_range_succ'
        (fun v ↦ Real.Gamma (B + (v : ℝ)) / (v.factorial : ℝ)) (k + 1)]
      have h0_nn : 0 ≤ Real.Gamma (B + ((0 : ℕ) : ℝ)) / ((0 : ℕ).factorial : ℝ) :=
        div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
      linarith
    calc
      ∑ s ∈ Finset.range (k + 1), ‖tsP2InvCoeff b c s * tsErrY b c n (k - s)‖
        ≤ (C_P2 * D_prev / ‖χ₀‖ ^ (n + k + 1)) *
            ∑ v ∈ Finset.range (k + 2), Real.Gamma (B + (v : ℝ)) / (v.factorial : ℝ) :=
          ((Finset.sum_le_sum ht_s).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
      _ = (C_P2 * D_prev / ‖χ₀‖ ^ (n + k + 1)) *
            (Real.Gamma (B + ((k + 1 : ℕ) : ℝ) + 1) / ((((k + 1).factorial : ℕ) : ℝ) * B)) := by
          rw [sum_gamma_div_factorial_eq hB_pos (k + 1)]
  rw [norm_mul, Complex.norm_natCast] at hsum_bd
  have h1 : ‖tsErrU b c n (k + 1)‖ ≤
      (C_P2 * D_prev / (B * ‖χ₀‖ ^ (n + k + 1))) *
        Real.Gamma (B + ((k + 2 : ℕ) : ℝ)) *
        ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ))) := by
    rw [← mul_le_mul_iff_right₀ hk1_pos]
    refine hsum_bd.trans_eq ?_
    have hrw : B + ((k + 1 : ℕ) : ℝ) + 1 = B + ((k + 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hrw]
    have hf_ne : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hk1_pos.ne', hB_pos.ne', hR₀.ne', hf_ne]
  have hinv2 : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ)) ≤
      2 / (((k + 2).factorial : ℕ) : ℝ) := by
    have hk2f_pos : (0 : ℝ) < (((k + 2).factorial : ℕ) : ℝ) := by positivity
    have hk1f_pos : (0 : ℝ) < (((k + 1).factorial : ℕ) : ℝ) := by positivity
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul,
      div_le_div_iff₀ (mul_pos hk1_pos hk1f_pos) (by positivity)]
    have hcmp : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hm := mul_le_mul_of_nonneg_right hcmp hk1f_pos.le
    linarith
  have hg_nn : 0 ≤ Real.Gamma (B + ((k + 2 : ℕ) : ℝ)) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  exact h1.trans ((mul_le_mul_of_nonneg_left hinv2 (by positivity)).trans_eq (by ring))

/-- For every fixed `m ≥ 1`, `tsErrY b c m j` decays at the half-integer Darboux rate
`O(tsWHalf b c m j)` as `j → ∞`. -/
theorem forall_tsErrY_whalf_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ m : ℕ, 1 ≤ m → ∃ D_m > 0, ∀ j : ℕ, ‖tsErrY b c m j‖ ≤ D_m * tsWHalf b c m j := by
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_Q0, hCQ0_pos, hCQ0⟩ := exists_tsQ0_coeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_P2, hCP2_pos, hCP2⟩ := exists_tsP2InvCoeff_bound hb hc
  obtain ⟨C_glob, hCg_pos, hCg⟩ := exists_tsY_global_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨1, zero_lt_one, fun j ↦ ?_⟩
    rw [tsErrY_one, norm_zero, one_mul]
    exact (tsWHalf_pos hb.ne' hc 1 j).le
  | succ k hk ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · -- `m = 2`: `tsErrY b c 2 j = -tsCompDefect b c 2 j`
      obtain ⟨C_wh, hCwh_pos, hCwh⟩ := exists_tsCompDefect_whalf_bound hb hc (le_refl 2)
      refine ⟨C_wh, hCwh_pos, fun j ↦ ?_⟩
      have hrec := tsErrY_recurrence hb hc (le_refl 2) j
      simp only [show 2 - 1 = 1 by omega, tsErrY_one, tsErrU_one, tsErrOmega_two hb hc,
        mul_zero, Finset.sum_const_zero, zero_mul, add_zero] at hrec
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_add, zero_sub] at hrec
      rw [hrec, norm_neg]
      exact hCwh j
    · -- `m = k + 1 ≥ 3` (`k ≥ 2`)
      obtain ⟨D_prev, hDp_pos, hDp⟩ := ih
      obtain ⟨C_wh, hCwh_pos, hCwh⟩ :=
        exists_tsCompDefect_whalf_bound hb hc (by omega : 2 ≤ k + 1)
      set m := k + 1
      have hm3 : 3 ≤ m := by
        dsimp only [m]
        omega
      have hm_sub : m - 1 = k := Nat.add_sub_cancel k 1
      set B : ℝ := (k : ℝ) - 1 / 2
      have hB_pos : 0 < B := by
        dsimp only [B]
        linarith [show (2 : ℝ) ≤ (k : ℝ) from Nat.ofNat_le_cast.mpr hk2]
      set C_nl_sum : ℝ := ∑ p ∈ Finset.Icc 2 k,
        ‖(tsEigenvalue b c p : ℂ)‖ * ((4 * C_P * C_P2 * C_glob * (m : ℝ) * ‖χ₀‖ ^ p) /
          Real.sqrt Real.pi)
      set D_m : ℝ := D_prev + 12 * C_A1 * ‖χ₀‖ * D_prev +
        (2 * C_Q0 * C_P2 * ‖χ₀‖ * D_prev) / B ^ 2 +
        (2 * ‖tsErrOmega b c m‖ * C_P * ‖χ₀‖ ^ m) / Real.sqrt Real.pi +
        C_nl_sum + C_wh + 1
      have hDm_pos : 0 < D_m := by
        have hnl_nn : 0 ≤ C_nl_sum := Finset.sum_nonneg fun _ _ ↦ by positivity
        dsimp only [D_m]
        positivity
      refine ⟨D_m, hDm_pos, fun j ↦ ?_⟩
      have hwh_pos := tsWHalf_pos hb.ne' hc m j
      rw [tsErrY_recurrence hb hc (by omega : 2 ≤ m) j, hm_sub]
      -- 1. Transport term
      have ht1 : ‖((j + 2 : ℕ) : ℂ) * tsErrY b c k (j + 1)‖ ≤ D_prev * tsWHalf b c m j := by
        rw [norm_mul, Complex.norm_natCast]
        have htr := tsWHalf_transport b c (by omega : 1 ≤ m) j
        rw [hm_sub] at htr
        exact (mul_le_mul_of_nonneg_left (hDp (j + 1)) (Nat.cast_nonneg _)).trans_eq
          (by rw [← mul_assoc, mul_comm _ D_prev, mul_assoc, htr])
      -- 2. `tsA1Tilde` convolution
      have ht2 : ‖∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsErrY b c k (j - r)‖ ≤
          (12 * C_A1 * ‖χ₀‖ * D_prev) * tsWHalf b c m j := by
        refine (norm_sum_le _ _).trans ?_
        have ht_r : ∀ r ∈ Finset.range (j + 1),
            ‖tsA1TildeCoeff b c r * tsErrY b c k (j - r)‖ ≤
              (C_A1 * D_prev * Real.sqrt Real.pi * ‖χ₀‖ *
                ((((m + j - 1).factorial : ℕ) : ℝ) /
                  ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) *
                ((1 : ℝ) / (Real.sqrt ((r : ℝ) + 1) * Real.sqrt (((j - r : ℕ) : ℝ) + 1))) := by
          intro r hr
          have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [norm_mul]
          have hy_r := (hDp (j - r)).trans
            (mul_le_mul_of_nonneg_left (tsWHalf_le_tsW1 b c k (j - r)) hDp_pos.le)
          have hsq_le : Real.sqrt (((j - r : ℕ) : ℝ) + 1) ≤
              Real.sqrt (((k + (j - r) : ℕ) : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
          have hdiv_sq : Real.sqrt Real.pi / Real.sqrt (((k + (j - r) : ℕ) : ℝ) + 1) ≤
              Real.sqrt Real.pi / Real.sqrt (((j - r : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
              (Real.sqrt_pos.mpr (by positivity)) hsq_le
          have hmono := factorial_add_div_succ_mono (by omega : 1 ≤ k) (show j - r ≤ j by omega)
          rw [show k + j = m + j - 1 by dsimp only [m]; omega] at hmono
          have hχ' : tsSingulant₀ b c = χ₀ := rfl
          rw [tsW1_def b c k (j - r), hχ'] at hy_r
          have hy_r2 : ‖tsErrY b c k (j - r)‖ ≤
              D_prev * (Real.sqrt Real.pi / Real.sqrt (((j - r : ℕ) : ℝ) + 1)) *
                ((((m + j - 1).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) *
                (1 / ‖χ₀‖ ^ (k + (j - r) + 1)) := by
            refine hy_r.trans ?_
            have hrw : D_prev * ((Real.sqrt Real.pi / Real.sqrt (((k + (j - r) : ℕ) : ℝ) + 1)) *
                ((((k + (j - r)).factorial : ℕ) : ℝ) /
                  ((((j - r + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (k + (j - r) + 1)))) =
                D_prev * (Real.sqrt Real.pi / Real.sqrt (((k + (j - r) : ℕ) : ℝ) + 1)) *
                  ((((k + (j - r)).factorial : ℕ) : ℝ) / ((((j - r) + 1).factorial : ℕ) : ℝ)) *
                  (1 / ‖χ₀‖ ^ (k + (j - r) + 1)) := by ring
            rw [hrw]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hdiv_sq hDp_pos.le) hmono
                (by positivity) (by positivity))
              (by positivity)
          refine (mul_le_mul (hCA1 r) hy_r2 (norm_nonneg _) (by positivity)).trans_eq ?_
          have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (k + (j - r) + 1) * ‖χ₀‖ = ‖χ₀‖ ^ (m + j + 1) := by
            rw [← pow_add, ← pow_succ,
              show r + (k + (j - r) + 1) + 1 = m + j + 1 by dsimp only [m]; omega]
          have hs1 : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hs2 : Real.sqrt (((j - r : ℕ) : ℝ) + 1) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [← hp]
          field_simp [hR₀.ne', hs1, hs2, hj1f]
        have hf_wh := factorial_sub_one_le_tsWHalf hb.ne' hc (by omega : 1 ≤ m) j
        have hχ' : tsSingulant₀ b c = χ₀ := rfl
        rw [hχ'] at hf_wh
        have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        calc
          ∑ r ∈ Finset.range (j + 1), ‖tsA1TildeCoeff b c r * tsErrY b c k (j - r)‖
            ≤ (C_A1 * D_prev * Real.sqrt Real.pi * ‖χ₀‖ *
                ((((m + j - 1).factorial : ℕ) : ℝ) /
                  ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) * 6 :=
              ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
                (mul_le_mul_of_nonneg_left (conv_inv_sqrt_le_six j) (by positivity))
          _ = (6 * C_A1 * D_prev * Real.sqrt Real.pi * ‖χ₀‖) *
                ((((m + j - 1).factorial : ℕ) : ℝ) /
                  ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by ring
          _ ≤ (6 * C_A1 * D_prev * Real.sqrt Real.pi * ‖χ₀‖) *
                ((2 / Real.sqrt Real.pi) * tsWHalf b c m j) :=
              mul_le_mul_of_nonneg_left hf_wh (by positivity)
          _ = (12 * C_A1 * ‖χ₀‖ * D_prev) * tsWHalf b c m j := by
              field_simp [hsp_ne]
              ring
      -- 3. `tsQ0 * tsErrU` convolution via `B = k - 1 / 2`
      have ht3 : ‖∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsQ0 b c) r * tsErrU b c k (j - r + 1)‖ ≤
          ((2 * C_Q0 * C_P2 * ‖χ₀‖ * D_prev) / B ^ 2) * tsWHalf b c m j := by
        rcases eq_or_ne j 0 with rfl | hj_ne
        · simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsTaylorCoeff_zero_idx,
            tsQ0_zero hb hc, zero_mul, norm_zero]
          positivity
        · have hsp : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
            ext r
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rw [hsp, Finset.sum_insert (by simp), tsTaylorCoeff_zero_idx, tsQ0_zero hb hc,
            zero_mul, zero_add]
          refine (norm_sum_le _ _).trans ?_
          have ht_r : ∀ r ∈ Finset.Icc 1 j,
              ‖tsTaylorCoeff (tsQ0 b c) r * tsErrU b c k (j - r + 1)‖ ≤
                ((2 * C_Q0 * C_P2 * D_prev) / (B * ‖χ₀‖ ^ (m + j))) *
                  (Real.Gamma (B + ((j - r + 2 : ℕ) : ℝ)) /
                    ((((j - r + 2).factorial : ℕ) : ℝ))) := by
            intro r hr
            have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
            rw [norm_mul]
            have hu := tsErrU_bound_of_whalf_bound hb hc hCP2_pos.le hDp_pos.le hCP2 hk2 hDp (j - r)
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [hχ', show (k : ℝ) - 1 / 2 = B from rfl] at hu
            refine (mul_le_mul (hCQ0 r) hu (norm_nonneg _) (by positivity)).trans_eq ?_
            have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (k + (j - r) + 1) = ‖χ₀‖ ^ (m + j) := by
              rw [← pow_add, show r + (k + (j - r) + 1) = m + j by dsimp only [m]; omega]
            have hf_ne : (((j - r + 2).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            rw [← hp]
            field_simp [hR₀.ne', hB_pos.ne', hf_ne]
          have hsub_sum : ∑ r ∈ Finset.Icc 1 j,
              Real.Gamma (B + ((j - r + 2 : ℕ) : ℝ)) / ((((j - r + 2).factorial : ℕ) : ℝ)) ≤
              ∑ v ∈ Finset.range (j + 2), Real.Gamma (B + (v : ℝ)) / (v.factorial : ℝ) := by
            have hbij : ∑ r ∈ Finset.Icc 1 j,
                Real.Gamma (B + ((j - r + 2 : ℕ) : ℝ)) / ((((j - r + 2).factorial : ℕ) : ℝ)) =
                ∑ v ∈ Finset.Icc 2 (j + 1), Real.Gamma (B + (v : ℝ)) / (v.factorial : ℝ) := by
              refine Finset.sum_bij (fun r _ ↦ j - r + 2) ?_ ?_ ?_ ?_
              · intro r hr
                rw [Finset.mem_Icc] at hr ⊢
                omega
              · intro r₁ hr₁ r₂ hr₂ heq
                rw [Finset.mem_Icc] at hr₁ hr₂
                omega
              · intro v hv
                rw [Finset.mem_Icc] at hv
                exact ⟨j + 2 - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intros
                rfl
            rw [hbij]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦
              div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
            intro v hv
            rw [Finset.mem_Icc] at hv
            rw [Finset.mem_range]
            omega
          calc
            ∑ r ∈ Finset.Icc 1 j, ‖tsTaylorCoeff (tsQ0 b c) r * tsErrU b c k (j - r + 1)‖
              ≤ ((2 * C_Q0 * C_P2 * D_prev) / (B * ‖χ₀‖ ^ (m + j))) *
                  ∑ v ∈ Finset.range (j + 2), Real.Gamma (B + (v : ℝ)) / (v.factorial : ℝ) :=
                ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
                  (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
            _ = ((2 * C_Q0 * C_P2 * ‖χ₀‖ * D_prev) / B ^ 2) * tsWHalf b c m j := by
                rw [sum_gamma_div_factorial_eq hB_pos (j + 1)]
                have harg : B + ((j + 1 : ℕ) : ℝ) + 1 = ((m + j : ℕ) : ℝ) + 1 / 2 := by
                  dsimp only [B, m]
                  push_cast
                  ring
                have hχ' : tsSingulant₀ b c = χ₀ := rfl
                rw [harg, tsWHalf_def, hχ', pow_succ ‖χ₀‖ (m + j)]
                have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                field_simp [hR₀.ne', hB_pos.ne', hj1f]
      -- 4. `tsErrOmega m * tsPCoeff (j + 1)`
      have ht4 : ‖tsErrOmega b c m * tsPCoeff b c (j + 1)‖ ≤
          ((2 * ‖tsErrOmega b c m‖ * C_P * ‖χ₀‖ ^ m) / Real.sqrt Real.pi) *
            tsWHalf b c m j := by
        rw [norm_mul]
        have hp_pl : ‖tsPCoeff b c (j + 1)‖ ≤ (C_P / ‖χ₀‖) * (1 / ‖χ₀‖ ^ j) := by
          have hsq : 1 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) := by
            calc
              (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
                Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
          have h1 := (hCP (j + 1)).trans (div_le_div_of_nonneg_left hCP_pos.le
            (pow_pos hR₀ (j + 1)) (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq))
          exact h1.trans_eq (by rw [pow_succ ‖χ₀‖ j]; field_simp [hR₀.ne'])
        have hwh := inv_pow_le_tsWHalf hb.ne' hc (by omega : 2 ≤ m) j
        have hχ' : tsSingulant₀ b c = χ₀ := rfl
        rw [hχ'] at hwh
        have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        calc
          ‖tsErrOmega b c m‖ * ‖tsPCoeff b c (j + 1)‖
            ≤ ‖tsErrOmega b c m‖ * ((C_P / ‖χ₀‖) *
                ((2 * ‖χ₀‖ ^ (m + 1) / Real.sqrt Real.pi) * tsWHalf b c m j)) :=
              mul_le_mul_of_nonneg_left (hp_pl.trans (mul_le_mul_of_nonneg_left hwh
                (by positivity))) (norm_nonneg _)
          _ = ((2 * ‖tsErrOmega b c m‖ * C_P * ‖χ₀‖ ^ m) / Real.sqrt Real.pi) *
                tsWHalf b c m j := by
              rw [pow_succ ‖χ₀‖ m]
              field_simp [hR₀.ne', hsp_ne]
      -- 5. Quadratic sum (`k_idx ∈ Icc 2 k`, so `n_idx := m - k_idx ≤ m - 2`)
      have ht5 : ‖∑ p ∈ Finset.Icc 2 k, (tsEigenvalue b c p : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - p) (j - r + 1)‖ ≤
          C_nl_sum * tsWHalf b c m j := by
        refine (norm_sum_le _ _).trans ?_
        have ht_p : ∀ p ∈ Finset.Icc 2 k,
            ‖(tsEigenvalue b c p : ℂ) *
              ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - p) (j - r + 1)‖ ≤
            (‖(tsEigenvalue b c p : ℂ)‖ *
              ((4 * C_P * C_P2 * C_glob * (m : ℝ) * ‖χ₀‖ ^ p) / Real.sqrt Real.pi)) *
              tsWHalf b c m j := by
          intro p hp_mem
          obtain ⟨hp2, hpk⟩ := Finset.mem_Icc.mp hp_mem
          set n := m - p
          have hn1 : 1 ≤ n := by
            dsimp only [n, m]
            omega
          have hnm : n + j + 2 ≤ m + j := by
            dsimp only [n, m]
            omega
          rw [norm_mul]
          have hconv := tsPCoeff_conv_bound_of_tsY_bound hb.ne' hc hCP_pos hCP2_pos.le hCg_pos.le
            hCP hCP2 (tsU_succ_eq_conv hb hc n) hn1 (hCg n hn1) j
          have hχ' : tsSingulant₀ b c = χ₀ := rfl
          rw [hχ'] at hconv
          have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
            nlinarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.mpr hn1]
          have hrat1 : (2 * C_P * C_P2) / (n : ℝ) ^ 2 ≤ 2 * C_P * C_P2 :=
            div_le_self (by positivity) hn_sq
          have hfac_le : (((n + j + 2).factorial : ℕ) : ℝ) / ((((j + 2).factorial : ℕ) : ℝ)) ≤
              (m : ℝ) * ((((m + j - 1).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) := by
            have hf1 : (((n + j + 2).factorial : ℕ) : ℝ) ≤ (((m + j).factorial : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.factorial_le hnm)
            have hfmj : (((m + j).factorial : ℕ) : ℝ) =
                ((m + j : ℕ) : ℝ) * (((m + j - 1).factorial : ℕ) : ℝ) := by
              conv_lhs => rw [show m + j = (m + j - 1) + 1 by omega, Nat.factorial_succ]
              rw [show m + j - 1 + 1 = m + j by omega, Nat.cast_mul]
            have hj2f : (((j + 2).factorial : ℕ) : ℝ) =
                ((j + 2 : ℕ) : ℝ) * (((j + 1).factorial : ℕ) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            have hmj_le : ((m + j : ℕ) : ℝ) ≤ (m : ℝ) * ((j + 2 : ℕ) : ℝ) := by
              have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
              push_cast
              nlinarith [Nat.cast_nonneg (α := ℝ) j]
            calc
              (((n + j + 2).factorial : ℕ) : ℝ) / ((((j + 2).factorial : ℕ) : ℝ))
                ≤ (((m + j).factorial : ℕ) : ℝ) / ((((j + 2).factorial : ℕ) : ℝ)) :=
                  div_le_div_of_nonneg_right hf1 (by positivity)
              _ = (((m + j : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) *
                    ((((m + j - 1).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) := by
                  rw [hfmj, hj2f, mul_div_mul_comm]
              _ ≤ (m : ℝ) *
                    ((((m + j - 1).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    ((div_le_iff₀ (by positivity)).mpr hmj_le) (by positivity)
          have hf_wh := factorial_sub_one_le_tsWHalf hb.ne' hc (by omega : 1 ≤ m) j
          rw [hχ'] at hf_wh
          have hconv2 : ‖∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c n (j - r + 1)‖ ≤
              ((4 * C_P * C_P2 * C_glob * (m : ℝ) * ‖χ₀‖ ^ p) / Real.sqrt Real.pi) *
                tsWHalf b c m j := by
            have hrw1 : (((n + j + 2).factorial : ℝ) /
                ((((j + 2).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (n + j + 1))) =
                ((((n + j + 2).factorial : ℝ) / (((j + 2).factorial : ℕ) : ℝ)) *
                  (‖χ₀‖ ^ p / ‖χ₀‖ ^ (m + j + 1))) := by
              have hp_pow : ‖χ₀‖ ^ p * ‖χ₀‖ ^ (n + j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
                rw [← pow_add, show p + (n + j + 1) = m + j + 1 by dsimp only [n, m]; omega]
              have hj2f_ne : (((j + 2).factorial : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              rw [← hp_pow]
              field_simp [hR₀.ne', hj2f_ne]
            rw [hrw1] at hconv
            have hstep1 := hconv.trans (mul_le_mul
              (mul_le_mul_of_nonneg_right hrat1 hCg_pos.le)
              (mul_le_mul_of_nonneg_right hfac_le (by positivity))
              (by positivity) (by positivity))
            have hrw2 : (2 * C_P * C_P2 * C_glob) *
                ((m : ℝ) * ((((m + j - 1).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) *
                  (‖χ₀‖ ^ p / ‖χ₀‖ ^ (m + j + 1))) =
                (2 * C_P * C_P2 * C_glob * (m : ℝ) * ‖χ₀‖ ^ p) *
                  ((((m + j - 1).factorial : ℕ) : ℝ) /
                    ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by ring
            rw [hrw2] at hstep1
            exact hstep1.trans
              ((mul_le_mul_of_nonneg_left hf_wh (by positivity)).trans_eq (by ring))
          exact (mul_le_mul_of_nonneg_left hconv2 (norm_nonneg _)).trans_eq (by ring)
        exact (Finset.sum_le_sum ht_p).trans_eq
          (by dsimp only [C_nl_sum]; rw [← Finset.sum_mul])
      -- 6. Defect term + triangle inequality
      have ht6 := hCwh j
      set S1 := ((j + 2 : ℕ) : ℂ) * tsErrY b c k (j + 1)
      set S2 := ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsErrY b c k (j - r)
      set S3 := ∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsErrU b c k (j - r + 1)
      set S4 := tsErrOmega b c m * tsPCoeff b c (j + 1)
      set S5 := ∑ p ∈ Finset.Icc 2 k, (tsEigenvalue b c p : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - p) (j - r + 1)
      have htri1 := norm_sub_le (S1 + S2 + S3 + S4 + S5) (tsCompDefect b c m j)
      have htri2 := norm_add_le (S1 + S2 + S3 + S4) S5
      have htri3 := norm_add_le (S1 + S2 + S3) S4
      have htri4 := norm_add_le (S1 + S2) S3
      have htri5 := norm_add_le S1 S2
      have hdm_eq : D_m * tsWHalf b c m j =
          D_prev * tsWHalf b c m j +
          (12 * C_A1 * ‖χ₀‖ * D_prev) * tsWHalf b c m j +
          ((2 * C_Q0 * C_P2 * ‖χ₀‖ * D_prev) / B ^ 2) * tsWHalf b c m j +
          ((2 * ‖tsErrOmega b c m‖ * C_P * ‖χ₀‖ ^ m) / Real.sqrt Real.pi) * tsWHalf b c m j +
          C_nl_sum * tsWHalf b c m j +
          C_wh * tsWHalf b c m j +
          tsWHalf b c m j := by
        dsimp only [D_m]
        ring
      linarith

/-! ### Section 3: Decoupled `j ≥ 1` barrier contraction -> `tsErrY` convergence -/

/-- Uniform `(C_err / √m) * tsRate m j * tsPhi B₁ m j * tsW1 b c m j` bound on all non-transport,
non-`r < j` terms in `tsErrY_recurrence` for `m ≥ 8` and `j ≥ 1`. -/
theorem exists_tsErrY_nonconv_rate_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_err > 0, ∀ B₁ : ℝ, 0 ≤ B₁ → ∀ m : ℕ, 8 ≤ m → ∀ j : ℕ, 1 ≤ j →
      ‖tsA1TildeCoeff b c j * tsErrY b c (m - 1) 0 +
        (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsErrU b c (m - 1) (j - r + 1)) +
        tsErrOmega b c m * tsPCoeff b c (j + 1) +
        (∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)) -
        tsCompDefect b c m j‖ ≤
      (C_err / Real.sqrt (m : ℝ)) * tsRate m j * tsPhi B₁ m j * tsW1 b c m j := by
  obtain ⟨C_tot, hCt_pos, hCt⟩ := exists_tsErrY_global_bound hb hc
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_Q0, hCQ0_pos, hCQ0⟩ := exists_tsQ0_coeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_P2, hCP2_pos, hCP2⟩ := exists_tsP2InvCoeff_bound hb hc
  obtain ⟨C_nl, hCnl_pos, hCnl⟩ := exists_tsNonlinear_rate_bound hb hc
  obtain ⟨C_def, hCdef_pos, _, hCdef_ge1⟩ := exists_tsCompDefect_uniform_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  set C_sq : ℝ := (2 * C_A1 * ‖χ₀‖ + 8 * C_Q0 * C_P2 * ‖χ₀‖ + 2 * C_P) * C_tot + C_def
  have hCsq_pos : 0 < C_sq := by
    dsimp only [C_sq]
    positivity
  set C_err : ℝ := (C_sq + C_nl) * Real.exp 1
  refine ⟨C_err, by positivity, fun B₁ hB₁ m hm j hj ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphi_pos := tsPhi_pos B₁ m j
  have hw_pos := tsW1_pos hb.ne' hc m j
  have hrt_pos := tsRate_pos (by omega : 1 ≤ m) j
  have hf_sq := factorial_sub_one_le_div_sq (by omega : 2 ≤ m) hj
  have hy0 := hCt (m - 1) (by omega) 0
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [tsW1_def b c (m - 1) 0, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one,
    Nat.cast_one, one_mul, show m - 1 + 1 = m by omega] at hy0
  -- 1. `r = j` term `tsA1TildeCoeff b c j * tsErrY b c (m - 1) 0`
  have hb1 : ‖tsA1TildeCoeff b c j * tsErrY b c (m - 1) 0‖ ≤
      ((2 * C_A1 * ‖χ₀‖ * C_tot) / (m : ℝ) ^ 2) * tsW1 b c m j := by
    rw [norm_mul]
    have ha_pl : ‖tsA1TildeCoeff b c j‖ ≤ C_A1 / ‖χ₀‖ ^ j := by
      have hsq : 1 ≤ Real.sqrt ((j : ℝ) + 1) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((j : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) j])
      exact (hCA1 j).trans (div_le_div_of_nonneg_left hCA1_pos.le (pow_pos hR₀ j)
        (le_mul_of_one_le_left (pow_nonneg hR₀.le j) hsq))
    have hprod := mul_le_mul ha_pl hy0 (norm_nonneg _) (by positivity)
    have hrw : (C_A1 / ‖χ₀‖ ^ j) * (C_tot * ((((m - 1).factorial : ℕ) : ℝ) / ‖χ₀‖ ^ m)) =
        (C_A1 * ‖χ₀‖ * C_tot / ‖χ₀‖ ^ (m + j + 1)) * (((m - 1).factorial : ℕ) : ℝ) := by
      have hp : ‖χ₀‖ ^ j * ‖χ₀‖ ^ m * ‖χ₀‖ = ‖χ₀‖ ^ (m + j + 1) := by
        rw [← pow_add, ← pow_succ, show j + m + 1 = m + j + 1 by omega]
      rw [← hp]
      field_simp [hR₀.ne']
    rw [hrw] at hprod
    refine hprod.trans ?_
    refine (mul_le_mul_of_nonneg_left hf_sq (by positivity)).trans_eq ?_
    rw [tsW1_def b c m j, hχ']
    have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hR₀.ne', hm_pos.ne', hj1f]
  -- 2. `tsQ0 * tsErrU` convolution
  have hb2 : ‖∑ r ∈ Finset.range (j + 1),
      tsTaylorCoeff (tsQ0 b c) r * tsErrU b c (m - 1) (j - r + 1)‖ ≤
      ((8 * C_Q0 * C_P2 * ‖χ₀‖ * C_tot) / (m : ℝ) ^ 2) * tsW1 b c m j := by
    have hq := tsQ0_conv_bound_of_tsY_bound hb hc hCQ0_pos.le hCP2_pos.le hCt_pos.le
      hCQ0 hCP2 (tsErrU_succ_eq_conv hb hc (by omega : 1 ≤ m - 1)) (by omega : 2 ≤ m)
      (hCt (m - 1) (by omega)) j
    rw [hχ'] at hq
    have hm1_sq : (m : ℝ) ^ 2 ≤ 4 * ((m - 1 : ℕ) : ℝ) ^ 2 := by
      have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      rw [hm1_eq]
      nlinarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hrat : (2 * C_Q0 * C_P2 * ‖χ₀‖) / ((m - 1 : ℕ) : ℝ) ^ 2 ≤
        (8 * C_Q0 * C_P2 * ‖χ₀‖) / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hm1_pos (pow_pos hm_pos 2)]
      have hm_c := mul_le_mul_of_nonneg_left hm1_sq
        (show 0 ≤ 2 * C_Q0 * C_P2 * ‖χ₀‖ by positivity)
      linarith
    exact hq.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrat hCt_pos.le) hw_pos.le).trans_eq (by ring))
  -- 3. `tsErrOmega m * tsPCoeff (j + 1)`
  have hb3 : ‖tsErrOmega b c m * tsPCoeff b c (j + 1)‖ ≤
      ((2 * C_P * C_tot) / (m : ℝ) ^ 2) * tsW1 b c m j := by
    rw [tsErrOmega_eq_neg_tsErrY_zero hb hc (by omega : 2 ≤ m), norm_mul, norm_neg]
    have hp_pl : ‖tsPCoeff b c (j + 1)‖ ≤ C_P / ‖χ₀‖ ^ (j + 1) := by
      have hsq : 1 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
      exact (hCP (j + 1)).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ (j + 1))
        (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq))
    have hprod := mul_le_mul hy0 hp_pl (norm_nonneg _) (by positivity)
    have hrw : (C_tot * ((((m - 1).factorial : ℕ) : ℝ) / ‖χ₀‖ ^ m)) * (C_P / ‖χ₀‖ ^ (j + 1)) =
        (C_P * C_tot / ‖χ₀‖ ^ (m + j + 1)) * (((m - 1).factorial : ℕ) : ℝ) := by
      have hp : ‖χ₀‖ ^ m * ‖χ₀‖ ^ (j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
        rw [← pow_add, show m + (j + 1) = m + j + 1 by omega]
      rw [← hp]
      field_simp [hR₀.ne']
    rw [hrw] at hprod
    refine hprod.trans ?_
    refine (mul_le_mul_of_nonneg_left hf_sq (by positivity)).trans_eq ?_
    rw [tsW1_def b c m j, hχ']
    have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hR₀.ne', hm_pos.ne', hj1f]
  -- 4. Nonlinear sum + 5. Defect
  have hb4 := hCnl m (by omega : 5 ≤ m) j
  have hb5 := hCdef_ge1 m (by omega : 4 ≤ m) j hj
  set U1 := tsA1TildeCoeff b c j * tsErrY b c (m - 1) 0
  set U2 := ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsErrU b c (m - 1) (j - r + 1)
  set U3 := tsErrOmega b c m * tsPCoeff b c (j + 1)
  set U4 := ∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
    ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)
  have htri1 := norm_sub_le (U1 + U2 + U3 + U4) (tsCompDefect b c m j)
  have htri2 := norm_add_le (U1 + U2 + U3) U4
  have htri3 := norm_add_le (U1 + U2) U3
  have htri4 := norm_add_le U1 U2
  have hraw_sum : ‖U1 + U2 + U3 + U4 - tsCompDefect b c m j‖ ≤
      (C_sq * (1 / (m : ℝ) ^ 2) + (C_nl / Real.sqrt (m : ℝ)) * tsRate m j) * tsW1 b c m j := by
    have hcomb : ((2 * C_A1 * ‖χ₀‖ * C_tot) / (m : ℝ) ^ 2) * tsW1 b c m j +
        ((8 * C_Q0 * C_P2 * ‖χ₀‖ * C_tot) / (m : ℝ) ^ 2) * tsW1 b c m j +
        ((2 * C_P * C_tot) / (m : ℝ) ^ 2) * tsW1 b c m j +
        (C_nl / Real.sqrt (m : ℝ)) * tsRate m j * tsW1 b c m j +
        (C_def / (m : ℝ) ^ 2) * tsW1 b c m j =
        (C_sq * (1 / (m : ℝ) ^ 2) + (C_nl / Real.sqrt (m : ℝ)) * tsRate m j) *
          tsW1 b c m j := by
      dsimp only [C_sq]
      ring
    linarith
  have hsq_rt := inv_sq_le_tsRate (by omega : 1 ≤ m) j
  have h1_phi : 1 ≤ Real.exp 1 * tsPhi B₁ m j := by
    have hb_phi := (tsPhi_bounds hB₁ (by omega : 1 ≤ m) j).1
    have hm_e := mul_le_mul_of_nonneg_left hb_phi (Real.exp_pos 1).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm_e
  calc
    ‖U1 + U2 + U3 + U4 - tsCompDefect b c m j‖
      ≤ ((C_sq * ((1 / Real.sqrt (m : ℝ)) * tsRate m j) +
          (C_nl / Real.sqrt (m : ℝ)) * tsRate m j) * 1) * tsW1 b c m j := by
        rw [mul_one]
        exact hraw_sum.trans (mul_le_mul_of_nonneg_right
          (add_le_add_left (mul_le_mul_of_nonneg_left hsq_rt hCsq_pos.le) _)
          hw_pos.le)
    _ ≤ ((C_sq * ((1 / Real.sqrt (m : ℝ)) * tsRate m j) +
          (C_nl / Real.sqrt (m : ℝ)) * tsRate m j) * (Real.exp 1 * tsPhi B₁ m j)) *
          tsW1 b c m j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1_phi (by positivity))
          hw_pos.le
    _ = (C_err / Real.sqrt (m : ℝ)) * tsRate m j * tsPhi B₁ m j * tsW1 b c m j := by
        dsimp only [C_err]
        ring

/-- Convergence `‖tsErrY b c m 1‖ / tsW1 b c m 1 → 0` via the decoupled `j ≥ 1` barrier. -/
theorem tendsto_tsErrY_one_div_tsW1 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ ‖tsErrY b c m 1‖ / tsW1 b c m 1) atTop (𝓝 0) := by
  obtain ⟨C_tot, hCt_pos, hCt⟩ := exists_tsErrY_global_bound hb hc
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_P, hCP_pos, _⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_err, hCerr_pos, hCerr⟩ := exists_tsErrY_nonconv_rate_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  set B₁ : ℝ := 160 * C_A1 * ‖χ₀‖ + 16 * C_P + 16
  have hB₁_pos : 0 < B₁ := by
    dsimp only [B₁]
    positivity
  set M_top : ℝ := C_tot * Real.exp 1
  have hMt_pos : 0 < M_top := by
    dsimp only [M_top]
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := ε / (2 * Real.exp B₁)
  have hε'_pos : 0 < ε' := by
    dsimp only [ε']
    positivity
  set M_1 : ℕ := max (Nat.ceil (2 * B₁ + 8) + 8) (Nat.ceil ((16 * C_err / ε') ^ 2) + 8)
  have hM1_ge8 : 8 ≤ M_1 :=
    (by omega : 8 ≤ Nat.ceil (2 * B₁ + 8) + 8).trans (le_max_left _ _)
  obtain ⟨D_M1, hDM1_pos, hDM1⟩ := forall_tsErrY_whalf_bound hb hc M_1 (by omega : 1 ≤ M_1)
  set J_1 : ℕ := Nat.ceil ((D_M1 * Real.exp 1 * Real.sqrt Real.pi / ε') ^ 2) + 1
  set S_1 : ℝ := ((M_1 + J_1 : ℕ) : ℝ)
  have hS1_pos : 0 < S_1 := Nat.cast_pos.mpr (by dsimp only [J_1]; omega)
  -- Two-part barrier induction across all `m ≥ M_1` and `j ≥ 1`
  have hbarrier : ∀ m : ℕ, M_1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      ‖tsErrY b c m j‖ ≤
        (ε' + M_top * Real.sqrt (S_1 / ((m + j : ℕ) : ℝ))) *
          tsPhi B₁ m j * tsW1 b c m j := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro j _
      have hphi_pos := tsPhi_pos B₁ M_1 j
      have hw_pos := tsW1_pos hb.ne' hc M_1 j
      have h1_phi : 1 ≤ Real.exp 1 * tsPhi B₁ M_1 j := by
        have hb_phi := (tsPhi_bounds hB₁_pos.le (by omega : 1 ≤ M_1) j).1
        have hm_e := mul_le_mul_of_nonneg_left hb_phi (Real.exp_pos 1).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm_e
      by_cases hjJ : j < J_1
      · -- Small `j < J_1`: `1 ≤ √(S_1 / (M_1 + j))`
        have hsq_ge1 : 1 ≤ Real.sqrt (S_1 / ((M_1 + j : ℕ) : ℝ)) := by
          have hge1 : 1 ≤ S_1 / ((M_1 + j : ℕ) : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr (by omega))]
            dsimp only [S_1]
            exact_mod_cast (show M_1 + j ≤ M_1 + J_1 by omega)
          calc
            (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (S_1 / ((M_1 + j : ℕ) : ℝ)) := Real.sqrt_le_sqrt hge1
        calc
          ‖tsErrY b c M_1 j‖
            ≤ C_tot * (1 * tsW1 b c M_1 j) := by
              rw [one_mul]
              exact hCt M_1 (by omega) j
          _ ≤ C_tot * ((Real.exp 1 * tsPhi B₁ M_1 j) * tsW1 b c M_1 j) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1_phi hw_pos.le) hCt_pos.le
          _ = (M_top * 1) * tsPhi B₁ M_1 j * tsW1 b c M_1 j := by
              dsimp only [M_top]
              ring
          _ ≤ (ε' + M_top * Real.sqrt (S_1 / ((M_1 + j : ℕ) : ℝ))) *
                tsPhi B₁ M_1 j * tsW1 b c M_1 j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (by linarith [mul_le_mul_of_nonneg_left hsq_ge1 hMt_pos.le]) hphi_pos.le)
                hw_pos.le
      · -- Large `j ≥ J_1`: `tsWHalf` tail bound gives `≤ ε' * tsPhi * tsW1`
        have hj_ge : J_1 ≤ j := le_of_not_gt hjJ
        have hwh := (hDM1 j).trans
          (mul_le_mul_of_nonneg_left (tsWHalf_le_tsW1 b c M_1 j) hDM1_pos.le)
        have hS1_le : S_1 ≤ ((M_1 + j : ℕ) : ℝ) + 1 := by
          dsimp only [S_1]
          have h : M_1 + J_1 ≤ M_1 + j + 1 := by omega
          exact_mod_cast h
        have hsq_S1 : D_M1 * Real.exp 1 * Real.sqrt Real.pi / Real.sqrt S_1 ≤ ε' := by
          have h1 : (D_M1 * Real.exp 1 * Real.sqrt Real.pi / ε') ^ 2 ≤ S_1 := by
            have hc := Nat.le_ceil ((D_M1 * Real.exp 1 * Real.sqrt Real.pi / ε') ^ 2)
            have hle : ((Nat.ceil ((D_M1 * Real.exp 1 * Real.sqrt Real.pi / ε') ^ 2) : ℕ) : ℝ) ≤
                S_1 := by
              dsimp only [S_1, J_1]
              exact_mod_cast (show Nat.ceil _ ≤ M_1 + (Nat.ceil _ + 1) by omega)
            exact hc.trans hle
          have h2 : D_M1 * Real.exp 1 * Real.sqrt Real.pi / ε' ≤ Real.sqrt S_1 :=
            (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hS1_pos)]
          exact (div_le_iff₀ hε'_pos).mp h2 |>.trans_eq (mul_comm _ _)
        have hdiv_le : D_M1 * (Real.sqrt Real.pi / Real.sqrt (((M_1 + j : ℕ) : ℝ) + 1)) *
            Real.exp 1 ≤ ε' := by
          calc
            D_M1 * (Real.sqrt Real.pi / Real.sqrt (((M_1 + j : ℕ) : ℝ) + 1)) * Real.exp 1
              = (D_M1 * Real.exp 1 * Real.sqrt Real.pi) /
                  Real.sqrt (((M_1 + j : ℕ) : ℝ) + 1) := by ring
            _ ≤ (D_M1 * Real.exp 1 * Real.sqrt Real.pi) / Real.sqrt S_1 :=
                div_le_div_of_nonneg_left (by positivity)
                  (Real.sqrt_pos.mpr hS1_pos) (Real.sqrt_le_sqrt hS1_le)
            _ ≤ ε' := hsq_S1
        have hmt_nn : 0 ≤ M_top * Real.sqrt (S_1 / ((M_1 + j : ℕ) : ℝ)) := by positivity
        calc
          ‖tsErrY b c M_1 j‖
            ≤ (D_M1 * (Real.sqrt Real.pi / Real.sqrt (((M_1 + j : ℕ) : ℝ) + 1)) * 1) *
                tsW1 b c M_1 j := by
              rw [mul_one, mul_assoc]
              exact hwh
          _ ≤ (D_M1 * (Real.sqrt Real.pi / Real.sqrt (((M_1 + j : ℕ) : ℝ) + 1)) *
                (Real.exp 1 * tsPhi B₁ M_1 j)) * tsW1 b c M_1 j :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1_phi (by positivity)) hw_pos.le
          _ = (D_M1 * (Real.sqrt Real.pi / Real.sqrt (((M_1 + j : ℕ) : ℝ) + 1)) * Real.exp 1) *
                tsPhi B₁ M_1 j * tsW1 b c M_1 j := by ring
          _ ≤ (ε' + M_top * Real.sqrt (S_1 / ((M_1 + j : ℕ) : ℝ))) *
                tsPhi B₁ M_1 j * tsW1 b c M_1 j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (hdiv_le.trans (by linarith))
                hphi_pos.le) hw_pos.le
    | succ k hk ih =>
      intro j hj
      set n := k + 1
      have hn_ge8 : 8 ≤ n := by
        dsimp only [n]
        omega
      have hn_sub : n - 1 = k := Nat.add_sub_cancel k 1
      have hn_2B : 2 * B₁ + 8 ≤ (n : ℝ) := by
        have h1 : 2 * B₁ + 8 ≤ (Nat.ceil (2 * B₁ + 8) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil (2 * B₁ + 8) + 8 : ℕ) : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ_of_le hk))
        push_cast at h2
        linarith
      have hcerr_small : C_err / Real.sqrt (n : ℝ) ≤ (1 / 16) * ε' := by
        have h1 : (16 * C_err / ε') ^ 2 ≤ (Nat.ceil ((16 * C_err / ε') ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil ((16 * C_err / ε') ^ 2) + 8 : ℕ) : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr ((le_max_right _ _).trans (Nat.le_succ_of_le hk))
        push_cast at h2
        have hsq : 16 * C_err / ε' ≤ Real.sqrt (n : ℝ) :=
          (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
        have hm := (div_le_iff₀ hε'_pos).mp hsq
        linarith
      have hphi_pos := tsPhi_pos B₁ n j
      have hw_pos := tsW1_pos hb.ne' hc n j
      have hrt_pos := tsRate_pos (by omega : 1 ≤ n) j
      -- Split `range (j + 1)` at `r = j` in `tsErrY_recurrence`
      have hrec := tsErrY_recurrence hb hc (by omega : 2 ≤ n) j
      rw [Finset.sum_range_succ (f := fun r ↦ tsA1TildeCoeff b c r * tsErrY b c (n - 1) (j - r)),
        Nat.sub_self] at hrec
      -- 1. Transport `(j + 2) * tsErrY b c (n - 1) (j + 1)`
      have ht_tr : ‖((j + 2 : ℕ) : ℂ) * tsErrY b c (n - 1) (j + 1)‖ ≤
          (1 - (B₁ / 4) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) -
            (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) *
            (ε' + M_top * Real.sqrt (S_1 / ((n + j : ℕ) : ℝ))) *
            tsPhi B₁ n j * tsW1 b c n j := by
        rw [norm_mul, Complex.norm_natCast, hn_sub]
        have hih_j1 := ih (j + 1) (by omega)
        rw [show k + (j + 1) = n + j by dsimp only [n]; omega] at hih_j1
        have htr_w := tsW1_transport b c (by omega : 1 ≤ n) j
        rw [hn_sub] at htr_w
        have htr_p := tsPhi_transport_le hB₁_pos.le (by omega : 2 ≤ n) (by linarith) j
        rw [hn_sub] at htr_p
        set A_nj := ε' + M_top * Real.sqrt (S_1 / ((n + j : ℕ) : ℝ))
        have hA_nn : 0 ≤ A_nj := by
          dsimp only [A_nj]
          positivity
        calc
          ((j + 2 : ℕ) : ℝ) * ‖tsErrY b c k (j + 1)‖
            ≤ ((j + 2 : ℕ) : ℝ) * (A_nj * tsPhi B₁ k (j + 1) * tsW1 b c k (j + 1)) :=
              mul_le_mul_of_nonneg_left hih_j1 (Nat.cast_nonneg _)
          _ = A_nj * tsPhi B₁ k (j + 1) * tsW1 b c n j := by
              rw [← htr_w]
              ring
          _ ≤ A_nj * ((1 - (B₁ / 4) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) -
                (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * tsPhi B₁ n j) *
                tsW1 b c n j :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htr_p hA_nn) hw_pos.le
          _ = (1 - (B₁ / 4) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) -
                (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * A_nj *
                tsPhi B₁ n j * tsW1 b c n j := by ring
      -- 2. Sub-diagonal `r ∈ range j` (`j - r ≥ 1`!)
      have ht_sub : ‖∑ r ∈ Finset.range j, tsA1TildeCoeff b c r * tsErrY b c (n - 1) (j - r)‖ ≤
          (((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * ε' +
            ((30 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) *
              (M_top * Real.sqrt (S_1 / ((n + j : ℕ) : ℝ)))) *
            tsPhi B₁ n j * tsW1 b c n j := by
        refine (norm_sum_le _ _).trans ?_
        have ht_r : ∀ r ∈ Finset.range j,
            ‖tsA1TildeCoeff b c r * tsErrY b c (n - 1) (j - r)‖ ≤
              ε' * (‖tsA1TildeCoeff b c r‖ * tsPhi B₁ (n - 1) (j - r) *
                  tsW1 b c (n - 1) (j - r)) +
                (M_top * Real.sqrt S_1) *
                  (‖tsA1TildeCoeff b c r‖ *
                    (1 / Real.sqrt ((n - 1 + (j - r) : ℕ) : ℝ)) *
                    tsPhi B₁ (n - 1) (j - r) * tsW1 b c (n - 1) (j - r)) := by
          intro r hr
          have hr_lt : r < j := Finset.mem_range.mp hr
          rw [norm_mul, hn_sub]
          have hih_r := ih (j - r) (by omega)
          rw [Real.sqrt_div hS1_pos.le] at hih_r
          exact (mul_le_mul_of_nonneg_left hih_r (norm_nonneg _)).trans_eq (by ring)
        have hpl := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j))
          fun r _ _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (tsPhi_pos _ _ _).le)
            (tsW1_pos hb.ne' hc _ _).le).trans
          (tsA1Tilde_plain_phi_conv_bound hb.ne' hc hCA1_pos hB₁_pos.le hCA1
            (by omega : 4 ≤ n) (by linarith) j)
        have hsq := tsA1Tilde_sqrt_phi_conv_bound hb.ne' hc hCA1_pos hB₁_pos.le hCA1
          hn_ge8 hn_2B hj
        have hχ' : tsSingulant₀ b c = χ₀ := rfl
        rw [hχ'] at hpl hsq
        calc
          ∑ r ∈ Finset.range j, ‖tsA1TildeCoeff b c r * tsErrY b c (n - 1) (j - r)‖
            ≤ ε' * (∑ r ∈ Finset.range j,
                  ‖tsA1TildeCoeff b c r‖ * tsPhi B₁ (n - 1) (j - r) *
                    tsW1 b c (n - 1) (j - r)) +
                (M_top * Real.sqrt S_1) *
                  ∑ r ∈ Finset.range j,
                    ‖tsA1TildeCoeff b c r‖ * (1 / Real.sqrt ((n - 1 + (j - r) : ℕ) : ℝ)) *
                      tsPhi B₁ (n - 1) (j - r) * tsW1 b c (n - 1) (j - r) := by
              refine (Finset.sum_le_sum ht_r).trans_eq ?_
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ ε' * (((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) *
                  tsPhi B₁ n j * tsW1 b c n j) +
                (M_top * Real.sqrt S_1) *
                  (((30 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) *
                    (1 / Real.sqrt ((n + j : ℕ) : ℝ)) * tsPhi B₁ n j * tsW1 b c n j) :=
              add_le_add (mul_le_mul_of_nonneg_left hpl hε'_pos.le)
                (mul_le_mul_of_nonneg_left hsq (by positivity))
          _ = (((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * ε' +
                ((30 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) *
                  (M_top * Real.sqrt (S_1 / ((n + j : ℕ) : ℝ)))) *
                tsPhi B₁ n j * tsW1 b c n j := by
              rw [Real.sqrt_div hS1_pos.le]
              ring
      -- 3. Remaining non-convolution + `r = j` terms
      have ht_rem : ‖tsA1TildeCoeff b c j * tsErrY b c (n - 1) 0 +
          (∑ r ∈ Finset.range (j + 1),
            tsTaylorCoeff (tsQ0 b c) r * tsErrU b c (n - 1) (j - r + 1)) +
          tsErrOmega b c n * tsPCoeff b c (j + 1) +
          (∑ p ∈ Finset.Icc 2 (n - 1), (tsEigenvalue b c p : ℂ) *
            ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (n - p) (j - r + 1)) -
          tsCompDefect b c n j‖ ≤
          (((1 / 16) * ε') * tsRate n j) * tsPhi B₁ n j * tsW1 b c n j :=
        (hCerr B₁ hB₁_pos.le n hn_ge8 j hj).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcerr_small hrt_pos.le) hphi_pos.le) hw_pos.le)
      -- 4. Combine all 3 pieces!
      set P_tr := ((j + 2 : ℕ) : ℂ) * tsErrY b c (n - 1) (j + 1)
      set P_sub := ∑ r ∈ Finset.range j, tsA1TildeCoeff b c r * tsErrY b c (n - 1) (j - r)
      set P_rem := tsA1TildeCoeff b c j * tsErrY b c (n - 1) 0 +
        (∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsQ0 b c) r * tsErrU b c (n - 1) (j - r + 1)) +
        tsErrOmega b c n * tsPCoeff b c (j + 1) +
        (∑ p ∈ Finset.Icc 2 (n - 1), (tsEigenvalue b c p : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (n - p) (j - r + 1)) -
        tsCompDefect b c n j
      have hrec_grp : tsErrY b c n j = P_tr + P_sub + P_rem := by
        rw [hrec]
        dsimp only [P_tr, P_sub, P_rem]
        ring
      rw [hrec_grp]
      have htri1 := norm_add_le (P_tr + P_sub) P_rem
      have htri2 := norm_add_le P_tr P_sub
      set M_part := M_top * Real.sqrt (S_1 / ((n + j : ℕ) : ℝ))
      have hMp_nn : 0 ≤ M_part := by
        dsimp only [M_part]
        positivity
      have hcoef_le : (1 - (B₁ / 4) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) -
            (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * (ε' + M_part) +
          (((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * ε' +
            ((30 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * M_part) +
          ((1 / 16) * ε') * tsRate n j ≤ ε' + M_part := by
        have hB1_21 : 1 / 4 ≤ B₁ / 4 - 21 * C_A1 * ‖χ₀‖ := by
          dsimp only [B₁]
          linarith [mul_nonneg hCA1_pos.le hR₀.le, hCP_pos.le]
        have hB1_30 : 0 ≤ B₁ / 4 - 30 * C_A1 * ‖χ₀‖ := by
          dsimp only [B₁]
          linarith [mul_nonneg hCA1_pos.le hR₀.le, hCP_pos.le]
        have hrt_lb : (1 / 4) * tsRate n j ≤
            (B₁ / 4 - 21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) +
              (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [tsRate_def]
          have hrw_rt : (1 / 4 : ℝ) *
              (1 / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) +
                1 / ((n : ℝ) * Real.sqrt (n : ℝ))) =
              (1 / 4) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) +
                (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          rw [hrw_rt]
          have hd := div_le_div_of_nonneg_right hB1_21
            (Real.sqrt_nonneg ((n : ℝ) * ((n + j : ℕ) : ℝ)))
          linarith
        have hM_drop : 0 ≤ ((B₁ / 4 - 30 * C_A1 * ‖χ₀‖) /
            Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) +
            (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * M_part := by
          have hd : 0 ≤ (B₁ / 4 - 30 * C_A1 * ‖χ₀‖) /
              Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) :=
            div_nonneg hB1_30 (Real.sqrt_nonneg _)
          exact mul_nonneg (add_nonneg hd (by positivity)) hMp_nn
        have heps_drop : ((1 / 16) * ε') * tsRate n j ≤
            ((B₁ / 4 - 21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) +
              (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * ε' := by
          have hm := mul_le_mul_of_nonneg_right hrt_lb hε'_pos.le
          nlinarith [hrt_pos.le]
        have halg : (1 - (B₁ / 4) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) -
              (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * (ε' + M_part) +
            (((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * ε' +
              ((30 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * M_part) +
            ((1 / 16) * ε') * tsRate n j =
            (ε' + M_part) -
              (((B₁ / 4 - 21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) +
                  (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * ε' -
                ((1 / 16) * ε') * tsRate n j) -
              (((B₁ / 4 - 30 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) +
                (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * M_part) := by ring
        linarith
      have hm_pw := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef_le hphi_pos.le) hw_pos.le
      have hdist_pw : ((1 - (B₁ / 4) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) -
            (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * (ε' + M_part) +
          (((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * ε' +
            ((30 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * M_part) +
          ((1 / 16) * ε') * tsRate n j) * tsPhi B₁ n j * tsW1 b c n j =
          (1 - (B₁ / 4) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ)) -
            (1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ))) * (ε' + M_part) *
            tsPhi B₁ n j * tsW1 b c n j +
          (((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * ε' +
            ((30 * C_A1 * ‖χ₀‖) / Real.sqrt ((n : ℝ) * ((n + j : ℕ) : ℝ))) * M_part) *
            tsPhi B₁ n j * tsW1 b c n j +
          (((1 / 16) * ε') * tsRate n j) * tsPhi B₁ n j * tsW1 b c n j := by ring
      linarith
  -- Choose `N_final ≥ M_1` so `M_top * √(S_1 / (m + 1)) < ε'`
  set N_final : ℕ := max M_1 (Nat.ceil (S_1 * (M_top / ε') ^ 2) + 1)
  refine ⟨N_final, fun m hm ↦ ?_⟩
  have hm_M1 : M_1 ≤ m := (le_max_left _ _).trans hm
  have hm_tail : Nat.ceil (S_1 * (M_top / ε') ^ 2) + 1 ≤ m := (le_max_right _ _).trans hm
  have hbar_1 := hbarrier m hm_M1 1 le_rfl
  have htail_lt : M_top * Real.sqrt (S_1 / ((m + 1 : ℕ) : ℝ)) < ε' := by
    have hgt : S_1 * (M_top / ε') ^ 2 < ((m + 1 : ℕ) : ℝ) := by
      have h1 := Nat.le_ceil (S_1 * (M_top / ε') ^ 2)
      have h2 : ((Nat.ceil (S_1 * (M_top / ε') ^ 2) : ℕ) : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil _ + 1 ≤ m + 1 by omega)
      linarith
    have hdiv_lt : S_1 / ((m + 1 : ℕ) : ℝ) < (ε' / M_top) ^ 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
      have hrew : S_1 * (M_top / ε') ^ 2 = ((m + 1 : ℕ) : ℝ) * 0 + S_1 * (M_top / ε') ^ 2 := by ring
      have heq : (ε' / M_top) ^ 2 * (M_top / ε') ^ 2 = 1 := by
        field_simp [hε'_pos.ne', hMt_pos.ne']
      have hm_pos := mul_lt_mul_of_pos_left hgt (pow_pos (div_pos hε'_pos hMt_pos) 2)
      calc
        S_1 = S_1 * ((M_top / ε') ^ 2 * (ε' / M_top) ^ 2) := by
          rw [mul_comm ((M_top / ε') ^ 2), heq, mul_one]
        _ = (ε' / M_top) ^ 2 * (S_1 * (M_top / ε') ^ 2) := by ring
        _ < (ε' / M_top) ^ 2 * ((m + 1 : ℕ) : ℝ) := hm_pos
    have hsq_lt : Real.sqrt (S_1 / ((m + 1 : ℕ) : ℝ)) < ε' / M_top :=
      (Real.sqrt_lt_sqrt (by positivity) hdiv_lt).trans_eq (Real.sqrt_sq (by positivity))
    exact (mul_lt_mul_of_pos_left hsq_lt hMt_pos).trans_eq (mul_div_cancel₀ _ hMt_pos.ne')
  have hphi_ub := (tsPhi_bounds hB₁_pos.le (by omega : 1 ≤ m) 1).2
  have hw_pos := tsW1_pos hb.ne' hc m 1
  have hlt_eps : ‖tsErrY b c m 1‖ / tsW1 b c m 1 < ε := by
    rw [div_lt_iff₀ hw_pos]
    have h1 : ‖tsErrY b c m 1‖ < (2 * ε') * tsPhi B₁ m 1 * tsW1 b c m 1 :=
      hbar_1.trans_lt (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (by linarith) (tsPhi_pos B₁ m 1)) hw_pos)
    have h2 : (2 * ε') * tsPhi B₁ m 1 * tsW1 b c m 1 ≤ ε * tsW1 b c m 1 := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi_ub (by positivity)) hw_pos.le).trans_eq ?_
      dsimp only [ε']
      field_simp [(Real.exp_pos B₁).ne']
    exact h1.trans_le h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hw_pos.le)]
  exact hlt_eps

/-! ### Section 4: `j = 0` evaluation and unconditional `twoSingularityEigenvalueAsymptotic` -/

/-- Convergence `‖tsErrY b c m 0‖ / tsW1 b c m 0 → 0` deduced in 1 step from `j = 1`. -/
theorem tendsto_tsErrY_zero_div_tsW1 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ ‖tsErrY b c m 0‖ / tsW1 b c m 0) atTop (𝓝 0) := by
  obtain ⟨C_tot, hCt_pos, hCt⟩ := exists_tsErrY_global_bound hb hc
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_nl, hCnl_pos, hCnl⟩ := exists_tsNonlinear_rate_bound hb hc
  obtain ⟨C_def, hCdef_pos, hCdef0, _⟩ := exists_tsCompDefect_uniform_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  set C_0 : ℝ := (C_A1 * ‖χ₀‖ + C_P) * C_tot + 2 * C_nl + C_def
  have h1_shift : Tendsto (fun m : ℕ ↦ ‖tsErrY b c (m - 1) 1‖ / tsW1 b c (m - 1) 1)
      atTop (𝓝 0) :=
    tendsto_tsErrY_one_div_tsW1 hb hc |>.comp (tendsto_sub_atTop_nat 1)
  have hinv_m : Tendsto (fun m : ℕ ↦ C_0 * ((1 : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun m ↦ by simp [one_div]
    simpa using h1.const_mul C_0
  have hmaj_zero : Tendsto
      (fun m : ℕ ↦ ‖tsErrY b c (m - 1) 1‖ / tsW1 b c (m - 1) 1 + C_0 * ((1 : ℝ) / (m : ℝ)))
      atTop (𝓝 0) := by
    simpa using h1_shift.add hinv_m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_zero
    (Filter.Eventually.of_forall fun m ↦
      div_nonneg (norm_nonneg _) (tsW1_pos hb.ne' hc m 0).le) ?_
  filter_upwards [eventually_ge_atTop 6] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw0_pos := tsW1_pos hb.ne' hc m 0
  have hrec := tsErrY_recurrence hb hc (by omega : 2 ≤ m) 0
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    tsTaylorCoeff_zero_idx, tsQ0_zero hb hc, zero_mul, add_zero] at hrec
  -- 1) Transport `2 * tsErrY b c (m - 1) 1`
  have hb1 : ‖((2 : ℕ) : ℂ) * tsErrY b c (m - 1) 1‖ ≤
      (‖tsErrY b c (m - 1) 1‖ / tsW1 b c (m - 1) 1) * tsW1 b c m 0 := by
    rw [norm_mul, Complex.norm_natCast]
    have htr := tsW1_transport b c (by omega : 1 ≤ m) 0
    simp only [Nat.zero_add] at htr
    have hw1_ne := (tsW1_pos hb.ne' hc (m - 1) 1).ne'
    exact le_of_eq (by rw [← htr]; field_simp [hw1_ne])
  -- 2) `tsA1TildeCoeff 0 * tsErrY (m - 1) 0` + `tsErrOmega m * tsPCoeff 1`
  have hy0 := hCt (m - 1) (by omega) 0
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [tsW1_def b c (m - 1) 0, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one,
    Nat.cast_one, one_mul, show m - 1 + 1 = m by omega] at hy0
  have hfm : (m.factorial : ℝ) = (m : ℝ) * (((m - 1).factorial : ℕ) : ℝ) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
    rw [show m - 1 + 1 = m by omega, Nat.cast_mul]
  have hb2 : ‖tsA1TildeCoeff b c 0 * tsErrY b c (m - 1) 0‖ ≤
      ((C_A1 * ‖χ₀‖ * C_tot) / (m : ℝ)) * tsW1 b c m 0 := by
    rw [norm_mul]
    have ha0 := hCA1 0
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, pow_zero, mul_one, div_one] at ha0
    refine (mul_le_mul ha0 hy0 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [tsW1_def b c m 0, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
      one_mul, hfm, pow_succ ‖χ₀‖ m]
    field_simp [hm_pos.ne', hR₀.ne']
  have hb3 : ‖tsErrOmega b c m * tsPCoeff b c 1‖ ≤
      ((C_P * C_tot) / (m : ℝ)) * tsW1 b c m 0 := by
    rw [tsErrOmega_eq_neg_tsErrY_zero hb hc (by omega : 2 ≤ m), norm_mul, norm_neg]
    have hp1 : ‖tsPCoeff b c 1‖ ≤ C_P / ‖χ₀‖ := by
      have h1 := hCP 1
      rw [Nat.cast_one, pow_one] at h1
      have hs2 : 1 ≤ Real.sqrt (1 + 1) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + 1) := Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans (div_le_div_of_nonneg_left hCP_pos.le hR₀
        (le_mul_of_one_le_left hR₀.le hs2))
    refine (mul_le_mul hy0 hp1 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [tsW1_def b c m 0, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
      one_mul, hfm, pow_succ ‖χ₀‖ m]
    field_simp [hm_pos.ne', hR₀.ne']
  -- 3) Nonlinear sum at `j = 0` (`tsRate m 0 ≤ 2 / m` and `√m ≥ 1`)
  have hb4 : ‖∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
      (tsPCoeff b c 0 * tsU b c (m - k) 1)‖ ≤ ((2 * C_nl) / (m : ℝ)) * tsW1 b c m 0 := by
    have hnl := hCnl m (by omega : 5 ≤ m) 0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self] at hnl
    have hrt0 : (C_nl / Real.sqrt (m : ℝ)) * tsRate m 0 ≤ (2 * C_nl) / (m : ℝ) := by
      rw [tsRate_def]
      have hsq_m : Real.sqrt ((m : ℝ) * ((m + 0 : ℕ) : ℝ)) = (m : ℝ) := by
        rw [Nat.add_zero, Real.sqrt_mul_self hm_pos.le]
      rw [hsq_m]
      have hsm_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (by omega))
      have h1 : 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 1 / (m : ℝ) :=
        one_div_le_one_div_of_le hm_pos (le_mul_of_one_le_right hm_pos.le hsm_ge1)
      have h2 : C_nl / Real.sqrt (m : ℝ) ≤ C_nl := div_le_self hCnl_pos.le hsm_ge1
      calc
        (C_nl / Real.sqrt (m : ℝ)) * (1 / (m : ℝ) + 1 / ((m : ℝ) * Real.sqrt (m : ℝ)))
          ≤ C_nl * (1 / (m : ℝ) + 1 / (m : ℝ)) :=
            mul_le_mul h2 (by linarith [h1]) (by positivity) hCnl_pos.le
        _ = (2 * C_nl) / (m : ℝ) := by ring
    exact hnl.trans (mul_le_mul_of_nonneg_right hrt0 hw0_pos.le)
  -- 4) Defect at `j = 0`
  have hb5 := hCdef0 m (by omega : 4 ≤ m)
  rw [div_le_iff₀ hw0_pos, hrec]
  set Z1 := ((2 : ℕ) : ℂ) * tsErrY b c (m - 1) 1
  set Z2 := tsA1TildeCoeff b c 0 * tsErrY b c (m - 1) 0
  set Z3 := tsErrOmega b c m * tsPCoeff b c 1
  set Z4 := ∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
    (tsPCoeff b c 0 * tsU b c (m - k) 1)
  have htri1 := norm_sub_le (Z1 + Z2 + Z3 + Z4) (tsCompDefect b c m 0)
  have htri2 := norm_add_le (Z1 + Z2 + Z3) Z4
  have htri3 := norm_add_le (Z1 + Z2) Z3
  have htri4 := norm_add_le Z1 Z2
  have hcomb : (‖tsErrY b c (m - 1) 1‖ / tsW1 b c (m - 1) 1 + C_0 * ((1 : ℝ) / (m : ℝ))) *
      tsW1 b c m 0 =
      (‖tsErrY b c (m - 1) 1‖ / tsW1 b c (m - 1) 1) * tsW1 b c m 0 +
      ((C_A1 * ‖χ₀‖ * C_tot) / (m : ℝ)) * tsW1 b c m 0 +
      ((C_P * C_tot) / (m : ℝ)) * tsW1 b c m 0 +
      ((2 * C_nl) / (m : ℝ)) * tsW1 b c m 0 +
      (C_def / (m : ℝ)) * tsW1 b c m 0 := by
    dsimp only [C_0]
    ring
  linarith

private theorem twoSingularityEigenvalueAsymptotic_of_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      ((tsEigenvalue b c n : ℂ) - tsOscillatoryAsymptoticTerm b c n) /
        ((Real.Gamma n : ℂ) / (‖tsSingulant₀ b c‖ : ℂ) ^ n))
      atTop (𝓝 0) := by
  have herr : Tendsto (fun n : ℕ ↦
      ((tsEigenvalue b c n : ℂ) - tsOmegaComp b c n) /
        ((Real.Gamma n : ℂ) / (‖tsSingulant₀ b c‖ : ℂ) ^ n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0_shift : Tendsto (fun n : ℕ ↦ ‖tsErrY b c (n - 1) 0‖ / tsW1 b c (n - 1) 0)
        atTop (𝓝 0) :=
      tendsto_tsErrY_zero_div_tsW1 hb hc |>.comp (tendsto_sub_atTop_nat 1)
    refine h0_shift.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have h1 : (tsEigenvalue b c n : ℂ) - tsOmegaComp b c n = -tsErrY b c (n - 1) 0 := by
      rw [← tsErrOmega_def]
      exact tsErrOmega_eq_neg_tsErrY_zero hb hc (by omega : 2 ≤ n)
    have hR₀ : 0 ≤ ‖tsSingulant₀ b c‖ := norm_nonneg _
    have hgn : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))
    have hden_norm : ‖(Real.Gamma (n : ℝ) : ℂ) / (‖tsSingulant₀ b c‖ : ℂ) ^ n‖ =
        tsW1 b c (n - 1) 0 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hgn.le, Complex.norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hR₀, tsW1_zero_j,
        show n - 1 + 1 = n by omega]
    rw [norm_div, h1, norm_neg, hden_norm]
  have hcomp := tendsto_tsOmegaComp_sub_asymptotic hb hc
  have hsum := herr.add hcomp
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [← add_div, sub_add_sub_cancel]

/-- Unconditional large-order eigenvalue asymptotic theorem for the two-singularity problem
(`arXiv:2509.14763`, Section 5.4, `\eqref{ex5:ans}`): for all `b ≠ 0` and `c > 0`,
`ω_n = tsOscillatoryAsymptoticTerm b c n + o(Γ(n) / |χ_0|^n)` as `n → ∞`. -/
theorem twoSingularityEigenvalueAsymptotic {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      ((tsEigenvalue b c n : ℂ) - tsOscillatoryAsymptoticTerm b c n) /
        ((Real.Gamma n : ℂ) / (‖tsSingulant₀ b c‖ : ℂ) ^ n))
      atTop (𝓝 0) := by
  rcases lt_trichotomy b 0 with hneg | rfl | hpos
  · have h := twoSingularityEigenvalueAsymptotic_of_pos (neg_pos.mpr hneg) hc
    refine h.congr fun n ↦ ?_
    rw [tsEigenvalue_neg, tsOscillatoryAsymptoticTerm_neg hb, tsSingulant₀_neg hb,
      Complex.norm_conj]
  · exact absurd rfl hb
  · exact twoSingularityEigenvalueAsymptotic_of_pos hpos hc

end Papers.arxiv_2509_14763
