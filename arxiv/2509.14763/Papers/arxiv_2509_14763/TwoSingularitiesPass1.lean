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

public import Papers.arxiv_2509_14763.TwoSingularitiesPoly

/-!
# Stage 2 Binomial-Degree Descent and Global Bound for Section 5 (`arXiv:2509.14763`)

Completes Pass 1 by descending `K` steps in binomial degree from `exists_tsY_poly_bound` via the
`tsPhi` barrier (`tsY_poly_descent_step`), proving the global `tsW1` majorant
`exists_tsY_global_bound` (`‖tsY b c m j‖ ≤ C_glob * tsW1 b c m j` for all `m ≥ 1, j ≥ 0`) and
the quadratic forcing decay rate `exists_tsNonlinear_rate_bound`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Section 3: Stage 2 Binomial-Degree Descent -> `exists_tsY_global_bound` -/

private lemma p1_fac_ratio_le {m : ℕ} (hm : 5 ≤ m) (j : ℕ) :
    (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) ^ 2) ≤
      4 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) := by
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (by positivity) (mul_pos hm_pos hmj_pos)]
  have hm2_eq : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
  have hm_ge5 : (5 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  rw [hm2_eq]
  have hm_sq : (m : ℝ) ^ 2 ≤ 8 * ((m : ℝ) - 2) ^ 2 := by nlinarith
  have hm_lin : (m : ℝ) ≤ 4 * ((m : ℝ) - 2) ^ 2 := by nlinarith
  have hmj_eq : ((m + j : ℕ) : ℝ) = (m : ℝ) + (j : ℝ) := Nat.cast_add m j
  have hj2_eq : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by
    push_cast
    ring
  rw [hmj_eq, hj2_eq]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma choose_three_le {N k : ℕ} (hk1 : 3 ≤ k) (hk2 : k ≤ N - 3) :
    N.choose 3 ≤ N.choose k := by
  have hmono_half : ∀ r : ℕ, 3 ≤ r → r ≤ N / 2 → N.choose 3 ≤ N.choose r := by
    intro r hr3 hrN
    induction r, hr3 using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih =>
      refine (ih (by omega)).trans ?_
      have hid := Nat.choose_succ_right_eq N s
      have hle : s + 1 ≤ N - s := by omega
      have hm := Nat.mul_le_mul_left (N.choose s) hle
      rw [← hid] at hm
      exact Nat.le_of_mul_le_mul_right hm (by omega)
  by_cases hk_half : k ≤ N / 2
  · exact hmono_half k hk1 hk_half
  · rw [← Nat.choose_symm (by omega : k ≤ N)]
    exact hmono_half (N - k) (by omega) (by omega)

private lemma pm2_fac_ratio_le {m : ℕ} (hm : 5 ≤ m) (j : ℕ) :
    ((((m - 2).factorial : ℕ) : ℝ) * (((j + 3).factorial : ℕ) : ℝ)) /
        (((j + 2 : ℕ) : ℝ) * (((m + j).factorial : ℕ) : ℝ)) ≤
      4 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) := by
  have hnat : (m - 2).factorial * (j + 3).factorial * (m * (m + j)) ≤
      4 * ((j + 2) * (m + j).factorial) := by
    rcases eq_or_ne j 0 with rfl | hj_ne
    · simp only [Nat.zero_add, Nat.add_zero]
      have hf3 : (3 : ℕ).factorial = 6 := by decide
      have hfm : m.factorial = m * (m - 1) * (m - 2).factorial := by
        have hm1 : m = (m - 1) + 1 := by omega
        have hm2 : m - 1 = (m - 2) + 1 := by omega
        conv_lhs => rw [hm1, Nat.factorial_succ, hm2, Nat.factorial_succ]
        rw [← hm2, ← hm1]; ring
      rw [hf3, hfm]
      have hcmp : 6 * m ≤ 8 * (m - 1) := by omega
      calc
        (m - 2).factorial * 6 * (m * m)
          = (6 * m) * (m * (m - 2).factorial) := by ring
        _ ≤ (8 * (m - 1)) * (m * (m - 2).factorial) := Nat.mul_le_mul_right _ hcmp
        _ = 4 * (2 * (m * (m - 1) * (m - 2).factorial)) := by ring
    · have hj1 : 1 ≤ j := by omega
      have hch3 : (m + j).choose 3 ≤ (m + j).choose (m - 2) :=
        choose_three_le (by omega) (by omega)
      have h6ch3 : 6 * (m + j).choose 3 = (m + j) * (m + j - 1) * (m + j - 2) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ m + j by omega)
        have hf3 : (3 : ℕ).factorial = 6 := by decide
        have hfmj : (m + j).factorial =
            (m + j) * (m + j - 1) * (m + j - 2) * (m + j - 3).factorial := by
          have s1 : m + j = (m + j - 1) + 1 := by omega
          have s2 : m + j - 1 = (m + j - 2) + 1 := by omega
          have s3 : m + j - 2 = (m + j - 3) + 1 := by omega
          conv_lhs => rw [s1, Nat.factorial_succ, s2, Nat.factorial_succ, s3, Nat.factorial_succ]
          rw [← s3, ← s2, ← s1]; ring
        rw [hf3, hfmj] at h
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m + j - 3))
        linarith
      have hfmj_id : (m + j).factorial =
          (m + j).choose (m - 2) * (m - 2).factorial * (j + 2).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m - 2 ≤ m + j by omega)
        rw [show m + j - (m - 2) = j + 2 by omega] at h
        exact h.symm
      have hj3_fac : (j + 3).factorial = (j + 3) * (j + 2).factorial := Nat.factorial_succ (j + 2)
      have hcore : 6 * (j + 3) * m * (m + j) ≤ 24 * (j + 2) * (m + j).choose (m - 2) := by
        have ha : 6 * (j + 3) ≤ 4 * (j + 2) * (m + j - 2) := by
          have h1 : 6 * (j + 3) ≤ 16 * (j + 2) := by omega
          have h2 : 4 ≤ m + j - 2 := by omega
          calc
            6 * (j + 3) ≤ 16 * (j + 2) := h1
            _ = 4 * (j + 2) * 4 := by ring
            _ ≤ 4 * (j + 2) * (m + j - 2) := Nat.mul_le_mul_left _ h2
        have hb : m ≤ m + j - 1 := by omega
        calc
          6 * (j + 3) * m * (m + j)
            ≤ (4 * (j + 2) * (m + j - 2)) * (m + j - 1) * (m + j) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
          _ = 4 * (j + 2) * ((m + j) * (m + j - 1) * (m + j - 2)) := by ring
          _ = 24 * (j + 2) * (m + j).choose 3 := by rw [← h6ch3]; ring
          _ ≤ 24 * (j + 2) * (m + j).choose (m - 2) := Nat.mul_le_mul_left _ hch3
      apply Nat.le_of_mul_le_mul_left (c := 6)
      · calc
          6 * ((m - 2).factorial * (j + 3).factorial * (m * (m + j)))
            = (6 * (j + 3) * m * (m + j)) * ((m - 2).factorial * (j + 2).factorial) := by
              rw [hj3_fac]; ring
          _ ≤ (24 * (j + 2) * (m + j).choose (m - 2)) *
                ((m - 2).factorial * (j + 2).factorial) :=
              Nat.mul_le_mul_right _ hcore
          _ = 6 * (4 * ((j + 2) * (m + j).factorial)) := by rw [hfmj_id]; ring
      · omega
  have hden1 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) * (((m + j).factorial : ℕ) : ℝ) := by positivity
  have hden2 : (0 : ℝ) < (m : ℝ) * ((m + j : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [div_le_div_iff₀ hden1 hden2]
  exact_mod_cast hnat

private lemma endpoint_binom_le {m : ℕ} (hm : 3 ≤ m) (d : ℕ) :
    (((1 + (d + 1)).choose 1 : ℕ) : ℝ) * ((((m - 2 + (d + 1)).choose (m - 2) : ℕ)) : ℝ) ≤
      2 * (m : ℝ) * (((m + d).choose m : ℕ) : ℝ) := by
  have h1 : (1 + (d + 1)).choose 1 = d + 2 := by
    rw [Nat.add_comm 1 (d + 1), Nat.choose_one_right]
  have hc_a := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (m - 2) (d + 1))
  rw [Nat.add_sub_cancel_left, show m - 2 + (d + 1) = m - 1 + d by omega] at hc_a
  have hc_b := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m d)
  rw [Nat.add_sub_cancel_left] at hc_b
  have hfac_m : m.factorial = m * (m - 1) * (m - 2).factorial := by
    have s1 : m = (m - 1) + 1 := by omega
    have s2 : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [s1, Nat.factorial_succ, s2, Nat.factorial_succ]
    rw [← s2, ← s1]; ring
  have hfac_md : (m + d).factorial = (m + d) * (m - 1 + d).factorial := by
    conv_lhs => rw [show m + d = (m - 1 + d) + 1 by omega, Nat.factorial_succ]
    rw [show m - 1 + d + 1 = m + d by omega]
  have hnat : (1 + (d + 1)).choose 1 * (m - 2 + (d + 1)).choose (m - 2) ≤
      2 * m * (m + d).choose m := by
    rw [h1, show m - 2 + (d + 1) = m - 1 + d by omega]
    have hF_pos : 0 < m.factorial * (d + 1).factorial := by positivity
    apply Nat.le_of_mul_le_mul_right (c := m.factorial * (d + 1).factorial)
    · calc
        (d + 2) * (m - 1 + d).choose (m - 2) * (m.factorial * (d + 1).factorial)
          = m * ((d + 2) * (m - 1)) *
              ((m - 1 + d).choose (m - 2) * (m - 2).factorial * (d + 1).factorial) := by
            rw [hfac_m]; ring
        _ = m * ((d + 2) * (m - 1)) * (m - 1 + d).factorial := by rw [hc_a]
        _ ≤ m * (2 * (d + 1) * (m + d)) * (m - 1 + d).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m
              (Nat.mul_le_mul (by omega : d + 2 ≤ 2 * (d + 1)) (by omega : m - 1 ≤ m + d)))
        _ = 2 * m * (d + 1) * (m + d).factorial := by rw [hfac_md]; ring
        _ = 2 * m * (m + d).choose m * (m.factorial * (d + 1).factorial) := by
            rw [Nat.factorial_succ d, ← hc_b]; ring
    · exact hF_pos
  exact_mod_cast hnat

/-- Quadratic sum bound at descent step `d` (`m ≥ 5`), reducing degree from `d + 1` to `d`. -/
theorem nonlinear_sum_descent_bound {b c C_P C_P2 C_prev : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hCP_pos : 0 < C_P) (hCP2_pos : 0 < C_P2) (hCprev_pos : 0 < C_prev)
    (hCP : ∀ r : ℕ,
      ‖tsPCoeff b c r‖ ≤ C_P / (Real.sqrt ((r : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ r))
    (hCP2 : ∀ r : ℕ, ‖tsP2InvCoeff b c r‖ ≤ C_P2 / ‖tsSingulant₀ b c‖ ^ r)
    (d : ℕ)
    (hy_prev : ∀ n : ℕ, 1 ≤ n → ∀ q : ℕ,
      ‖tsY b c n q‖ ≤ C_prev * (((n + (d + 1)).choose n : ℕ) : ℝ) * tsW1 b c n q)
    {m : ℕ} (hm : 5 ≤ m) (j : ℕ) :
    ‖∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
      ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖ ≤
      ((2 * C_P * C_P2 * C_prev ^ 2 * (24 * (d : ℝ) + 88)) / ((m + j : ℕ) : ℝ)) *
        (((m + d).choose m : ℕ) : ℝ) * tsW1 b c m j := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos := tsW1_pos hb.ne' hc m j
  refine (norm_sum_le _ _).trans ?_
  -- Pointwise bound on each `k ∈ Icc 2 (m - 1)`
  have hterm_raw : ∀ k ∈ Finset.Icc 2 (m - 1),
      ‖(tsEigenvalue b c k : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖ ≤
      (2 * C_P * C_P2 * C_prev ^ 2 * tsW1 b c m j) *
        (((((k - 1).factorial : ℕ) : ℝ) * ((((m - k) + j + 2).factorial : ℕ) : ℝ)) /
          (((j + 2 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ^ 2 * (((m + j).factorial : ℕ) : ℝ)) *
          (((((k - 1) + (d + 1)).choose (k - 1) : ℕ) : ℝ) *
            ((((m - k) + (d + 1)).choose (m - k) : ℕ) : ℝ))) := by
    intro k hk
    obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
    set p := k - 1
    set n := m - k
    have hp1 : 1 ≤ p := by dsimp only [p]; omega
    have hn1 : 1 ≤ n := by dsimp only [n]; omega
    rw [norm_mul]
    have h_om : (tsEigenvalue b c k : ℂ) = -tsY b c p 0 := by
      simpa [show p + 1 = k by dsimp only [p]; omega] using
        tsEigenvalue_eq_neg_tsY_zero hb hc hp1
    rw [h_om, norm_neg]
    have hyp := hy_prev p hp1 0
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [tsW1_def b c p 0, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one,
      Nat.cast_one, one_mul] at hyp
    have hconv := tsPCoeff_conv_bound_of_tsY_bound hb.ne' hc hCP_pos hCP2_pos.le
      (mul_nonneg hCprev_pos.le (Nat.cast_nonneg _)) hCP hCP2
      (tsU_succ_eq_conv hb hc n) hn1 (hy_prev n hn1) j
    rw [hχ'] at hconv
    refine (mul_le_mul hyp hconv (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [tsW1_def b c m j, hχ']
    have hp_pow : ‖χ₀‖ ^ (p + 1) * ‖χ₀‖ ^ (n + j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
      rw [← pow_add, show (p + 1) + (n + j + 1) = m + j + 1 by dsimp only [p, n]; omega]
    have hj2f : (((j + 2).factorial : ℕ) : ℝ) =
        ((j + 2 : ℕ) : ℝ) * (((j + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hj2f]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj2_ne : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj1f_ne : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfmj_ne : (((m + j).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Nat.add_zero]
    rw [← hp_pow]
    field_simp [hR₀.ne', hn_ne, hj2_ne, hj1f_ne, hfmj_ne]
  set F_raw : ℕ → ℝ := fun k ↦
    (((((k - 1).factorial : ℕ) : ℝ) * ((((m - k) + j + 2).factorial : ℕ) : ℝ)) /
      (((j + 2 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ^ 2 * (((m + j).factorial : ℕ) : ℝ)) *
      (((((k - 1) + (d + 1)).choose (k - 1) : ℕ) : ℝ) *
        ((((m - k) + (d + 1)).choose (m - k) : ℕ) : ℝ)))
  have hsp1 : Finset.Icc 2 (m - 1) = insert 2 (insert (m - 1) (Finset.Icc 3 (m - 2))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_F : ∑ k ∈ Finset.Icc 2 (m - 1), F_raw k ≤
      ((24 * (d : ℝ) + 88) / ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) := by
    rw [hsp1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    -- 1) `k = 2`
    have hk2_bd : F_raw 2 ≤ (8 / ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) := by
      dsimp only [F_raw]
      rw [show 2 - 1 = 1 by omega, Nat.factorial_one, Nat.cast_one, one_mul,
        show (m - 2) + j + 2 = m + j by omega]
      have h1 : (((m + j).factorial : ℕ) : ℝ) /
          (((j + 2 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) ^ 2 * (((m + j).factorial : ℕ) : ℝ)) =
          1 / (((j + 2 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) ^ 2) := by
        have hfmj_ne : (((m + j).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfmj_ne]
      rw [h1]
      exact (mul_le_mul (p1_fac_ratio_le hm j) (endpoint_binom_le (by omega) d)
        (by positivity) (by positivity)).trans_eq (by field_simp [hm_pos.ne', hmj_pos.ne']; ring)
    -- 2) `k = m - 1`
    have hkm1_bd : F_raw (m - 1) ≤ (8 / ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) := by
      dsimp only [F_raw]
      rw [show m - 1 - 1 = m - 2 by omega, show m - (m - 1) = 1 by omega,
        Nat.cast_one, one_pow, mul_one, show 1 + j + 2 = j + 3 by omega,
        mul_comm ((((m - 2 + (d + 1)).choose (m - 2) : ℕ) : ℝ))]
      exact (mul_le_mul (pm2_fac_ratio_le hm j) (endpoint_binom_le (by omega) d)
        (by positivity) (by positivity)).trans_eq (by field_simp [hm_pos.ne', hmj_pos.ne']; ring)
    -- 3) Middle `k ∈ Icc 3 (m - 2)`
    have hmid_bd : ∑ k ∈ Finset.Icc 3 (m - 2), F_raw k ≤
        ((24 * ((d + 3 : ℕ) : ℝ)) / ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) := by
      set N := m - 1 + 2 * (d + 1)
      have ht_mid : ∀ k ∈ Finset.Icc 3 (m - 2), F_raw k ≤
          ((4 / ((m + j : ℕ) : ℝ)) * (N.choose (d + 1) : ℝ) *
            (((m - 1 + (d + 1)).choose (m - 1) : ℕ) : ℝ)) *
            ((1 : ℝ) / (N.choose ((k - 1) + (d + 1)) : ℝ)) := by
        intro k hk
        obtain ⟨hk3, hkm2⟩ := Finset.mem_Icc.mp hk
        set p := k - 1
        have hp1 : 1 ≤ p := by dsimp only [p]; omega
        have hpm : p ≤ m - 2 := by dsimp only [p]; omega
        have hmk : m - k = m - 1 - p := by dsimp only [p]; omega
        dsimp only [F_raw]
        rw [hmk]
        have hf := nonlinear_fac_ratio_le (by omega : 3 ≤ m) hp1 hpm j
        have hb_eq := binom_prod_div_choose_eq (by omega : 3 ≤ m) hp1 hpm (d + 1)
        exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq (by
          calc
            (4 / (((m + j : ℕ) : ℝ) * (((m - 1).choose p : ℕ) : ℝ))) *
                ((((p + (d + 1)).choose p : ℕ) : ℝ) *
                  ((((m - 1 - p) + (d + 1)).choose (m - 1 - p) : ℕ) : ℝ))
              = (4 / ((m + j : ℕ) : ℝ)) *
                  (((((p + (d + 1)).choose p : ℕ) : ℝ) *
                    ((((m - 1 - p) + (d + 1)).choose (m - 1 - p) : ℕ) : ℝ)) /
                    (((m - 1).choose p : ℕ) : ℝ)) := by ring
            _ = (4 / ((m + j : ℕ) : ℝ)) *
                  (((N.choose (d + 1) : ℝ) / (N.choose (p + (d + 1)) : ℝ)) *
                    (((m - 1 + (d + 1)).choose (m - 1) : ℕ) : ℝ)) := by rw [hb_eq]
            _ = ((4 / ((m + j : ℕ) : ℝ)) * (N.choose (d + 1) : ℝ) *
                  (((m - 1 + (d + 1)).choose (m - 1) : ℕ) : ℝ)) *
                  ((1 : ℝ) / (N.choose (p + (d + 1)) : ℝ)) := by ring)
      have hbij : ∑ k ∈ Finset.Icc 3 (m - 2), (1 : ℝ) / (N.choose ((k - 1) + (d + 1)) : ℝ) =
          ∑ q ∈ Finset.Icc (d + 3) (N - (d + 3)), (1 : ℝ) / (N.choose q : ℝ) := by
        refine Finset.sum_bij (fun k _ ↦ (k - 1) + (d + 1)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; dsimp only [N]; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro q hq; rw [Finset.mem_Icc] at hq
          exact ⟨q - d, Finset.mem_Icc.mpr ⟨by omega, by dsimp only [N] at hq; omega⟩, by omega⟩
        · intros; rfl
      have hinv := sum_inv_choose_Icc_le (N := N) (r := d + 3) (by omega)
        (by dsimp only [N]; omega)
      rw [show d + 3 - 1 = d + 2 by omega] at hinv
      have hch_simplify : (N.choose (d + 1) : ℝ) * (((m - 1 + (d + 1)).choose (m - 1) : ℕ) : ℝ) /
          (N.choose (d + 2) : ℝ) ≤ 2 * (((m + d).choose m : ℕ) : ℝ) := by
        have hr1 := Nat.choose_succ_right_eq N (d + 1)
        rw [show N - (d + 1) = m + d by dsimp only [N]; omega] at hr1
        have hr2 := Nat.choose_succ_right_eq (m + d) (m - 1)
        rw [show m - 1 + 1 = m by omega, show m + d - (m - 1) = d + 1 by omega] at hr2
        have hm1d : m - 1 + (d + 1) = m + d := by omega
        rw [hm1d]
        have hd2_pos : (0 : ℝ) < (N.choose (d + 2) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by dsimp only [N]; omega))
        rw [div_le_iff₀ hd2_pos]
        have hnat_ineq : N.choose (d + 1) * (m + d).choose (m - 1) ≤
            2 * (m + d).choose m * N.choose (d + 2) := by
          apply Nat.le_of_mul_le_mul_right (c := (d + 2) * (d + 1))
          · calc
              N.choose (d + 1) * (m + d).choose (m - 1) * ((d + 2) * (d + 1))
                = (N.choose (d + 1) * (d + 2)) *
                    ((m + d).choose (m - 1) * (d + 1)) := by ring
              _ = N.choose (d + 1) * (d + 2) * ((m + d).choose m * m) := by rw [hr2]
              _ ≤ N.choose (d + 1) * (2 * (d + 1)) * ((m + d).choose m * (m + d)) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : d + 2 ≤ 2 * (d + 1)))
                    (Nat.mul_le_mul_left _ (Nat.le_add_right m d))
              _ = 2 * (m + d).choose m * (N.choose (d + 1) * (m + d)) * (d + 1) := by ring
              _ = 2 * (m + d).choose m * (N.choose (d + 2) * (d + 2)) * (d + 1) := by rw [← hr1]
              _ = 2 * (m + d).choose m * N.choose (d + 2) * ((d + 2) * (d + 1)) := by ring
          · positivity
        exact_mod_cast hnat_ineq
      calc
        ∑ k ∈ Finset.Icc 3 (m - 2), F_raw k
          ≤ ((4 / ((m + j : ℕ) : ℝ)) * (N.choose (d + 1) : ℝ) *
              (((m - 1 + (d + 1)).choose (m - 1) : ℕ) : ℝ)) *
              ((3 * ((d + 3 : ℕ) : ℝ)) / (N.choose (d + 2) : ℝ)) := by
            refine ((Finset.sum_le_sum ht_mid).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
            rw [hbij]
            exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = ((12 * ((d + 3 : ℕ) : ℝ)) / ((m + j : ℕ) : ℝ)) *
              ((N.choose (d + 1) : ℝ) * (((m - 1 + (d + 1)).choose (m - 1) : ℕ) : ℝ) /
                (N.choose (d + 2) : ℝ)) := by ring
        _ ≤ ((12 * ((d + 3 : ℕ) : ℝ)) / ((m + j : ℕ) : ℝ)) *
              (2 * (((m + d).choose m : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hch_simplify (by positivity)
        _ = ((24 * ((d + 3 : ℕ) : ℝ)) / ((m + j : ℕ) : ℝ)) *
              (((m + d).choose m : ℕ) : ℝ) := by ring
    have hcomb_all : (8 / ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) +
        (8 / ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) +
        ((24 * ((d + 3 : ℕ) : ℝ)) / ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) =
        ((24 * (d : ℝ) + 88) / ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  exact ((Finset.sum_le_sum hterm_raw).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hsum_F (by positivity)).trans_eq (by ring))

/-- Single binomial-degree descent step `d + 1 ↦ d` (`m ≥ 1, j ≥ 0`). -/
theorem tsY_poly_descent_step {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (d : ℕ)
    (hprev : ∃ C_prev > 0, ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
      ‖tsY b c m j‖ ≤ C_prev * (((m + (d + 1)).choose m : ℕ) : ℝ) * tsW1 b c m j) :
    ∃ C_curr > 0, ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
      ‖tsY b c m j‖ ≤ C_curr * (((m + d).choose m : ℕ) : ℝ) * tsW1 b c m j := by
  obtain ⟨C_prev, hCprev_pos, hy_prev⟩ := hprev
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_Q0, hCQ0_pos, hCQ0⟩ := exists_tsQ0_coeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_P2, hCP2_pos, hCP2⟩ := exists_tsP2InvCoeff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  set B₁ : ℝ := 160 * C_A1 * ‖χ₀‖ + 16 * C_P + 16
  have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  set K_sub : ℝ := (8 * C_Q0 * C_P2 * ‖χ₀‖ + 2 * C_P) * Real.exp (B₁ + 1)
  have hKsub_pos : 0 < K_sub := by dsimp only [K_sub]; positivity
  set M_0 : ℕ := max (Nat.ceil (2 * B₁ + 8) + 1) (Nat.ceil ((16 * K_sub) ^ 2) + 8)
  have hM0_ge8 : 8 ≤ M_0 :=
    (by omega : 8 ≤ Nat.ceil ((16 * K_sub) ^ 2) + 8).trans (le_max_right _ _)
  set K_nl : ℝ := 2 * C_P * C_P2 * C_prev ^ 2 * (24 * (d : ℝ) + 88) * Real.exp 1
  have hKnl_pos : 0 < K_nl := by dsimp only [K_nl]; positivity
  set C_phi : ℝ := max (C_prev * (M_0 : ℝ) * Real.exp 1) (16 * K_nl + 1)
  have hCphi_pos : 0 < C_phi := lt_max_of_lt_right (by positivity)
  -- Prove `tsPhi`-weighted bound for all `m ≥ 1, j ≥ 0` by strong induction on `m`
  have h_phi_all : ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
      ‖tsY b c m j‖ ≤ C_phi * (((m + d).choose m : ℕ) : ℝ) * tsPhi B₁ m j * tsW1 b c m j := by
    intro m hm
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro j
      have hphi_pos := tsPhi_pos B₁ m j
      have hw_pos := tsW1_pos hb.ne' hc m j
      by_cases hm_lt : m < M_0
      · -- Base `1 ≤ m < M_0`: `(m + d + 1).choose m ≤ M_0 * (m + d).choose m`
        have hch_le : (((m + (d + 1)).choose m : ℕ) : ℝ) ≤
            (M_0 : ℝ) * (((m + d).choose m : ℕ) : ℝ) := by
          have hs : (m + (d + 1)) * (m + d).choose m = (m + (d + 1)).choose m * (d + 1) := by
            have hc1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m d)
            rw [Nat.add_sub_cancel_left] at hc1
            have hc2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m (d + 1))
            rw [Nat.add_sub_cancel_left, Nat.factorial_succ d] at hc2
            have hfmd : (m + (d + 1)).factorial = (m + (d + 1)) * (m + d).factorial := by
              conv_lhs => rw [show m + (d + 1) = (m + d) + 1 by omega, Nat.factorial_succ]
              rw [show (m + d) + 1 = m + (d + 1) by omega]
            apply Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos m) (Nat.factorial_pos d))
            calc
              (m + (d + 1)) * (m + d).choose m * (m.factorial * d.factorial)
                = (m + (d + 1)) * ((m + d).choose m * m.factorial * d.factorial) := by ring
              _ = (m + (d + 1)).factorial := by rw [hc1, ← hfmd]
              _ = (m + (d + 1)).choose m * m.factorial * ((d + 1) * d.factorial) := hc2.symm
              _ = (m + (d + 1)).choose m * (d + 1) * (m.factorial * d.factorial) := by ring
          have hnat : (m + (d + 1)).choose m ≤ M_0 * (m + d).choose m := by
            apply Nat.le_of_mul_le_mul_right (c := d + 1)
            · calc
                (m + (d + 1)).choose m * (d + 1)
                  = (m + (d + 1)) * (m + d).choose m := hs.symm
                _ ≤ (M_0 * (d + 1)) * (m + d).choose m :=
                    Nat.mul_le_mul_right _ (by nlinarith)
                _ = M_0 * (m + d).choose m * (d + 1) := by ring
            · omega
          exact_mod_cast hnat
        have h1_phi : 1 ≤ Real.exp 1 * tsPhi B₁ m j := by
          have hb_phi := (tsPhi_bounds hB₁_pos.le hm j).1
          have hm_e := mul_le_mul_of_nonneg_left hb_phi (Real.exp_pos 1).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm_e
        calc
          ‖tsY b c m j‖
            ≤ C_prev * (((m + (d + 1)).choose m : ℕ) : ℝ) * tsW1 b c m j := hy_prev m hm j
          _ ≤ C_prev * ((M_0 : ℝ) * (((m + d).choose m : ℕ) : ℝ)) *
                ((Real.exp 1 * tsPhi B₁ m j) * tsW1 b c m j) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hch_le hCprev_pos.le)
                (le_mul_of_one_le_left (tsW1_pos hb.ne' hc m j).le h1_phi)
                (tsW1_pos hb.ne' hc m j).le (by positivity)
          _ = (C_prev * (M_0 : ℝ) * Real.exp 1) * (((m + d).choose m : ℕ) : ℝ) *
                tsPhi B₁ m j * tsW1 b c m j := by ring
          _ ≤ C_phi * (((m + d).choose m : ℕ) : ℝ) * tsPhi B₁ m j * tsW1 b c m j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
                (tsPhi_pos _ _ _).le) (tsW1_pos hb.ne' hc m j).le
      · -- Inductive step `m ≥ M_0 ≥ 8`
        have hm_ge : M_0 ≤ m := le_of_not_gt hm_lt
        have hm8 : 8 ≤ m := hM0_ge8.trans hm_ge
        have hm_2B : 2 * B₁ + 8 ≤ (m : ℝ) := by
          have h1 : 2 * B₁ + 8 ≤ (Nat.ceil (2 * B₁ + 8) : ℝ) := Nat.le_ceil _
          have h2 : ((Nat.ceil (2 * B₁ + 8) + 1 : ℕ) : ℝ) ≤ (M_0 : ℝ) :=
            Nat.cast_le.mpr (le_max_left _ _)
          have h3 : (M_0 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
          push_cast at h2; linarith
        have hsub_small : K_sub / Real.sqrt (m : ℝ) ≤ 1 / 16 := by
          have h1 : (16 * K_sub) ^ 2 ≤ (Nat.ceil ((16 * K_sub) ^ 2) : ℝ) := Nat.le_ceil _
          have h2 : ((Nat.ceil ((16 * K_sub) ^ 2) + 8 : ℕ) : ℝ) ≤ (m : ℝ) :=
            Nat.cast_le.mpr ((le_max_right _ _).trans hm_ge)
          push_cast at h2
          have hsq : 16 * K_sub ≤ Real.sqrt (m : ℝ) :=
            (Real.sqrt_sq (by positivity : 0 ≤ 16 * K_sub)).symm.trans_le
              (Real.sqrt_le_sqrt (by linarith))
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
          linarith
        rw [tsY_recurrence_tsQ0 hb hc (by omega : 2 ≤ m) j]
        set B_m : ℝ := C_phi * (((m + d).choose m : ℕ) : ℝ)
        have hBm_pos : 0 < B_m :=
          mul_pos hCphi_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m d)))
        have hch_mono : ((((m - 1 + d).choose (m - 1) : ℕ)) : ℝ) ≤
            (((m + d).choose m : ℕ) : ℝ) := by
          have h : (m + d).choose m = (m - 1 + d).choose (m - 1) + (m - 1 + d).choose m := by
            conv_lhs => rw [show m + d = (m - 1 + d) + 1 by omega,
              show m = (m - 1) + 1 by omega, Nat.choose_succ_succ]
            rw [Nat.succ_eq_add_one, show m - 1 + 1 = m by omega]
          exact_mod_cast (show (m - 1 + d).choose (m - 1) ≤ (m + d).choose m by omega)
        have hih_phi : ∀ q : ℕ,
            ‖tsY b c (m - 1) q‖ ≤ B_m * tsPhi B₁ (m - 1) q * tsW1 b c (m - 1) q := fun q ↦
          (ih (m - 1) (by omega) (by omega) q).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hch_mono hCphi_pos.le) (tsPhi_pos _ _ _).le)
              (tsW1_pos hb.ne' hc _ _).le)
        have hih_flat : ∀ q : ℕ,
            ‖tsY b c (m - 1) q‖ ≤ (B_m * Real.exp B₁) * tsW1 b c (m - 1) q := fun q ↦
          (hih_phi q).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (tsPhi_bounds hB₁_pos.le (by omega) q).2 hBm_pos.le)
            (tsW1_pos hb.ne' hc _ _).le)
        -- 1. Transport `(j + 2) * tsY (m - 1) (j + 1)`
        have ht_tr : ‖((j + 2 : ℕ) : ℂ) * tsY b c (m - 1) (j + 1)‖ ≤
            (1 - (B₁ / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) -
              (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ))) *
              (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
          rw [norm_mul, Complex.norm_natCast]
          have htr_phi := tsPhi_transport_le hB₁_pos.le (by omega : 2 ≤ m) (by linarith) j
          calc
            ((j + 2 : ℕ) : ℝ) * ‖tsY b c (m - 1) (j + 1)‖
              ≤ ((j + 2 : ℕ) : ℝ) * (B_m * tsPhi B₁ (m - 1) (j + 1) *
                  tsW1 b c (m - 1) (j + 1)) :=
                mul_le_mul_of_nonneg_left (hih_phi (j + 1)) (Nat.cast_nonneg _)
            _ = B_m * tsPhi B₁ (m - 1) (j + 1) * tsW1 b c m j := by
                rw [← tsW1_transport b c (by omega : 1 ≤ m) j]; ring
            _ ≤ (1 - (B₁ / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) -
                  (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ))) *
                  (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
                have hm := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left htr_phi hBm_pos.le) (tsW1_pos hb.ne' hc m j).le
                linarith
        -- 2. `tsA1Tilde` sum
        have ht_a1 : ‖∑ r ∈ Finset.range (j + 1),
            tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)‖ ≤
            ((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) *
              (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
          refine (norm_sum_le _ _).trans ?_
          have ht_r : ∀ r ∈ Finset.range (j + 1),
              ‖tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)‖ ≤
                B_m * (‖tsA1TildeCoeff b c r‖ * tsPhi B₁ (m - 1) (j - r) *
                  tsW1 b c (m - 1) (j - r)) := fun r _ ↦ by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_left (hih_phi (j - r)) (norm_nonneg _)).trans_eq (by ring)
          exact ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
            ((mul_le_mul_of_nonneg_left
              (tsA1Tilde_plain_phi_conv_bound hb.ne' hc hCA1_pos hB₁_pos.le hCA1
                (by omega) (by linarith) j) hBm_pos.le).trans_eq (by ring))
        -- 3. `tsQ0` sum
        have ht_q0 : ‖∑ r ∈ Finset.range (j + 1),
            tsTaylorCoeff (tsQ0 b c) r * tsU b c (m - 1) (j - r + 1)‖ ≤
            (((8 * C_Q0 * C_P2 * ‖χ₀‖ * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) *
              (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
          have hq := tsQ0_conv_bound_of_tsY_bound hb hc hCQ0_pos.le hCP2_pos.le
            (by positivity) hCQ0 hCP2 (tsU_succ_eq_conv hb hc (m - 1)) (by omega) hih_flat j
          have hm1_sq : (m : ℝ) ^ 2 ≤ 4 * ((m - 1 : ℕ) : ℝ) ^ 2 := by
            have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
            rw [hm1_eq]; nlinarith
          have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) ^ 2 := by
            have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
            have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          have hrat : (2 * C_Q0 * C_P2 * ‖χ₀‖) / ((m - 1 : ℕ) : ℝ) ^ 2 ≤
              (8 * C_Q0 * C_P2 * ‖χ₀‖) * (1 / (m : ℝ) ^ 2) := by
            rw [mul_one_div, div_le_div_iff₀ hm1_pos hm_pos]
            have hm_c := mul_le_mul_of_nonneg_left hm1_sq
              (show 0 ≤ 2 * C_Q0 * C_P2 * ‖χ₀‖ by positivity)
            linarith
          have hexp_b : Real.exp B₁ ≤ Real.exp (B₁ + 1) * tsPhi B₁ m j := by
            have hb_phi := (tsPhi_bounds hB₁_pos.le (by omega : 1 ≤ m) j).1
            have hm_e := mul_le_mul_of_nonneg_left hb_phi (Real.exp_pos (B₁ + 1)).le
            rwa [← Real.exp_add, show B₁ + 1 + -1 = B₁ by ring] at hm_e
          have hsq_rt := inv_sq_le_tsRate (by omega : 1 ≤ m) j
          have hrt_pos := tsRate_pos (by omega : 1 ≤ m) j
          have hχ' : tsSingulant₀ b c = χ₀ := rfl
          rw [hχ'] at hq
          calc
            ‖∑ r ∈ Finset.range (j + 1),
                tsTaylorCoeff (tsQ0 b c) r * tsU b c (m - 1) (j - r + 1)‖
              ≤ ((8 * C_Q0 * C_P2 * ‖χ₀‖) * ((1 / Real.sqrt (m : ℝ)) * tsRate m j)) *
                  (B_m * (Real.exp (B₁ + 1) * tsPhi B₁ m j)) * tsW1 b c m j :=
                hq.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul (hrat.trans (mul_le_mul_of_nonneg_left hsq_rt (by positivity)))
                    (mul_le_mul_of_nonneg_left hexp_b hBm_pos.le) (by positivity) (by positivity))
                  (tsW1_pos hb.ne' hc m j).le)
            _ = (((8 * C_Q0 * C_P2 * ‖χ₀‖ * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) *
                  tsRate m j) * (B_m * tsPhi B₁ m j * tsW1 b c m j) := by ring
        -- 4. `tsEigenvalue b c m * tsPCoeff b c (j + 1)` (split `j = 0` vs `j ≥ 1`!)
        have ht_om : ‖(tsEigenvalue b c m : ℂ) * tsPCoeff b c (j + 1)‖ ≤
            ((C_P / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) +
              ((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) *
              (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
          have h_om : (tsEigenvalue b c m : ℂ) = -tsY b c (m - 1) 0 := by
            simpa [show m - 1 + 1 = m by omega] using
              tsEigenvalue_eq_neg_tsY_zero hb hc (by omega : 1 ≤ m - 1)
          rw [h_om, norm_mul, norm_neg]
          have hp_pl : ‖tsPCoeff b c (j + 1)‖ ≤ C_P / ‖χ₀‖ ^ (j + 1) := by
            have hsq : 1 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) := by
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
                  Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
            exact (hCP (j + 1)).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ (j + 1))
              (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq))
          rcases eq_or_ne j 0 with rfl | hj_ne
          · -- `j = 0`: `tsPhi B₁ (m - 1) 0 ≤ tsPhi B₁ m 0`!
            have hy0 := hih_phi 0
            have hphi_m1_pos := tsPhi_pos B₁ (m - 1) 0
            have hphi0 := tsPhi_pred_le hB₁_pos.le (by omega : 2 ≤ m) 0
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def b c (m - 1) 0, hχ'] at hy0
            simp only [Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul,
              show m - 1 + 1 = m by omega] at hy0
            have hprod := mul_le_mul hy0 hp_pl (norm_nonneg _) (by positivity)
            have h1 : (B_m * tsPhi B₁ (m - 1) 0 * ((((m - 1).factorial : ℕ) : ℝ) / ‖χ₀‖ ^ m)) *
                (C_P / ‖χ₀‖ ^ 1) ≤
                (C_P / Real.sqrt ((m : ℝ) * ((m + 0 : ℕ) : ℝ))) *
                  (B_m * tsPhi B₁ m 0 * tsW1 b c m 0) := by
              have hfm : (m.factorial : ℝ) = (m : ℝ) * (((m - 1).factorial : ℕ) : ℝ) := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
                rw [show m - 1 + 1 = m by omega, Nat.cast_mul]
              have hsq_m : Real.sqrt ((m : ℝ) * ((m + 0 : ℕ) : ℝ)) = (m : ℝ) := by
                rw [Nat.add_zero, Real.sqrt_mul_self hm_pos.le]
              rw [hsq_m, tsW1_def b c m 0, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one,
                Nat.cast_one, one_mul, hfm]
              refine (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hphi0 hBm_pos.le) (by positivity))
                (by positivity)).trans_eq ?_
              rw [pow_succ ‖χ₀‖ m, pow_one]; field_simp [hm_pos.ne', hR₀.ne']
            have hextra : 0 ≤ (((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) *
                tsRate m 0) * (B_m * tsPhi B₁ m 0 * tsW1 b c m 0) := by
              have := tsRate_pos (by omega : 1 ≤ m) 0
              have := tsPhi_pos B₁ m 0
              have := tsW1_pos hb.ne' hc m 0
              positivity
            linarith [hprod.trans h1, show ((C_P / Real.sqrt ((m : ℝ) * ((m + 0 : ℕ) : ℝ))) +
              ((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m 0) *
              (B_m * tsPhi B₁ m 0 * tsW1 b c m 0) =
              (C_P / Real.sqrt ((m : ℝ) * ((m + 0 : ℕ) : ℝ))) *
                (B_m * tsPhi B₁ m 0 * tsW1 b c m 0) +
              (((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m 0) *
                (B_m * tsPhi B₁ m 0 * tsW1 b c m 0) by ring]
          · -- `j ≥ 1`: `factorial_sub_one_le_div_sq` gives `2 / m^2 ≤ (2 / √m) * tsRate m j`!
            have hj1 : 1 ≤ j := by omega
            have hy0 := hih_flat 0
            have hexp_b : Real.exp B₁ ≤ Real.exp (B₁ + 1) * tsPhi B₁ m j := by
              have hb_phi := (tsPhi_bounds hB₁_pos.le (by omega : 1 ≤ m) j).1
              have hm_e := mul_le_mul_of_nonneg_left hb_phi (Real.exp_pos (B₁ + 1)).le
              rwa [← Real.exp_add, show B₁ + 1 + -1 = B₁ by ring] at hm_e
            have hf_sq := factorial_sub_one_le_div_sq (by omega : 2 ≤ m) hj1
            have hsq_rt := inv_sq_le_tsRate (by omega : 1 ≤ m) j
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def b c (m - 1) 0, hχ'] at hy0
            simp only [Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul,
              show m - 1 + 1 = m by omega] at hy0
            have hprod := mul_le_mul hy0 hp_pl (norm_nonneg _) (by positivity)
            have h1 : (B_m * Real.exp B₁ * ((((m - 1).factorial : ℕ) : ℝ) / ‖χ₀‖ ^ m)) *
                (C_P / ‖χ₀‖ ^ (j + 1)) ≤
                (((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) *
                  (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
              have ha : (B_m * Real.exp B₁ * ((((m - 1).factorial : ℕ) : ℝ) / ‖χ₀‖ ^ m)) *
                  (C_P / ‖χ₀‖ ^ (j + 1)) =
                  (C_P * B_m / ‖χ₀‖ ^ (m + j + 1)) * Real.exp B₁ *
                    (((m - 1).factorial : ℕ) : ℝ) := by
                have hp : ‖χ₀‖ ^ m * ‖χ₀‖ ^ (j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
                  rw [← pow_add, show m + (j + 1) = m + j + 1 by omega]
                rw [← hp]; field_simp [hR₀.ne']
              rw [ha]
              calc
                (C_P * B_m / ‖χ₀‖ ^ (m + j + 1)) * Real.exp B₁ * (((m - 1).factorial : ℕ) : ℝ)
                  ≤ (C_P * B_m / ‖χ₀‖ ^ (m + j + 1)) * (Real.exp (B₁ + 1) * tsPhi B₁ m j) *
                      ((2 / (m : ℝ) ^ 2) *
                        ((((m + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ))) :=
                    mul_le_mul
                      (mul_le_mul_of_nonneg_left hexp_b (by positivity)) hf_sq
                      (by positivity) (by positivity)
                _ = (2 * C_P * Real.exp (B₁ + 1)) * (1 / (m : ℝ) ^ 2) *
                      (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
                    rw [tsW1_def b c m j, hχ']
                    have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
                      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                    field_simp [hR₀.ne', hj1f]
                _ ≤ (2 * C_P * Real.exp (B₁ + 1)) * ((1 / Real.sqrt (m : ℝ)) * tsRate m j) *
                      (B_m * tsPhi B₁ m j * tsW1 b c m j) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsq_rt (by positivity))
                      (mul_nonneg (mul_nonneg hBm_pos.le (tsPhi_pos _ _ _).le)
                        (tsW1_pos hb.ne' hc m j).le)
                _ = (((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) *
                      (B_m * tsPhi B₁ m j * tsW1 b c m j) := by ring
            have hextra : 0 ≤ (C_P / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) *
                (B_m * tsPhi B₁ m j * tsW1 b c m j) :=
              mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hBm_pos.le
                (tsPhi_pos _ _ _).le) (tsW1_pos hb.ne' hc m j).le)
            linarith [hprod.trans h1, show ((C_P / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) +
              ((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) *
              (B_m * tsPhi B₁ m j * tsW1 b c m j) =
              (C_P / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) *
                (B_m * tsPhi B₁ m j * tsW1 b c m j) +
              (((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) *
                (B_m * tsPhi B₁ m j * tsW1 b c m j) by ring]
        -- 5. Nonlinear sum (bounded using ALREADY-KNOWN `hy_prev`, independent of `C_phi`!)
        have ht_nl : ‖∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
            ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖ ≤
            ((1 / 16) * tsRate m j) * (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
          have hnl := nonlinear_sum_descent_bound hb hc hCP_pos hCP2_pos hCprev_pos
            hCP hCP2 d hy_prev (by omega : 5 ≤ m) j
          have h1_phi : 1 ≤ Real.exp 1 * tsPhi B₁ m j := by
            have hb_phi := (tsPhi_bounds hB₁_pos.le (by omega : 1 ≤ m) j).1
            have hm_e := mul_le_mul_of_nonneg_left hb_phi (Real.exp_pos 1).le
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm_e
          have hrt := inv_add_le_tsRate (by omega : 1 ≤ m) j
          have hCphi_ge : 16 * K_nl ≤ C_phi :=
            (by linarith : 16 * K_nl ≤ 16 * K_nl + 1).trans (le_max_right _ _)
          have hnl2 : ((2 * C_P * C_P2 * C_prev ^ 2 * (24 * (d : ℝ) + 88)) /
              ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) * tsW1 b c m j ≤
              (K_nl * tsRate m j) * (((m + d).choose m : ℕ) : ℝ) *
                tsPhi B₁ m j * tsW1 b c m j := by
            have ha : ((2 * C_P * C_P2 * C_prev ^ 2 * (24 * (d : ℝ) + 88)) /
                ((m + j : ℕ) : ℝ)) * (((m + d).choose m : ℕ) : ℝ) * tsW1 b c m j =
                (2 * C_P * C_P2 * C_prev ^ 2 * (24 * (d : ℝ) + 88)) *
                  (1 / ((m + j : ℕ) : ℝ)) * 1 *
                  ((((m + d).choose m : ℕ) : ℝ) * tsW1 b c m j) := by ring
            rw [ha]
            refine (mul_le_mul_of_nonneg_right
              (mul_le_mul
                (mul_le_mul_of_nonneg_left hrt (by positivity))
                h1_phi zero_le_one (mul_nonneg (by positivity)
                  (tsRate_pos (by omega) j).le))
              (mul_nonneg (Nat.cast_nonneg _) (tsW1_pos hb.ne' hc m j).le)).trans_eq ?_
            dsimp only [K_nl]; ring
          refine (hnl.trans hnl2).trans ?_
          have hknl_le : K_nl ≤ (1 / 16) * C_phi := by linarith
          calc
            (K_nl * tsRate m j) * (((m + d).choose m : ℕ) : ℝ) * tsPhi B₁ m j * tsW1 b c m j
              ≤ (((1 / 16) * C_phi) * tsRate m j) * (((m + d).choose m : ℕ) : ℝ) *
                  tsPhi B₁ m j * tsW1 b c m j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hknl_le (tsRate_pos (by omega) j).le)
                    (Nat.cast_nonneg _)) (tsPhi_pos _ _ _).le) (tsW1_pos hb.ne' hc m j).le
            _ = ((1 / 16) * tsRate m j) * (B_m * tsPhi B₁ m j * tsW1 b c m j) := by
                dsimp only [B_m]; ring
        -- Combine all 5 bounds!
        set W_tgt := B_m * tsPhi B₁ m j * tsW1 b c m j
        have hW_pos : 0 < W_tgt :=
          mul_pos (mul_pos hBm_pos (tsPhi_pos B₁ m j)) (tsW1_pos hb.ne' hc m j)
        have hlin_coef : (1 - (B₁ / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) -
              (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ))) +
            (21 * C_A1 * ‖χ₀‖) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
            (((8 * C_Q0 * C_P2 * ‖χ₀‖ * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) +
            ((C_P / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) +
              ((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) +
            (1 / 16) * tsRate m j ≤ 1 := by
          have hB1_drop : 1 / 4 ≤ B₁ / 4 - 21 * C_A1 * ‖χ₀‖ - C_P := by
            dsimp only [B₁]; linarith [mul_nonneg hCA1_pos.le hR₀.le, hCP_pos.le]
          have hmain_rt : (B₁ / 4 - 21 * C_A1 * ‖χ₀‖ - C_P) /
                Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
              (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≥ (1 / 4) * tsRate m j := by
            rw [tsRate_def]
            have hrw_rt : (1 / 4 : ℝ) *
                (1 / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
                  1 / ((m : ℝ) * Real.sqrt (m : ℝ))) =
                (1 / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
                  (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by ring
            rw [hrw_rt]
            have hd := div_le_div_of_nonneg_right hB1_drop
              (Real.sqrt_nonneg ((m : ℝ) * ((m + j : ℕ) : ℝ)))
            linarith
          have hsub_eq : (((8 * C_Q0 * C_P2 * ‖χ₀‖ * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) *
                tsRate m j) +
              (((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) =
              (K_sub / Real.sqrt (m : ℝ)) * tsRate m j := by
            dsimp only [K_sub]; ring
          have hsub_le := mul_le_mul_of_nonneg_right hsub_small (tsRate_pos (by omega) j).le
          have hrt_nn := (tsRate_pos (by omega : 1 ≤ m) j).le
          have halg : (1 - (B₁ / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) -
                (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ))) +
              (21 * C_A1 * ‖χ₀‖) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
              (C_P / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) =
              1 - ((B₁ / 4 - 21 * C_A1 * ‖χ₀‖ - C_P) /
                Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
                (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ))) := by ring
          linarith
        set T1 := ((j + 2 : ℕ) : ℂ) * tsY b c (m - 1) (j + 1)
        set T2 := ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)
        set T3 := ∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsQ0 b c) r * tsU b c (m - 1) (j - r + 1)
        set T4 := (tsEigenvalue b c m : ℂ) * tsPCoeff b c (j + 1)
        set T5 := ∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)
        have htri1 := norm_add_le (T1 + T2 + T3 + T4) T5
        have htri2 := norm_add_le (T1 + T2 + T3) T4
        have htri3 := norm_add_le (T1 + T2) T3
        have htri4 := norm_add_le T1 T2
        have hm_w := mul_le_mul_of_nonneg_right hlin_coef hW_pos.le
        rw [one_mul] at hm_w
        have hdist_w : ((1 - (B₁ / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) -
              (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ))) +
            (21 * C_A1 * ‖χ₀‖) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
            (((8 * C_Q0 * C_P2 * ‖χ₀‖ * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) +
            ((C_P / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) +
              ((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) +
            (1 / 16) * tsRate m j) * W_tgt =
            (1 - (B₁ / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) -
              (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ))) * W_tgt +
            ((21 * C_A1 * ‖χ₀‖) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) * W_tgt +
            (((8 * C_Q0 * C_P2 * ‖χ₀‖ * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) *
              W_tgt +
            ((C_P / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) +
              ((2 * C_P * Real.exp (B₁ + 1)) / Real.sqrt (m : ℝ)) * tsRate m j) * W_tgt +
            ((1 / 16) * tsRate m j) * W_tgt := by ring
        have hW_eq : W_tgt = C_phi * (((m + d).choose m : ℕ) : ℝ) * tsPhi B₁ m j * tsW1 b c m j :=
          rfl
        linarith
  -- Strip `tsPhi B₁ m j ≤ exp B₁`!
  refine ⟨C_phi * Real.exp B₁, mul_pos hCphi_pos (Real.exp_pos B₁), fun m hm j ↦ ?_⟩
  exact (h_phi_all m hm j).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tsPhi_bounds hB₁_pos.le hm j).2
      (mul_nonneg hCphi_pos.le (Nat.cast_nonneg _)))
    (tsW1_pos hb.ne' hc m j).le).trans_eq (by ring))

/-- Pass 1 global `tsW1` majorant: `‖tsY b c m j‖ ≤ C_glob * tsW1 b c m j`
for all `m ≥ 1, j ≥ 0`. -/
theorem exists_tsY_global_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_glob > 0, ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, ‖tsY b c m j‖ ≤ C_glob * tsW1 b c m j := by
  obtain ⟨K, D, hD_pos, hpoly⟩ := exists_tsY_poly_bound hb hc
  have hdesc : ∀ r : ℕ, r ≤ K →
      ∃ C_r > 0, ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
        ‖tsY b c m j‖ ≤ C_r * (((m + (K - r)).choose m : ℕ) : ℝ) * tsW1 b c m j := by
    intro r hr
    induction r with
    | zero => exact ⟨D, hD_pos, hpoly⟩
    | succ k ih =>
      obtain ⟨C_k, hCk_pos, hCk⟩ := ih (by omega)
      have hrew : K - k = (K - (k + 1)) + 1 := by omega
      rw [hrew] at hCk
      exact tsY_poly_descent_step hb hc (K - (k + 1)) ⟨C_k, hCk_pos, hCk⟩
  obtain ⟨C_0, hC0_pos, hC0⟩ := hdesc K le_rfl
  refine ⟨C_0, hC0_pos, fun m hm j ↦ ?_⟩
  have h := hC0 m hm j
  rwa [Nat.sub_self, Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one] at h

/-- Quadratic nonlinear forcing decay rate (`m ≥ 5`, `j : ℕ`) from `exists_tsY_global_bound`,
showing the `k ∈ Icc 2 (m - 1)` sum is `O((1 / √m) * tsRate m j * tsW1 b c m j)`. -/
theorem exists_tsNonlinear_rate_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_nl > 0, ∀ m : ℕ, 5 ≤ m → ∀ j : ℕ,
      ‖∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖ ≤
        (C_nl / Real.sqrt (m : ℝ)) * tsRate m j * tsW1 b c m j := by
  obtain ⟨C_glob, hCg_pos, hCg⟩ := exists_tsY_global_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_P2, hCP2_pos, hCP2⟩ := exists_tsP2InvCoeff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  refine ⟨112 * C_P * C_P2 * C_glob ^ 2, by positivity, fun m hm j ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos := tsW1_pos hb.ne' hc m j
  refine (norm_sum_le _ _).trans ?_
  have ht_raw : ∀ k ∈ Finset.Icc 2 (m - 1),
      ‖(tsEigenvalue b c k : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖ ≤
      (2 * C_P * C_P2 * C_glob ^ 2 * tsW1 b c m j) *
        (((((k - 1).factorial : ℕ) : ℝ) * ((((m - k) + j + 2).factorial : ℕ) : ℝ)) /
          (((j + 2 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ^ 2 * (((m + j).factorial : ℕ) : ℝ))) := by
    intro k hk
    obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
    set p := k - 1
    set n := m - k
    have hp1 : 1 ≤ p := by dsimp only [p]; omega
    have hn1 : 1 ≤ n := by dsimp only [n]; omega
    rw [norm_mul]
    have h_om : (tsEigenvalue b c k : ℂ) = -tsY b c p 0 := by
      simpa [show p + 1 = k by dsimp only [p]; omega] using
        tsEigenvalue_eq_neg_tsY_zero hb hc hp1
    rw [h_om, norm_neg]
    have hyp := hCg p hp1 0
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [tsW1_def b c p 0, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one,
      Nat.cast_one, one_mul] at hyp
    have hconv := tsPCoeff_conv_bound_of_tsY_bound hb.ne' hc hCP_pos hCP2_pos.le hCg_pos.le
      hCP hCP2 (tsU_succ_eq_conv hb hc n) hn1 (hCg n hn1) j
    rw [hχ'] at hconv
    refine (mul_le_mul hyp hconv (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [tsW1_def b c m j, hχ']
    have hp_pow : ‖χ₀‖ ^ (p + 1) * ‖χ₀‖ ^ (n + j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
      rw [← pow_add, show (p + 1) + (n + j + 1) = m + j + 1 by dsimp only [p, n]; omega]
    have hj2f : (((j + 2).factorial : ℕ) : ℝ) =
        ((j + 2 : ℕ) : ℝ) * (((j + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hj2f]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj2_ne : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj1f_ne : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfmj_ne : (((m + j).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hp_pow]
    field_simp [hR₀.ne', hn_ne, hj2_ne, hj1f_ne, hfmj_ne]
  set G_raw : ℕ → ℝ := fun k ↦
    ((((k - 1).factorial : ℕ) : ℝ) * ((((m - k) + j + 2).factorial : ℕ) : ℝ)) /
      (((j + 2 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ^ 2 * (((m + j).factorial : ℕ) : ℝ))
  have hsp : Finset.Icc 2 (m - 1) = insert 2 (insert (m - 1) (Finset.Icc 3 (m - 2))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_G : ∑ k ∈ Finset.Icc 2 (m - 1), G_raw k ≤
      56 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) := by
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    have hk2 : G_raw 2 ≤ 4 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) := by
      dsimp only [G_raw]
      rw [show 2 - 1 = 1 by omega, Nat.factorial_one, Nat.cast_one, one_mul,
        show (m - 2) + j + 2 = m + j by omega]
      have h1 : (((m + j).factorial : ℕ) : ℝ) /
          (((j + 2 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) ^ 2 * (((m + j).factorial : ℕ) : ℝ)) =
          1 / (((j + 2 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) ^ 2) := by
        have hfmj_ne : (((m + j).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfmj_ne]
      rw [h1]; exact p1_fac_ratio_le hm j
    have hkm1 : G_raw (m - 1) ≤ 4 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) := by
      dsimp only [G_raw]
      rw [show m - 1 - 1 = m - 2 by omega, show m - (m - 1) = 1 by omega,
        Nat.cast_one, one_pow, mul_one, show 1 + j + 2 = j + 3 by omega]
      exact pm2_fac_ratio_le hm j
    have hmid : ∑ k ∈ Finset.Icc 3 (m - 2), G_raw k ≤
        48 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) := by
      have ht_m : ∀ k ∈ Finset.Icc 3 (m - 2), G_raw k ≤
          (4 / ((m + j : ℕ) : ℝ)) * ((1 : ℝ) / (((m - 1).choose (k - 1) : ℕ) : ℝ)) := by
        intro k hk
        obtain ⟨hk3, hkm2⟩ := Finset.mem_Icc.mp hk
        dsimp only [G_raw]
        rw [show m - k = m - 1 - (k - 1) by omega]
        exact (nonlinear_fac_ratio_le (by omega) (by omega) (by omega) j).trans_eq (by ring)
      have hbij : ∑ k ∈ Finset.Icc 3 (m - 2), (1 : ℝ) / (((m - 1).choose (k - 1) : ℕ) : ℝ) =
          ∑ p ∈ Finset.Icc 2 ((m - 1) - 2), (1 : ℝ) / (((m - 1).choose p : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro p hp; rw [Finset.mem_Icc] at hp
          exact ⟨p + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intros; rfl
      have hinv := sum_inv_choose_Icc_le (N := m - 1) (r := 2) (by omega) (by omega)
      rw [show (2 : ℕ) - 1 = 1 by omega, Nat.choose_one_right] at hinv
      have hm_le : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        linarith [show (5 : ℝ) ≤ (m : ℝ) from Nat.ofNat_le_cast.mpr hm]
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrat_m : (3 * ((2 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ) ≤ 12 / (m : ℝ) := by
        rw [div_le_div_iff₀ hm1_pos hm_pos]; push_cast; linarith
      calc
        ∑ k ∈ Finset.Icc 3 (m - 2), G_raw k
          ≤ (4 / ((m + j : ℕ) : ℝ)) * (12 / (m : ℝ)) := by
            refine ((Finset.sum_le_sum ht_m).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
            rw [hbij]
            exact mul_le_mul_of_nonneg_left (hinv.trans hrat_m) (by positivity)
        _ = 48 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) := by ring
    linarith [show 4 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) + 4 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
      48 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) = 56 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) by ring]
  have hrt := inv_mul_add_le_tsRate (by omega : 1 ≤ m) j
  calc
    ∑ k ∈ Finset.Icc 2 (m - 1),
        ‖(tsEigenvalue b c k : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖
      ≤ (2 * C_P * C_P2 * C_glob ^ 2 * tsW1 b c m j) *
          (56 / ((m : ℝ) * ((m + j : ℕ) : ℝ))) :=
        ((Finset.sum_le_sum ht_raw).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hsum_G (by positivity))
    _ = (112 * C_P * C_P2 * C_glob ^ 2) * (1 / ((m : ℝ) * ((m + j : ℕ) : ℝ))) *
          tsW1 b c m j := by ring
    _ ≤ (112 * C_P * C_P2 * C_glob ^ 2) * ((1 / Real.sqrt (m : ℝ)) * tsRate m j) *
          tsW1 b c m j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (by positivity))
          (tsW1_pos hb.ne' hc m j).le
    _ = ((112 * C_P * C_P2 * C_glob ^ 2) / Real.sqrt (m : ℝ)) * tsRate m j *
          tsW1 b c m j := by ring

end Papers.arxiv_2509_14763
