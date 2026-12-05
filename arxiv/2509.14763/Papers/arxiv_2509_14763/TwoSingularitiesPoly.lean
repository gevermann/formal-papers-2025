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

public import Papers.arxiv_2509_14763.TwoSingularitiesBarrier

/-!
# Stage 1 Polynomial-Binomial Majorant for Section 5 (`arXiv:2509.14763`)

Proves universal reciprocal-binomial and factorial-ratio bounds (`sum_inv_choose_Icc_le`,
`nonlinear_fac_ratio_le`, `binom_prod_div_choose_eq`) and establishes Stage 1 of the Pass 1
bootstrap (`exists_tsY_poly_bound`):
`‖tsY b c m j‖ ≤ D * ((m + K).choose m) * tsW1 b c m j` for all `m ≥ 1, j ≥ 0` without any
large-`m` cutoff.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Section 1: Reciprocal-binomial and factorial ratio lemmas -/

private lemma inv_choose_telescope_step {N q : ℕ} (hq1 : 1 ≤ q) (h2q : 2 * q < N) :
    (1 : ℝ) / (N.choose q : ℝ) ≤
      (q : ℝ) / (N.choose (q - 1) : ℝ) - ((q + 1 : ℕ) : ℝ) / (N.choose q : ℝ) := by
  have hrel : N.choose q * q = N.choose (q - 1) * (N - (q - 1)) := by
    have h := Nat.choose_succ_right_eq N (q - 1)
    rwa [show q - 1 + 1 = q by omega] at h
  have hc1_pos : (0 : ℝ) < (N.choose (q - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcq_pos : (0 : ℝ) < (N.choose q : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrel_r : (N.choose q : ℝ) * (q : ℝ) =
      (N.choose (q - 1) : ℝ) * ((N - (q - 1) : ℕ) : ℝ) := by exact_mod_cast hrel
  have hdiff_eq : (q : ℝ) / (N.choose (q - 1) : ℝ) - ((q + 1 : ℕ) : ℝ) / (N.choose q : ℝ) =
      (((N - 2 * q : ℕ) : ℝ)) / (N.choose q : ℝ) := by
    rw [div_sub_div _ _ hc1_pos.ne' hcq_pos.ne',
      div_eq_div_iff (mul_ne_zero hc1_pos.ne' hcq_pos.ne') hcq_pos.ne']
    have hsub1 : ((N - (q - 1) : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ) = ((N - 2 * q : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : q - 1 ≤ N), Nat.cast_sub hq1,
        Nat.cast_sub (by omega : 2 * q ≤ N)]
      push_cast; ring
    calc
      ((q : ℝ) * (N.choose q : ℝ) - (N.choose (q - 1) : ℝ) * ((q + 1 : ℕ) : ℝ)) *
          (N.choose q : ℝ)
        = ((N.choose (q - 1) : ℝ) * ((N - (q - 1) : ℕ) : ℝ) -
            (N.choose (q - 1) : ℝ) * ((q + 1 : ℕ) : ℝ)) * (N.choose q : ℝ) := by
          rw [mul_comm (q : ℝ) (N.choose q : ℝ), hrel_r]
      _ = (N.choose (q - 1) : ℝ) * (((N - (q - 1) : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) *
            (N.choose q : ℝ) := by ring
      _ = ((N - 2 * q : ℕ) : ℝ) * ((N.choose (q - 1) : ℝ) * (N.choose q : ℝ)) := by
          rw [hsub1]; ring
  rw [hdiff_eq]
  exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (by omega)) hcq_pos.le

/-- Universal reciprocal-binomial sum bound (`1 ≤ r`, `2 * r ≤ N`). -/
theorem sum_inv_choose_Icc_le {N r : ℕ} (hr1 : 1 ≤ r) (h2r : 2 * r ≤ N) :
    ∑ q ∈ Finset.Icc r (N - r), (1 : ℝ) / (N.choose q : ℝ) ≤
      (3 * (r : ℝ)) / (N.choose (r - 1) : ℝ) := by
  set M := (N - 1) / 2
  have hlower_bd : ∑ q ∈ Finset.Icc r M, (1 : ℝ) / (N.choose q : ℝ) ≤
      (r : ℝ) / (N.choose (r - 1) : ℝ) := by
    by_cases hrM : r ≤ M
    · set f : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) / (N.choose k : ℝ)
      have hstep : ∀ q ∈ Finset.Icc r M, (1 : ℝ) / (N.choose q : ℝ) ≤ f (q - 1) - f q := by
        intro q hq
        obtain ⟨hq_ge, hq_le⟩ := Finset.mem_Icc.mp hq
        have hq1 : 1 ≤ q := hr1.trans hq_ge
        dsimp only [f]
        rw [show q - 1 + 1 = q by omega]
        exact inv_choose_telescope_step hq1 (by dsimp only [M] at hq_le; omega)
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [sum_telescoping_Icc f hrM]
      dsimp only [f]
      rw [show r - 1 + 1 = r by omega]
      have hfM_nn : 0 ≤ ((M + 1 : ℕ) : ℝ) / (N.choose M : ℝ) := by positivity
      linarith
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hupper_eq : ∑ q ∈ Finset.Icc (N - M) (N - r), (1 : ℝ) / (N.choose q : ℝ) =
      ∑ q ∈ Finset.Icc r M, (1 : ℝ) / (N.choose q : ℝ) := by
    refine Finset.sum_bij (fun q _ ↦ N - q) ?_ ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_Icc] at hq ⊢; omega
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_Icc] at hq₁ hq₂; omega
    · intro q hq; rw [Finset.mem_Icc] at hq
      exact ⟨N - q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro q hq
      have hq_le : q ≤ N := (Finset.mem_Icc.mp hq).2.trans (Nat.sub_le N r)
      rw [Nat.choose_symm hq_le]
  by_cases heven : N % 2 = 0
  · have hmid_le : (1 : ℝ) / (N.choose (N / 2) : ℝ) ≤ (r : ℝ) / (N.choose (r - 1) : ℝ) := by
      have hch : (N.choose (r - 1) : ℝ) ≤ (N.choose (N / 2) : ℝ) :=
        Nat.cast_le.mpr (Nat.choose_le_middle (r - 1) N)
      have hc_pos : (0 : ℝ) < (N.choose (r - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      exact (one_div_le_one_div_of_le hc_pos hch).trans
        (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hr1) hc_pos.le)
    have hsub_union : Finset.Icc r (N - r) ⊆
        (Finset.Icc r M ∪ {N / 2}) ∪ Finset.Icc (N - M) (N - r) := by
      intro q hq
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hq ⊢
      dsimp only [M]; omega
    have hdisj1 : Disjoint (Finset.Icc r M) {N / 2} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
      dsimp only [M]; omega
    have hdisj2 : Disjoint (Finset.Icc r M ∪ {N / 2}) (Finset.Icc (N - M) (N - r)) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hq1 hq2
      dsimp only [M] at hq1 hq2; omega
    calc
      ∑ q ∈ Finset.Icc r (N - r), (1 : ℝ) / (N.choose q : ℝ)
        ≤ ∑ q ∈ (Finset.Icc r M ∪ {N / 2}) ∪ Finset.Icc (N - M) (N - r),
            (1 : ℝ) / (N.choose q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ by positivity
      _ = (∑ q ∈ Finset.Icc r M, (1 : ℝ) / (N.choose q : ℝ) +
            ∑ q ∈ ({N / 2} : Finset ℕ), (1 : ℝ) / (N.choose q : ℝ)) +
            ∑ q ∈ Finset.Icc (N - M) (N - r), (1 : ℝ) / (N.choose q : ℝ) := by
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      _ = ∑ q ∈ Finset.Icc r M, (1 : ℝ) / (N.choose q : ℝ) +
            (1 : ℝ) / (N.choose (N / 2) : ℝ) +
            ∑ q ∈ Finset.Icc r M, (1 : ℝ) / (N.choose q : ℝ) := by
          rw [Finset.sum_singleton, hupper_eq]
      _ ≤ (3 * (r : ℝ)) / (N.choose (r - 1) : ℝ) := by
          have h3 : (r : ℝ) / (N.choose (r - 1) : ℝ) + (r : ℝ) / (N.choose (r - 1) : ℝ) +
              (r : ℝ) / (N.choose (r - 1) : ℝ) =
              (3 * (r : ℝ)) / (N.choose (r - 1) : ℝ) := by ring
          linarith
  · have hsub_union : Finset.Icc r (N - r) ⊆ Finset.Icc r M ∪ Finset.Icc (N - M) (N - r) := by
      intro q hq
      simp only [Finset.mem_Icc, Finset.mem_union] at hq ⊢
      dsimp only [M]; omega
    have hdisj : Disjoint (Finset.Icc r M) (Finset.Icc (N - M) (N - r)) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [Finset.mem_Icc] at hq1 hq2
      dsimp only [M] at hq1 hq2; omega
    have h0_nn : 0 ≤ (r : ℝ) / (N.choose (r - 1) : ℝ) := by positivity
    calc
      ∑ q ∈ Finset.Icc r (N - r), (1 : ℝ) / (N.choose q : ℝ)
        ≤ ∑ q ∈ Finset.Icc r M ∪ Finset.Icc (N - M) (N - r), (1 : ℝ) / (N.choose q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ by positivity
      _ = ∑ q ∈ Finset.Icc r M, (1 : ℝ) / (N.choose q : ℝ) +
            ∑ q ∈ Finset.Icc (N - M) (N - r), (1 : ℝ) / (N.choose q : ℝ) :=
          Finset.sum_union hdisj
      _ = 2 * ∑ q ∈ Finset.Icc r M, (1 : ℝ) / (N.choose q : ℝ) := by rw [hupper_eq]; ring
      _ ≤ (3 * (r : ℝ)) / (N.choose (r - 1) : ℝ) := by
          have hcomb : 2 * ((r : ℝ) / (N.choose (r - 1) : ℝ)) +
              (r : ℝ) / (N.choose (r - 1) : ℝ) =
              (3 * (r : ℝ)) / (N.choose (r - 1) : ℝ) := by ring
          linarith

/-- Uniform factorial-to-binomial upper bound (`m ≥ 3`, `1 ≤ p ≤ m - 2`, `n = m - 1 - p`). -/
theorem nonlinear_fac_ratio_le {m p : ℕ} (hm : 3 ≤ m) (hp1 : 1 ≤ p) (hpm : p ≤ m - 2) (j : ℕ) :
    let n := m - 1 - p
    ((p.factorial : ℝ) * ((n + j + 2).factorial : ℝ)) /
        (((j + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 * ((m + j).factorial : ℝ)) ≤
      4 / (((m + j : ℕ) : ℝ) * (((m - 1).choose p : ℕ) : ℝ)) := by
  intro n
  have hn1 : 1 ≤ n := by dsimp only [n]; omega
  have hp_id : p.factorial * (m - 1).choose p =
      (n + 1) * ((m - 1).choose (p - 1) * (p - 1).factorial) := by
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show p ≤ m - 1 by omega)
    have hm_sub1 : m - 1 - p = n := rfl
    rw [hm_sub1] at hc1
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ m - 1 by omega)
    rw [show m - 1 - (p - 1) = n + 1 by dsimp only [n]; omega, Nat.factorial_succ n] at hc2
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
    calc
      p.factorial * (m - 1).choose p * n.factorial
        = (m - 1).choose p * p.factorial * n.factorial := by ring
      _ = (m - 1).factorial := hc1
      _ = (m - 1).choose (p - 1) * (p - 1).factorial * ((n + 1) * n.factorial) := hc2.symm
      _ = (n + 1) * ((m - 1).choose (p - 1) * (p - 1).factorial) * n.factorial := by ring
  have hmono_mid : (m - 1).choose (p - 1) ≤ (m + j - 1).choose (p - 1) :=
    Nat.choose_le_choose (p - 1) (by omega)
  have hfmj : (m + j).factorial =
      (m + j) * ((m + j - 1).choose (p - 1) * (p - 1).factorial * (n + j + 1).factorial) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ m + j - 1 by omega)
    rw [show m + j - 1 - (p - 1) = n + j + 1 by dsimp only [n]; omega] at h1
    conv_lhs => rw [show m + j = (m + j - 1) + 1 by omega, Nat.factorial_succ]
    rw [show m + j - 1 + 1 = m + j by omega, ← h1]
  have hpoly_n : (n + 1) * (n + j + 2) ≤ 4 * (j + 2) * n ^ 2 := by
    have hn_sq : n ≤ n ^ 2 := by nlinarith
    nlinarith
  have hn_succ : (n + j + 2).factorial = (n + j + 2) * (n + j + 1).factorial :=
    Nat.factorial_succ (n + j + 1)
  have hnat_clean : p.factorial * (n + j + 2).factorial * ((m + j) * (m - 1).choose p) ≤
      4 * ((j + 2) * n ^ 2 * (m + j).factorial) := by
    calc
      p.factorial * (n + j + 2).factorial * ((m + j) * (m - 1).choose p)
        = (p.factorial * (m - 1).choose p) * ((n + j + 2).factorial * (m + j)) := by ring
      _ = (n + 1) * (n + j + 2) *
            ((m + j) * ((m - 1).choose (p - 1) * (p - 1).factorial *
              (n + j + 1).factorial)) := by
          rw [hp_id, hn_succ]; ring
      _ ≤ (n + 1) * (n + j + 2) *
            ((m + j) * ((m + j - 1).choose (p - 1) * (p - 1).factorial *
              (n + j + 1).factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmono_mid)))
      _ ≤ (4 * (j + 2) * n ^ 2) *
            ((m + j) * ((m + j - 1).choose (p - 1) * (p - 1).factorial *
              (n + j + 1).factorial)) :=
          Nat.mul_le_mul_right _ hpoly_n
      _ = 4 * ((j + 2) * n ^ 2 * (m + j).factorial) := by rw [hfmj]; ring
  have hden1_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 * ((m + j).factorial : ℝ) := by
    positivity
  have hden2_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) * (((m - 1).choose p : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  rw [div_le_div_iff₀ hden1_pos hden2_pos]
  exact_mod_cast hnat_clean

/-- Exact binomial product identity (`m ≥ 3`, `1 ≤ p ≤ m - 2`, `n = m - 1 - p`). -/
theorem binom_prod_div_choose_eq {m p : ℕ} (_hm : 3 ≤ m) (_hp1 : 1 ≤ p) (hpm : p ≤ m - 2)
    (K : ℕ) :
    let n := m - 1 - p
    let N := m - 1 + 2 * K
    ((((p + K).choose p : ℕ) : ℝ) * (((n + K).choose n : ℕ) : ℝ)) /
        (((m - 1).choose p : ℕ) : ℝ) =
      (((N.choose K : ℕ) : ℝ) / ((N.choose (p + K) : ℕ) : ℝ)) *
        ((((m - 1 + K).choose (m - 1) : ℕ) : ℝ)) := by
  intro n N
  have hc1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p K)
  rw [Nat.add_sub_cancel_left] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n K)
  rw [Nat.add_sub_cancel_left] at hc2
  have hc3 := Nat.choose_mul_factorial_mul_factorial (show p + K ≤ N by dsimp only [N]; omega)
  rw [show N - (p + K) = n + K by dsimp only [N, n]; omega] at hc3
  have hc4 := Nat.choose_mul_factorial_mul_factorial (show p ≤ m - 1 by omega)
  have hm_sub : m - 1 - p = n := rfl
  rw [hm_sub] at hc4
  have hc5 := Nat.choose_mul_factorial_mul_factorial (show K ≤ N by dsimp only [N]; omega)
  rw [show N - K = m - 1 + K by dsimp only [N]; omega] at hc5
  have hc6 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (m - 1) K)
  rw [Nat.add_sub_cancel_left] at hc6
  have hnat_eq : (p + K).choose p * (n + K).choose n * N.choose (p + K) =
      (m - 1).choose p * N.choose K * (m - 1 + K).choose (m - 1) := by
    have hF_pos : 0 < p.factorial * K.factorial * n.factorial * K.factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hF_pos
    calc
      (p + K).choose p * (n + K).choose n * N.choose (p + K) *
          (p.factorial * K.factorial * n.factorial * K.factorial)
        = ((p + K).choose p * p.factorial * K.factorial) *
            ((n + K).choose n * n.factorial * K.factorial) * N.choose (p + K) := by ring
      _ = N.choose (p + K) * (p + K).factorial * (n + K).factorial := by
          rw [hc1, hc2]; ring
      _ = N.factorial := hc3
      _ = N.choose K * K.factorial * (m - 1 + K).factorial := hc5.symm
      _ = N.choose K * K.factorial *
            ((m - 1 + K).choose (m - 1) * (m - 1).factorial * K.factorial) := by rw [← hc6]
      _ = N.choose K * K.factorial *
            ((m - 1 + K).choose (m - 1) * ((m - 1).choose p * p.factorial * n.factorial) *
              K.factorial) := by rw [← hc4]
      _ = (m - 1).choose p * N.choose K * (m - 1 + K).choose (m - 1) *
            (p.factorial * K.factorial * n.factorial * K.factorial) := by ring
  have hd1 : (((m - 1).choose p : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hd2 : ((N.choose (p + K) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp only [N]; omega)).ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff hd1 hd2]
  have hcast : ((((p + K).choose p * (n + K).choose n * N.choose (p + K) : ℕ)) : ℝ) =
      ((((m - 1).choose p * N.choose K * (m - 1 + K).choose (m - 1) : ℕ)) : ℝ) := by
    exact_mod_cast hnat_eq
  push_cast at hcast
  linarith

/-! ### Section 2: Stage 1 Polynomial-Binomial Majorant (`exists_tsY_poly_bound`) -/

/-- Base case `m = 1`: `‖tsY b c 1 j‖ ≤ B_1 * tsW1 b c 1 j` for all `j : ℕ`. -/
theorem exists_tsY_one_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ B_1 > 0, ∀ j : ℕ, ‖tsY b c 1 j‖ ≤ B_1 * tsW1 b c 1 j := by
  obtain ⟨C_comp, hC_pos, hC⟩ := exists_tsYComp_bound hb hc
  refine ⟨C_comp, hC_pos, fun j ↦ ?_⟩
  have h1 := hC 1 le_rfl j
  rw [tsYComp_def] at h1
  simpa using h1

private lemma tsA1Tilde_unweighted_conv_bound {b c C_A1 : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hCA1_pos : 0 < C_A1)
    (hCA1 : ∀ r : ℕ,
      ‖tsA1TildeCoeff b c r‖ ≤ C_A1 / (Real.sqrt ((r : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ r))
    {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    ∑ r ∈ Finset.range (j + 1), ‖tsA1TildeCoeff b c r‖ * tsW1 b c (m - 1) (j - r) ≤
      ((21 * Real.exp 1 * C_A1 * ‖tsSingulant₀ b c‖) / (m : ℝ)) * tsW1 b c m j := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hm4 : 4 ≤ m
  · have hphi := tsA1Tilde_plain_phi_conv_bound hb hc hCA1_pos le_rfl hCA1 hm4
      (by norm_num; exact_mod_cast hm4) j
    have hlb : ∀ r ∈ Finset.range (j + 1),
        Real.exp (-1) * (‖tsA1TildeCoeff b c r‖ * tsW1 b c (m - 1) (j - r)) ≤
          ‖tsA1TildeCoeff b c r‖ * tsPhi 0 (m - 1) (j - r) * tsW1 b c (m - 1) (j - r) := by
      intro r _
      have hb_phi := (tsPhi_bounds (le_refl 0) (by omega : 1 ≤ m - 1) (j - r)).1
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb_phi (norm_nonneg _))
        (tsW1_pos hb hc _ _).le).trans_eq' (by ring)
    have hsum_lb : Real.exp (-1) *
        ∑ r ∈ Finset.range (j + 1), ‖tsA1TildeCoeff b c r‖ * tsW1 b c (m - 1) (j - r) ≤
        ∑ r ∈ Finset.range (j + 1),
          ‖tsA1TildeCoeff b c r‖ * tsPhi 0 (m - 1) (j - r) * tsW1 b c (m - 1) (j - r) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hlb
    have hub_phi : tsPhi 0 m j ≤ 1 :=
      (tsPhi_bounds (le_refl 0) (by omega : 1 ≤ m) j).2.trans_eq Real.exp_zero
    have hsq_m : (m : ℝ) ≤ Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) := by
      have h1 : (m : ℝ) * (m : ℝ) ≤ (m : ℝ) * ((m + j : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right m j)) hm_pos.le
      exact (Real.mul_self_sqrt hm_pos.le).symm.trans_le
        ((Real.sqrt_mul hm_pos.le ((m : ℝ))).symm.trans_le (Real.sqrt_le_sqrt h1))
    have hrat_m : 21 * C_A1 * ‖χ₀‖ / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) ≤
        21 * C_A1 * ‖χ₀‖ / (m : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hm_pos hsq_m
    have hcomb := hsum_lb.trans (hphi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hrat_m hub_phi (tsPhi_pos _ _ _).le (by positivity))
      (tsW1_pos hb hc m j).le))
    have hexp_mul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hm_exp := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos 1).le
    refine (le_of_eq ?_).trans (hm_exp.trans_eq ?_)
    · rw [← mul_assoc, hexp_mul, one_mul]
    · ring
  · have hm_le3 : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_mj := tsW1_pos hb hc m j
    have ht_r : ∀ r ∈ Finset.range (j + 1),
        ‖tsA1TildeCoeff b c r‖ * tsW1 b c (m - 1) (j - r) ≤
          ((C_A1 * ‖χ₀‖ / ((m + j : ℕ) : ℝ)) * tsW1 b c m j) *
            (1 / Real.sqrt ((r : ℝ) + 1)) := by
      intro r hr
      have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmono := factorial_add_div_succ_mono (by omega : 1 ≤ m - 1) (show j - r ≤ j by omega)
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [tsW1_def b c (m - 1) (j - r), hχ']
      have hw_le : ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) /
          ((((j - r + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m - 1 + (j - r) + 1))) ≤
          ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) *
            (1 / ‖χ₀‖ ^ (m - 1 + (j - r) + 1)) := by
        rw [div_mul_eq_div_div, ← mul_one_div]
        exact mul_le_mul_of_nonneg_right hmono (by positivity)
      refine (mul_le_mul (hCA1 r) hw_le (by positivity) (by positivity)).trans_eq ?_
      rw [tsW1_def b c m j, hχ']
      have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (m - 1 + (j - r) + 1) * ‖χ₀‖ = ‖χ₀‖ ^ (m + j + 1) := by
        rw [← pow_add, ← pow_succ, show r + (m - 1 + (j - r) + 1) + 1 = m + j + 1 by omega]
      have hfmj : ((m + j).factorial : ℝ) =
          ((m + j : ℕ) : ℝ) * (((m - 1 + j).factorial : ℕ) : ℝ) := by
        conv_lhs => rw [show m + j = (m - 1 + j) + 1 by omega, Nat.factorial_succ]
        rw [show m - 1 + j + 1 = m + j by omega, Nat.cast_mul]
      rw [hfmj, ← hp]
      have hs_ne : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hs_ne, hR₀.ne', hmj_pos.ne', hj1f]
    have hsq_le : 2 * Real.sqrt ((j : ℝ) + 1) ≤ 2 * ((m + j : ℕ) : ℝ) := by
      have hj1 : Real.sqrt ((j : ℝ) + 1) ≤ (j : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hmj : (j : ℝ) + 1 ≤ ((m + j : ℕ) : ℝ) := by
        push_cast; linarith [show (2 : ℝ) ≤ (m : ℝ) from Nat.ofNat_le_cast.mpr hm]
      linarith
    have hexp1_ge1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      ∑ r ∈ Finset.range (j + 1), ‖tsA1TildeCoeff b c r‖ * tsW1 b c (m - 1) (j - r)
        ≤ ((C_A1 * ‖χ₀‖ / ((m + j : ℕ) : ℝ)) * tsW1 b c m j) * (2 * ((m + j : ℕ) : ℝ)) :=
          ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left ((sum_inv_sqrt_le_two_sqrt j).trans hsq_le) (by positivity))
      _ = (2 * C_A1 * ‖χ₀‖) * tsW1 b c m j := by field_simp [hmj_pos.ne']
      _ ≤ ((21 * Real.exp 1 * C_A1 * ‖χ₀‖) / (m : ℝ)) * tsW1 b c m j := by
          refine mul_le_mul_of_nonneg_right ?_ (tsW1_pos hb hc m j).le
          rw [le_div_iff₀ hm_pos]
          have h2m : 2 * (m : ℝ) ≤ 6 := by linarith
          have h6_21 : (6 : ℝ) ≤ 21 * Real.exp 1 := by linarith
          have hm1 : (2 * C_A1 * ‖χ₀‖) * (m : ℝ) = (C_A1 * ‖χ₀‖) * (2 * (m : ℝ)) := by ring
          have hm2 : 21 * Real.exp 1 * C_A1 * ‖χ₀‖ = (C_A1 * ‖χ₀‖) * (21 * Real.exp 1) := by ring
          rw [hm1, hm2]
          exact mul_le_mul_of_nonneg_left (h2m.trans h6_21) (by positivity)

/-- Stage 1 bootstrap: polynomial-binomial majorant `‖tsY b c m j‖ ≤ D * ((m + K).choose m) * tsW1`
for all `m ≥ 1` and `j : ℕ`. -/
theorem exists_tsY_poly_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ K : ℕ, ∃ D > 0, ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
      ‖tsY b c m j‖ ≤ D * (((m + K).choose m : ℕ) : ℝ) * tsW1 b c m j := by
  obtain ⟨B_1, hB1_pos, hB1⟩ := exists_tsY_one_bound hb hc
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_Q0, hCQ0_pos, hCQ0⟩ := exists_tsQ0_coeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_P2, hCP2_pos, hCP2⟩ := exists_tsP2InvCoeff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  set D : ℝ := 1 / (96 * C_P * C_P2 + 1)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set C_lin : ℝ := 21 * Real.exp 1 * C_A1 * ‖χ₀‖ + 8 * C_Q0 * C_P2 * ‖χ₀‖ + C_P + 1
  set K : ℕ := max (2 * Nat.ceil C_lin + 2) (Nat.ceil (B_1 / D) + 1)
  have hK_pos : 1 ≤ K := (by omega : 1 ≤ 2 * Nat.ceil C_lin + 2).trans (le_max_left _ _)
  have hK_lin : C_lin ≤ (K : ℝ) / 2 := by
    have h1 : C_lin ≤ (Nat.ceil C_lin : ℝ) := Nat.le_ceil C_lin
    have h2 : ((2 * Nat.ceil C_lin + 2 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    push_cast at h2; linarith
  refine ⟨K, D, hD_pos, fun m hm ↦ ?_⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro j
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hch1 : ((1 + K).choose 1 : ℝ) = (K : ℝ) + 1 := by
        rw [Nat.add_comm 1 K, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      rw [hch1]
      have hKD : B_1 ≤ D * ((K : ℝ) + 1) := by
        have h1 : B_1 / D ≤ (Nat.ceil (B_1 / D) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil (B_1 / D) + 1 : ℕ) : ℝ) ≤ (K : ℝ) :=
          Nat.cast_le.mpr (le_max_right _ _)
        push_cast at h2
        have h3 : B_1 / D ≤ (K : ℝ) + 1 := by linarith
        rwa [div_le_iff₀ hD_pos, mul_comm] at h3
      exact (hB1 j).trans (mul_le_mul_of_nonneg_right hKD (tsW1_pos hb.ne' hc 1 j).le)
    · rw [tsY_recurrence_tsQ0 hb hc hm2 j]
      set B_prev : ℝ := D * ((((m - 1 + K).choose (m - 1) : ℕ)) : ℝ)
      have hBp_pos : 0 < B_prev := by
        dsimp only [B_prev]
        exact mul_pos hD_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      have hih_prev : ∀ q : ℕ, ‖tsY b c (m - 1) q‖ ≤ B_prev * tsW1 b c (m - 1) q :=
        ih (m - 1) (by omega) (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hw_pos := tsW1_pos hb.ne' hc m j
      have ht_tr : ‖((j + 2 : ℕ) : ℂ) * tsY b c (m - 1) (j + 1)‖ ≤ B_prev * tsW1 b c m j := by
        rw [norm_mul, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left (hih_prev (j + 1)) (Nat.cast_nonneg _)).trans_eq
          (by rw [← mul_assoc, mul_comm _ B_prev, mul_assoc,
            tsW1_transport b c (by omega : 1 ≤ m) j])
      have ht_a1 : ‖∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)‖ ≤
          ((21 * Real.exp 1 * C_A1 * ‖χ₀‖) / (m : ℝ)) * B_prev * tsW1 b c m j := by
        refine (norm_sum_le _ _).trans ?_
        have ht_r : ∀ r ∈ Finset.range (j + 1),
            ‖tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)‖ ≤
              B_prev * (‖tsA1TildeCoeff b c r‖ * tsW1 b c (m - 1) (j - r)) := fun r _ ↦ by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hih_prev (j - r)) (norm_nonneg _)).trans_eq (by ring)
        exact ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
          ((mul_le_mul_of_nonneg_left
            (tsA1Tilde_unweighted_conv_bound hb.ne' hc hCA1_pos hCA1 hm2 j)
            hBp_pos.le).trans_eq (by ring))
      have ht_q0 : ‖∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsQ0 b c) r * tsU b c (m - 1) (j - r + 1)‖ ≤
          ((8 * C_Q0 * C_P2 * ‖χ₀‖) / (m : ℝ)) * B_prev * tsW1 b c m j := by
        have hq := tsQ0_conv_bound_of_tsY_bound hb hc hCQ0_pos.le hCP2_pos.le hBp_pos.le
          hCQ0 hCP2 (tsU_succ_eq_conv hb hc (m - 1)) hm2 hih_prev j
        have hm1_sq : (m : ℝ) ≤ 4 * ((m - 1 : ℕ) : ℝ) ^ 2 := by
          have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
          rw [hm1_eq]; nlinarith
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) ^ 2 := by
          have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hrat : (2 * C_Q0 * C_P2 * ‖χ₀‖) / ((m - 1 : ℕ) : ℝ) ^ 2 ≤
            (8 * C_Q0 * C_P2 * ‖χ₀‖) / (m : ℝ) := by
          rw [div_le_div_iff₀ hm1_pos hm_pos]
          have hmul := mul_le_mul_of_nonneg_left hm1_sq
            (show 0 ≤ 2 * C_Q0 * C_P2 * ‖χ₀‖ by positivity)
          linarith
        exact hq.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrat hBp_pos.le) (tsW1_pos hb.ne' hc m j).le)
      have ht_om : ‖(tsEigenvalue b c m : ℂ) * tsPCoeff b c (j + 1)‖ ≤
          (C_P / (m : ℝ)) * B_prev * tsW1 b c m j := by
        have h_om : (tsEigenvalue b c m : ℂ) = -tsY b c (m - 1) 0 := by
          simpa [show m - 1 + 1 = m by omega] using
            tsEigenvalue_eq_neg_tsY_zero hb hc (by omega : 1 ≤ m - 1)
        rw [h_om, norm_mul, norm_neg]
        have hy0 := hih_prev 0
        have hp_pl : ‖tsPCoeff b c (j + 1)‖ ≤ C_P / ‖χ₀‖ ^ (j + 1) := by
          have hsq : 1 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) := by
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
                Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
          exact (hCP (j + 1)).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ (j + 1))
            (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq))
        have hfac_m : (((m - 1).factorial : ℕ) : ℝ) ≤
            (1 / (m : ℝ)) * ((((m + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) := by
          have hmono := factorial_add_div_succ_mono (by omega : 1 ≤ m) (Nat.zero_le j)
          simp only [Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one] at hmono
          have hfm : (m.factorial : ℝ) = (m : ℝ) * (((m - 1).factorial : ℕ) : ℝ) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
            rw [show m - 1 + 1 = m by omega, Nat.cast_mul]
          rw [hfm] at hmono
          rw [one_div_mul_eq_div, le_div_iff₀' hm_pos]
          exact hmono
        have hχ' : tsSingulant₀ b c = χ₀ := rfl
        rw [tsW1_def b c (m - 1) 0, hχ'] at hy0
        simp only [Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul,
          show m - 1 + 1 = m by omega] at hy0
        refine (mul_le_mul hy0 hp_pl (norm_nonneg _) (by positivity)).trans ?_
        rw [tsW1_def b c m j, hχ']
        have h1 : (B_prev * ((((m - 1).factorial : ℕ) : ℝ) / ‖χ₀‖ ^ m)) * (C_P / ‖χ₀‖ ^ (j + 1)) =
            (C_P * B_prev / ‖χ₀‖ ^ (m + j + 1)) * (((m - 1).factorial : ℕ) : ℝ) := by
          have hp : ‖χ₀‖ ^ m * ‖χ₀‖ ^ (j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
            rw [← pow_add, show m + (j + 1) = m + j + 1 by omega]
          rw [← hp]; field_simp [hR₀.ne']
        rw [h1]
        exact (mul_le_mul_of_nonneg_left hfac_m (by positivity)).trans_eq (by
          field_simp [hm_pos.ne', hR₀.ne'])
      have ht_nl : ‖∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖ ≤
          (((K : ℝ) / 2) / (m : ℝ)) * B_prev * tsW1 b c m j := by
        rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
          have hw := (tsW1_pos hb.ne' hc 2 j).le; positivity
        · refine (norm_sum_le _ _).trans ?_
          set N := m - 1 + 2 * K
          have ht_k : ∀ k ∈ Finset.Icc 2 (m - 1),
              ‖(tsEigenvalue b c k : ℂ) *
                ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖ ≤
              ((8 * C_P * C_P2 * D / (m : ℝ)) * B_prev * tsW1 b c m j * (N.choose K : ℝ)) *
                ((1 : ℝ) / (N.choose (k - 1 + K) : ℝ)) := by
            intro k hk
            obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
            set p := k - 1
            set n := m - 1 - p
            have hp1 : 1 ≤ p := by dsimp only [p]; omega
            have hpm : p ≤ m - 2 := by dsimp only [p]; omega
            have hn1 : 1 ≤ n := by dsimp only [n]; omega
            have hmk_eq : m - k = n := by dsimp only [n, p]; omega
            rw [norm_mul, hmk_eq]
            have h_om_k : (tsEigenvalue b c k : ℂ) = -tsY b c p 0 := by
              simpa [show p + 1 = k by dsimp only [p]; omega] using
                tsEigenvalue_eq_neg_tsY_zero hb hc hp1
            rw [h_om_k, norm_neg]
            have hyp := ih p (by dsimp only [p]; omega) hp1 0
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def b c p 0, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one,
              Nat.cast_one, one_mul] at hyp
            have hconv_n := tsPCoeff_conv_bound_of_tsY_bound hb.ne' hc hCP_pos hCP2_pos.le
              (mul_nonneg hD_pos.le (Nat.cast_nonneg _)) hCP hCP2
              (tsU_succ_eq_conv hb hc n) hn1 (ih n (by dsimp only [n]; omega) hn1) j
            rw [hχ'] at hconv_n
            have hprod := mul_le_mul hyp hconv_n (norm_nonneg _) (by positivity)
            have hfac_r := nonlinear_fac_ratio_le hm3 hp1 hpm j
            have hbin_eq := binom_prod_div_choose_eq hm3 hp1 hpm K
            have hmj_ge_m : 1 / ((m + j : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
              one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr (Nat.le_add_right m j))
            refine hprod.trans ?_
            have halg : (D * (((p + K).choose p : ℕ) : ℝ) *
                  ((p.factorial : ℝ) / ‖χ₀‖ ^ (p + 1))) *
                (((2 * C_P * C_P2) / (n : ℝ) ^ 2) * (D * (((n + K).choose n : ℕ) : ℝ)) *
                  (((n + j + 2).factorial : ℝ) /
                    ((((j + 2).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (n + j + 1)))) =
                (2 * C_P * C_P2 * D ^ 2 * tsW1 b c m j) *
                  (((p.factorial : ℝ) * ((n + j + 2).factorial : ℝ)) /
                    (((j + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 * ((m + j).factorial : ℝ))) *
                  ((((p + K).choose p : ℕ) : ℝ) * (((n + K).choose n : ℕ) : ℝ)) := by
              rw [tsW1_def b c m j, hχ']
              have hp_pow : ‖χ₀‖ ^ (p + 1) * ‖χ₀‖ ^ (n + j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
                rw [← pow_add, show (p + 1) + (n + j + 1) = m + j + 1 by dsimp only [n, p]; omega]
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
            rw [halg]
            calc
              (2 * C_P * C_P2 * D ^ 2 * tsW1 b c m j) *
                  (((p.factorial : ℝ) * ((n + j + 2).factorial : ℝ)) /
                    (((j + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 * ((m + j).factorial : ℝ))) *
                  ((((p + K).choose p : ℕ) : ℝ) * (((n + K).choose n : ℕ) : ℝ))
                ≤ (2 * C_P * C_P2 * D ^ 2 * tsW1 b c m j) *
                    (4 / (((m + j : ℕ) : ℝ) * (((m - 1).choose p : ℕ) : ℝ))) *
                    ((((p + K).choose p : ℕ) : ℝ) * (((n + K).choose n : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hfac_r (by positivity)) (by positivity)
              _ = (8 * C_P * C_P2 * D ^ 2 * tsW1 b c m j * (1 / ((m + j : ℕ) : ℝ))) *
                    (((((p + K).choose p : ℕ) : ℝ) * (((n + K).choose n : ℕ) : ℝ)) /
                      (((m - 1).choose p : ℕ) : ℝ)) := by ring
              _ ≤ (8 * C_P * C_P2 * D ^ 2 * tsW1 b c m j * (1 / (m : ℝ))) *
                    (((N.choose K : ℝ) / (N.choose (p + K) : ℝ)) *
                      (((m - 1 + K).choose (m - 1) : ℕ) : ℝ)) := by
                  rw [hbin_eq]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hmj_ge_m (by positivity)) (by positivity)
              _ = ((8 * C_P * C_P2 * D / (m : ℝ)) * B_prev * tsW1 b c m j * (N.choose K : ℝ)) *
                    ((1 : ℝ) / (N.choose (k - 1 + K) : ℝ)) := by
                  dsimp only [B_prev, p]; ring
          have hbij : ∑ k ∈ Finset.Icc 2 (m - 1), (1 : ℝ) / (N.choose (k - 1 + K) : ℝ) =
              ∑ q ∈ Finset.Icc (K + 1) (N - (K + 1)), (1 : ℝ) / (N.choose q : ℝ) := by
            refine Finset.sum_bij (fun k _ ↦ k - 1 + K) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk ⊢; dsimp only [N]; omega
            · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
            · intro q hq; rw [Finset.mem_Icc] at hq
              exact ⟨q + 1 - K, Finset.mem_Icc.mpr ⟨by omega, by dsimp only [N] at hq; omega⟩,
                by omega⟩
            · intros; rfl
          have hinv_ch := sum_inv_choose_Icc_le (N := N) (r := K + 1) (by omega)
            (by dsimp only [N]; omega)
          rw [Nat.add_sub_cancel] at hinv_ch
          have hNK_ne : (N.choose K : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp only [N]; omega)).ne'
          have h6K : 3 * ((K + 1 : ℕ) : ℝ) ≤ 6 * (K : ℝ) := by
            push_cast; linarith [show (1 : ℝ) ≤ (K : ℝ) from Nat.one_le_cast.mpr hK_pos]
          have h48D : 48 * C_P * C_P2 * D ≤ 1 / 2 := by
            dsimp only [D]
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            linarith [mul_nonneg hCP_pos.le hCP2_pos.le]
          calc
            ∑ k ∈ Finset.Icc 2 (m - 1),
                ‖(tsEigenvalue b c k : ℂ) *
                  ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)‖
              ≤ ((8 * C_P * C_P2 * D / (m : ℝ)) * B_prev * tsW1 b c m j * (N.choose K : ℝ)) *
                  ((3 * ((K + 1 : ℕ) : ℝ)) / (N.choose K : ℝ)) := by
                refine ((Finset.sum_le_sum ht_k).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
                rw [hbij]
                exact mul_le_mul_of_nonneg_left hinv_ch (by positivity)
            _ = (8 * C_P * C_P2 * D * (3 * ((K + 1 : ℕ) : ℝ)) / (m : ℝ)) *
                  B_prev * tsW1 b c m j := by field_simp [hNK_ne, hm_pos.ne']
            _ ≤ ((48 * C_P * C_P2 * D) * (K : ℝ) / (m : ℝ)) * B_prev * tsW1 b c m j := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right ?_ hm_pos.le) hBp_pos.le)
                  (tsW1_pos hb.ne' hc m j).le
                have hm_k := mul_le_mul_of_nonneg_left h6K
                  (show 0 ≤ 8 * C_P * C_P2 * D by positivity)
                linarith
            _ ≤ (((K : ℝ) / 2) / (m : ℝ)) * B_prev * tsW1 b c m j := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right ?_ hm_pos.le) hBp_pos.le)
                  (tsW1_pos hb.ne' hc m j).le
                have hm_k := mul_le_mul_of_nonneg_right h48D (Nat.cast_nonneg K)
                linarith
      have hch_step : (1 + (K : ℝ) / (m : ℝ)) * B_prev =
          D * (((m + K).choose m : ℕ) : ℝ) := by
        dsimp only [B_prev]
        have hid : (m + K) * (m - 1 + K).choose (m - 1) = (m + K).choose m * m := by
          have hc1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (m - 1) K)
          rw [Nat.add_sub_cancel_left] at hc1
          have hc2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m K)
          rw [Nat.add_sub_cancel_left] at hc2
          have hfm : m.factorial = m * (m - 1).factorial := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
            rw [show m - 1 + 1 = m by omega]
          have hfmk : (m + K).factorial = (m + K) * (m - 1 + K).factorial := by
            conv_lhs => rw [show m + K = (m - 1 + K) + 1 by omega, Nat.factorial_succ]
            rw [show m - 1 + K + 1 = m + K by omega]
          apply Nat.eq_of_mul_eq_mul_right
            (mul_pos (Nat.factorial_pos (m - 1)) (Nat.factorial_pos K))
          calc
            (m + K) * (m - 1 + K).choose (m - 1) * ((m - 1).factorial * K.factorial)
              = (m + K) * ((m - 1 + K).choose (m - 1) * (m - 1).factorial * K.factorial) := by ring
            _ = (m + K).factorial := by rw [hc1, ← hfmk]
            _ = (m + K).choose m * m.factorial * K.factorial := hc2.symm
            _ = (m + K).choose m * m * ((m - 1).factorial * K.factorial) := by
              rw [hfm]
              ring
        have hid_r : (((m + K : ℕ) : ℝ)) * ((((m - 1 + K).choose (m - 1) : ℕ)) : ℝ) =
            ((((m + K).choose m : ℕ)) : ℝ) * (m : ℝ) := by
          have hc : ((((m + K) * (m - 1 + K).choose (m - 1) : ℕ)) : ℝ) =
              ((((m + K).choose m * m : ℕ)) : ℝ) := by exact_mod_cast hid
          push_cast at hc ⊢
          exact hc
        have h1K : 1 + (K : ℝ) / (m : ℝ) = ((m + K : ℕ) : ℝ) / (m : ℝ) := by
          push_cast
          field_simp [hm_pos.ne']
        rw [h1K, div_mul_eq_mul_div, div_eq_iff hm_pos.ne']
        linear_combination D * hid_r
      set S_a := ((j + 2 : ℕ) : ℂ) * tsY b c (m - 1) (j + 1)
      set S_b := ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)
      set S_c := ∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsU b c (m - 1) (j - r + 1)
      set S_d := (tsEigenvalue b c m : ℂ) * tsPCoeff b c (j + 1)
      set S_e := ∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1)
      have htri1 := norm_add_le (S_a + S_b + S_c + S_d) S_e
      have htri2 := norm_add_le (S_a + S_b + S_c) S_d
      have htri3 := norm_add_le (S_a + S_b) S_c
      have htri4 := norm_add_le S_a S_b
      have hlin_sum : ((21 * Real.exp 1 * C_A1 * ‖χ₀‖) / (m : ℝ)) * B_prev * tsW1 b c m j +
          ((8 * C_Q0 * C_P2 * ‖χ₀‖) / (m : ℝ)) * B_prev * tsW1 b c m j +
          (C_P / (m : ℝ)) * B_prev * tsW1 b c m j ≤
          (((K : ℝ) / 2) / (m : ℝ)) * B_prev * tsW1 b c m j := by
        have hrw : ((21 * Real.exp 1 * C_A1 * ‖χ₀‖) / (m : ℝ)) * B_prev * tsW1 b c m j +
            ((8 * C_Q0 * C_P2 * ‖χ₀‖) / (m : ℝ)) * B_prev * tsW1 b c m j +
            (C_P / (m : ℝ)) * B_prev * tsW1 b c m j =
            ((21 * Real.exp 1 * C_A1 * ‖χ₀‖ + 8 * C_Q0 * C_P2 * ‖χ₀‖ + C_P) / (m : ℝ)) *
              B_prev * tsW1 b c m j := by ring
        rw [hrw]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ?_ hm_pos.le) hBp_pos.le) (tsW1_pos hb.ne' hc m j).le
        dsimp only [C_lin] at hK_lin; linarith
      have htot_eq : B_prev * tsW1 b c m j +
          (((K : ℝ) / 2) / (m : ℝ)) * B_prev * tsW1 b c m j +
          (((K : ℝ) / 2) / (m : ℝ)) * B_prev * tsW1 b c m j =
          D * (((m + K).choose m : ℕ) : ℝ) * tsW1 b c m j := by
        rw [← hch_step]; ring
      linarith

end Papers.arxiv_2509_14763
