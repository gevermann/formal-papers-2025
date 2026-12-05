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

public import Papers.arxiv_2509_14763.TwoSingularitiesWKBStep

/-!
# Barrier Potential and Weighted Convolution Bounds for Section 5 (`arXiv:2509.14763`)

Establishes the uniform global `tsW1` majorant `‖tsY b c m j‖ ≤ C_glob * tsW1 b c m j`
(`exists_tsY_global_bound`) and quadratic nonlinear forcing rate `exists_tsNonlinear_rate_bound`
via a non-circular two-stage bootstrap:

1. **Barrier and weighted convolution helpers**: defines the potential `tsPsiPot` (`tsPsiPot_def`),
   exponential weight `tsPhi` (`tsPhi_def`), and contraction rate `tsRate` (`tsRate_def`), proving
   transport contraction (`tsPhi_transport_le`) and weighted `tsA1Tilde` convolution bounds
   (`tsA1Tilde_plain_phi_conv_bound`, `tsA1Tilde_sqrt_phi_conv_bound`).
2. **Stage 1 (`exists_tsY_poly_bound`)**: proves the polynomial-binomial majorant
   `‖tsY b c m j‖ ≤ D * ((m + K).choose m) * tsW1 b c m j` for all `m ≥ 1, j ≥ 0` without any
   large-`m` cutoff.
3. **Stage 2 (`exists_tsY_global_bound`, `exists_tsNonlinear_rate_bound`)**: descends `K` steps in
   binomial degree from `((m + K).choose m)` down to `((m + 0).choose m) = 1`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Section 1: Shifted `tsQ0` recurrence and generic `u`-convolution bounds -/

/-- Transport-convolution recurrence (`m ≥ 2`) with `tsA0Coeff` and `ω_1 * tsPCoeff` combined into
`tsQ0` (`tsQ0 b c 0 = 0`) and quadratic terms restricted to `k ∈ Icc 2 (m - 1)`. -/
theorem tsY_recurrence_tsQ0 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    tsY b c m j =
      ((j + 2 : ℕ) : ℂ) * tsY b c (m - 1) (j + 1) +
        (∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)) +
        (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsU b c (m - 1) (j - r + 1)) +
        (tsEigenvalue b c m : ℂ) * tsPCoeff b c (j + 1) +
        ∑ k ∈ Finset.Icc 2 (m - 1), (tsEigenvalue b c k : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1) := by
  rw [tsY_recurrence hb hc hm j]
  have hsp : Finset.Icc 1 (m - 1) = insert 1 (Finset.Icc 2 (m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsp, Finset.sum_insert (by simp)]
  have hq0 : (∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsU b c (m - 1) (j - r + 1)) +
      (tsEigenvalue b c 1 : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - 1) (j - r + 1) =
      ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsU b c (m - 1) (j - r + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsTaylorCoeff_tsQ0 hb hc r]; ring
  linear_combination hq0

/-- Generic `u`-sequence bound from a `tsW1` bound on `y_seq` (`n ≥ 1`). -/
theorem tsU_bound_of_tsY_bound {b c C_P2 M : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hCP2_nn : 0 ≤ C_P2) (hM_nn : 0 ≤ M)
    (hCP2 : ∀ r : ℕ, ‖tsP2InvCoeff b c r‖ ≤ C_P2 / ‖tsSingulant₀ b c‖ ^ r)
    {u_seq y_seq : ℕ → ℂ}
    (hu_eq : ∀ r : ℕ, ((r + 1 : ℕ) : ℂ) * u_seq (r + 1) =
      ∑ s ∈ Finset.range (r + 1), tsP2InvCoeff b c s * y_seq (r - s))
    {n : ℕ} (hn : 1 ≤ n)
    (hy_bd : ∀ q : ℕ, ‖y_seq q‖ ≤ M * tsW1 b c n q) (k : ℕ) :
    ‖u_seq (k + 1)‖ ≤
      (C_P2 * M / (n : ℝ)) *
        (((n + k + 1).factorial : ℝ) /
          (((k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ) *
            ‖tsSingulant₀ b c‖ ^ (n + k + 1))) := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsum_bd : ‖((k + 1 : ℕ) : ℂ) * u_seq (k + 1)‖ ≤
      (C_P2 * M / ‖χ₀‖ ^ (n + k + 1)) *
        (Real.Gamma ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) /
          ((((k + 1).factorial : ℕ) : ℝ) * (n : ℝ))) := by
    rw [hu_eq k]
    refine (norm_sum_le _ _).trans ?_
    have ht_s : ∀ s ∈ Finset.range (k + 1),
        ‖tsP2InvCoeff b c s * y_seq (k - s)‖ ≤
          (C_P2 * M / ‖χ₀‖ ^ (n + k + 1)) *
            (Real.Gamma ((n : ℝ) + (((k - s) + 1 : ℕ) : ℝ)) /
              ((((k - s) + 1).factorial : ℕ) : ℝ)) := by
      intro s hs
      have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [norm_mul]
      have h1 := hCP2 s
      have h2 := hy_bd (k - s)
      rw [tsW1_def] at h2
      have hgam_eq : ((n + (k - s)).factorial : ℝ) =
          Real.Gamma ((n : ℝ) + (((k - s) + 1 : ℕ) : ℝ)) := by
        have hrw : (n : ℝ) + (((k - s) + 1 : ℕ) : ℝ) = ((n + (k - s) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show n + ((k - s) + 1) = (n + (k - s)) + 1 by omega)
        rw [hrw, Real.Gamma_nat_eq_factorial]
      rw [hgam_eq] at h2
      refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [hχ']
      have hp : ‖χ₀‖ ^ s * ‖χ₀‖ ^ (n + (k - s) + 1) = ‖χ₀‖ ^ (n + k + 1) := by
        rw [← pow_add, show s + (n + (k - s) + 1) = n + k + 1 by omega]
      have hf_ne : ((((k - s) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hR₀.ne', hf_ne]; rw [← hp]; ring
    have hsub_sum : ∑ s ∈ Finset.range (k + 1),
        Real.Gamma ((n : ℝ) + (((k - s) + 1 : ℕ) : ℝ)) /
          ((((k - s) + 1).factorial : ℕ) : ℝ) ≤
        ∑ v ∈ Finset.range (k + 2), Real.Gamma ((n : ℝ) + (v : ℝ)) / (v.factorial : ℝ) := by
      have hrefl : ∑ s ∈ Finset.range (k + 1),
          Real.Gamma ((n : ℝ) + (((k - s) + 1 : ℕ) : ℝ)) /
            ((((k - s) + 1).factorial : ℕ) : ℝ) =
          ∑ u ∈ Finset.range (k + 1),
            Real.Gamma ((n : ℝ) + ((u + 1 : ℕ) : ℝ)) / ((((u + 1).factorial : ℕ) : ℝ)) :=
        Finset.sum_range_reflect
          (fun u ↦ Real.Gamma ((n : ℝ) + ((u + 1 : ℕ) : ℝ)) /
            ((((u + 1).factorial : ℕ) : ℝ))) (k + 1)
      rw [hrefl, Finset.sum_range_succ'
        (fun v ↦ Real.Gamma ((n : ℝ) + (v : ℝ)) / (v.factorial : ℝ)) (k + 1)]
      have h0_nn : 0 ≤ Real.Gamma ((n : ℝ) + ((0 : ℕ) : ℝ)) / ((0 : ℕ).factorial : ℝ) :=
        div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
      linarith
    calc
      ∑ s ∈ Finset.range (k + 1), ‖tsP2InvCoeff b c s * y_seq (k - s)‖
        ≤ (C_P2 * M / ‖χ₀‖ ^ (n + k + 1)) *
            ∑ v ∈ Finset.range (k + 2), Real.Gamma ((n : ℝ) + (v : ℝ)) / (v.factorial : ℝ) :=
          ((Finset.sum_le_sum ht_s).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
      _ = (C_P2 * M / ‖χ₀‖ ^ (n + k + 1)) *
            (Real.Gamma ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) /
              ((((k + 1).factorial : ℕ) : ℝ) * (n : ℝ))) := by
          rw [sum_gamma_div_factorial_eq hn_pos (k + 1)]
  rw [norm_mul, Complex.norm_natCast] at hsum_bd
  have hgam_top : Real.Gamma ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) =
      (((n + k + 1).factorial : ℕ) : ℝ) := by
    have hrw : (n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 = ((n + k + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n + (k + 1) + 1 = (n + k + 1) + 1 by omega)
    rw [hrw, Real.Gamma_nat_eq_factorial]
  rw [hgam_top] at hsum_bd
  rw [← mul_le_mul_iff_right₀ hk1_pos]
  refine hsum_bd.trans_eq ?_
  have hf_ne : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hk1_pos.ne', hn_pos.ne', hf_ne, hR₀.ne']

private lemma inv_mul_factorial_le_two_div_succ {u : ℕ} (hu : 1 ≤ u) :
    (1 : ℝ) / ((u : ℝ) * (u.factorial : ℝ)) ≤ 2 / (((u + 1).factorial : ℕ) : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have huf_pos : (0 : ℝ) < (u.factorial : ℝ) := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, div_le_div_iff₀ (mul_pos hu_pos huf_pos) (by positivity)]
  have hle : ((u + 1 : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
    push_cast; linarith [show (1 : ℝ) ≤ (u : ℝ) from Nat.one_le_cast.mpr hu]
  have hmul := mul_le_mul_of_nonneg_right hle huf_pos.le
  linarith

/-- Generic `tsQ0`-convolution bound (`m ≥ 2`), exploiting `tsQ0 b c 0 = 0` to gain
`1 / (m - 1)^2`. -/
theorem tsQ0_conv_bound_of_tsY_bound {b c C_Q0 C_P2 M : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hCQ0_nn : 0 ≤ C_Q0) (hCP2_nn : 0 ≤ C_P2) (hM_nn : 0 ≤ M)
    (hCQ0 : ∀ r : ℕ, ‖tsTaylorCoeff (tsQ0 b c) r‖ ≤ C_Q0 / ‖tsSingulant₀ b c‖ ^ r)
    (hCP2 : ∀ r : ℕ, ‖tsP2InvCoeff b c r‖ ≤ C_P2 / ‖tsSingulant₀ b c‖ ^ r)
    {u_seq y_seq : ℕ → ℂ}
    (hu_eq : ∀ r : ℕ, ((r + 1 : ℕ) : ℂ) * u_seq (r + 1) =
      ∑ s ∈ Finset.range (r + 1), tsP2InvCoeff b c s * y_seq (r - s))
    {m : ℕ} (hm : 2 ≤ m)
    (hy_bd : ∀ q : ℕ, ‖y_seq q‖ ≤ M * tsW1 b c (m - 1) q) (j : ℕ) :
    ‖∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * u_seq (j - r + 1)‖ ≤
      ((2 * C_Q0 * C_P2 * ‖tsSingulant₀ b c‖) / ((m - 1 : ℕ) : ℝ) ^ 2) *
        M * tsW1 b c m j := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_ne j 0 with rfl | hj_ne
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsTaylorCoeff_zero_idx,
      tsQ0_zero hb hc, zero_mul, norm_zero]
    have hw := (tsW1_pos hb.ne' hc m 0).le
    positivity
  · have hsp : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp), tsTaylorCoeff_zero_idx, tsQ0_zero hb hc,
      zero_mul, zero_add]
    refine (norm_sum_le _ _).trans ?_
    have ht_r : ∀ r ∈ Finset.Icc 1 j,
        ‖tsTaylorCoeff (tsQ0 b c) r * u_seq (j - r + 1)‖ ≤
          ((2 * C_Q0 * C_P2 * M) / (((m - 1 : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j))) *
            (Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j - r + 2 : ℕ) : ℝ)) /
              ((((j - r + 2).factorial : ℕ) : ℝ))) := by
      intro r hr
      have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
      rw [norm_mul]
      have hu := tsU_bound_of_tsY_bound hb.ne' hc hCP2_nn hM_nn hCP2 hu_eq
        (by omega : 1 ≤ m - 1) hy_bd (j - r)
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [hχ'] at hu
      have hinv2 := inv_mul_factorial_le_two_div_succ (show 1 ≤ j - r + 1 by omega)
      have hu2 : ‖u_seq (j - r + 1)‖ ≤
          (2 * C_P2 * M / ((m - 1 : ℕ) : ℝ)) *
            ((((m - 1 + (j - r) + 1).factorial : ℕ) : ℝ) /
              ((((j - r + 2).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m - 1 + (j - r) + 1))) := by
        refine hu.trans ?_
        have h1 : (((m - 1 + (j - r) + 1).factorial : ℕ) : ℝ) /
            (((j - r + 1 : ℕ) : ℝ) * (((j - r + 1).factorial : ℕ) : ℝ) *
              ‖χ₀‖ ^ (m - 1 + (j - r) + 1)) =
            ((((m - 1 + (j - r) + 1).factorial : ℕ) : ℝ) / ‖χ₀‖ ^ (m - 1 + (j - r) + 1)) *
              ((1 : ℝ) / (((j - r + 1 : ℕ) : ℝ) * (((j - r + 1).factorial : ℕ) : ℝ))) := by ring
        rw [h1]
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinv2 (by positivity)) (by positivity)).trans_eq ?_
        rw [show (j - r + 1) + 1 = j - r + 2 by omega]; ring
      have hgam_eq : (((m - 1 + (j - r) + 1).factorial : ℕ) : ℝ) =
          Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j - r + 2 : ℕ) : ℝ)) := by
        have hrw : ((m - 1 : ℕ) : ℝ) + ((j - r + 2 : ℕ) : ℝ) =
            ((m - 1 + (j - r) + 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show (m - 1) + (j - r + 2) = (m - 1 + (j - r) + 1) + 1 by omega)
        rw [hrw, Real.Gamma_nat_eq_factorial]
      rw [hgam_eq] at hu2
      refine (mul_le_mul (hCQ0 r) hu2 (norm_nonneg _) (by positivity)).trans_eq ?_
      have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (m - 1 + (j - r) + 1) = ‖χ₀‖ ^ (m + j) := by
        rw [← pow_add, show r + (m - 1 + (j - r) + 1) = m + j by omega]
      have hf_ne : (((j - r + 2).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hR₀.ne', hm1_pos.ne', hf_ne]; rw [← hp]; ring
    have hsub_sum : ∑ r ∈ Finset.Icc 1 j,
        Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j - r + 2 : ℕ) : ℝ)) /
          ((((j - r + 2).factorial : ℕ) : ℝ)) ≤
        ∑ v ∈ Finset.range (j + 2),
          Real.Gamma (((m - 1 : ℕ) : ℝ) + (v : ℝ)) / (v.factorial : ℝ) := by
      have hbij : ∑ r ∈ Finset.Icc 1 j,
          Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j - r + 2 : ℕ) : ℝ)) /
            ((((j - r + 2).factorial : ℕ) : ℝ)) =
          ∑ v ∈ Finset.Icc 2 (j + 1),
            Real.Gamma (((m - 1 : ℕ) : ℝ) + (v : ℝ)) / (v.factorial : ℝ) := by
        refine Finset.sum_bij (fun r _ ↦ j - r + 2) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
        · intro v hv; rw [Finset.mem_Icc] at hv
          exact ⟨j + 2 - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intros; rfl
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦
        div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
      intro v hv; rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega
    calc
      ∑ r ∈ Finset.Icc 1 j, ‖tsTaylorCoeff (tsQ0 b c) r * u_seq (j - r + 1)‖
        ≤ ((2 * C_Q0 * C_P2 * M) / (((m - 1 : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j))) *
            ∑ v ∈ Finset.range (j + 2),
              Real.Gamma (((m - 1 : ℕ) : ℝ) + (v : ℝ)) / (v.factorial : ℝ) :=
          ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
      _ = ((2 * C_Q0 * C_P2 * ‖χ₀‖) / ((m - 1 : ℕ) : ℝ) ^ 2) * M * tsW1 b c m j := by
          rw [sum_gamma_div_factorial_eq hm1_pos (j + 1)]
          have hgam_top : Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) =
              (((m + j).factorial : ℕ) : ℝ) := by
            have hrw : ((m - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 = ((m + j : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show (m - 1) + (j + 1) + 1 = (m + j) + 1 by omega)
            rw [hrw, Real.Gamma_nat_eq_factorial]
          have hχ' : tsSingulant₀ b c = χ₀ := rfl
          rw [hgam_top, tsW1_def, hχ', pow_succ ‖χ₀‖ (m + j)]
          have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hR₀.ne', hm1_pos.ne', hj1f]

/-- Generic `tsPCoeff`-convolution bound (`n ≥ 1`) for quadratic terms. -/
theorem tsPCoeff_conv_bound_of_tsY_bound {b c C_P C_P2 M : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hCP_pos : 0 < C_P) (hCP2_nn : 0 ≤ C_P2) (hM_nn : 0 ≤ M)
    (hCP : ∀ r : ℕ,
      ‖tsPCoeff b c r‖ ≤ C_P / (Real.sqrt ((r : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ r))
    (hCP2 : ∀ r : ℕ, ‖tsP2InvCoeff b c r‖ ≤ C_P2 / ‖tsSingulant₀ b c‖ ^ r)
    {u_seq y_seq : ℕ → ℂ}
    (hu_eq : ∀ r : ℕ, ((r + 1 : ℕ) : ℂ) * u_seq (r + 1) =
      ∑ s ∈ Finset.range (r + 1), tsP2InvCoeff b c s * y_seq (r - s))
    {n : ℕ} (hn : 1 ≤ n)
    (hy_bd : ∀ q : ℕ, ‖y_seq q‖ ≤ M * tsW1 b c n q) (j : ℕ) :
    ‖∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * u_seq (j - r + 1)‖ ≤
      ((2 * C_P * C_P2) / (n : ℝ) ^ 2) * M *
        (((n + j + 2).factorial : ℝ) /
          ((((j + 2).factorial : ℕ) : ℝ) * ‖tsSingulant₀ b c‖ ^ (n + j + 1))) := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (norm_sum_le _ _).trans ?_
  have ht_r : ∀ r ∈ Finset.range (j + 1),
      ‖tsPCoeff b c r * u_seq (j - r + 1)‖ ≤
        ((2 * C_P * C_P2 * M) / ((n : ℝ) * ‖χ₀‖ ^ (n + j + 1))) *
          (Real.Gamma ((n : ℝ) + ((j - r + 2 : ℕ) : ℝ)) /
            ((((j - r + 2).factorial : ℕ) : ℝ))) := by
    intro r hr
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [norm_mul]
    have hp_plain : ‖tsPCoeff b c r‖ ≤ C_P / ‖χ₀‖ ^ r := by
      have hsq : 1 ≤ Real.sqrt ((r : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((r : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) r])
      exact (hCP r).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ r)
        (le_mul_of_one_le_left (pow_nonneg hR₀.le r) hsq))
    have hu := tsU_bound_of_tsY_bound hb hc hCP2_nn hM_nn hCP2 hu_eq hn hy_bd (j - r)
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [hχ'] at hu
    have hinv2 := inv_mul_factorial_le_two_div_succ (show 1 ≤ j - r + 1 by omega)
    have hu2 : ‖u_seq (j - r + 1)‖ ≤
        (2 * C_P2 * M / (n : ℝ)) *
          ((((n + (j - r) + 1).factorial : ℕ) : ℝ) /
            ((((j - r + 2).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (n + (j - r) + 1))) := by
      refine hu.trans ?_
      have h1 : (((n + (j - r) + 1).factorial : ℕ) : ℝ) /
          (((j - r + 1 : ℕ) : ℝ) * (((j - r + 1).factorial : ℕ) : ℝ) *
            ‖χ₀‖ ^ (n + (j - r) + 1)) =
          ((((n + (j - r) + 1).factorial : ℕ) : ℝ) / ‖χ₀‖ ^ (n + (j - r) + 1)) *
            ((1 : ℝ) / (((j - r + 1 : ℕ) : ℝ) * (((j - r + 1).factorial : ℕ) : ℝ))) := by ring
      rw [h1]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinv2 (by positivity)) (by positivity)).trans_eq ?_
      rw [show (j - r + 1) + 1 = j - r + 2 by omega]; ring
    have hgam_eq : (((n + (j - r) + 1).factorial : ℕ) : ℝ) =
        Real.Gamma ((n : ℝ) + ((j - r + 2 : ℕ) : ℝ)) := by
      have hrw : (n : ℝ) + ((j - r + 2 : ℕ) : ℝ) = ((n + (j - r) + 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n + (j - r + 2) = (n + (j - r) + 1) + 1 by omega)
      rw [hrw, Real.Gamma_nat_eq_factorial]
    rw [hgam_eq] at hu2
    refine (mul_le_mul hp_plain hu2 (norm_nonneg _) (by positivity)).trans_eq ?_
    have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (n + (j - r) + 1) = ‖χ₀‖ ^ (n + j + 1) := by
      rw [← pow_add, show r + (n + (j - r) + 1) = n + j + 1 by omega]
    have hf_ne : (((j - r + 2).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hR₀.ne', hn_pos.ne', hf_ne]; rw [← hp]; ring
  have hsub_sum : ∑ r ∈ Finset.range (j + 1),
      Real.Gamma ((n : ℝ) + ((j - r + 2 : ℕ) : ℝ)) / ((((j - r + 2).factorial : ℕ) : ℝ)) ≤
      ∑ v ∈ Finset.range (j + 3), Real.Gamma ((n : ℝ) + (v : ℝ)) / (v.factorial : ℝ) := by
    have hrefl : ∑ r ∈ Finset.range (j + 1),
        Real.Gamma ((n : ℝ) + ((j - r + 2 : ℕ) : ℝ)) / ((((j - r + 2).factorial : ℕ) : ℝ)) =
        ∑ u ∈ Finset.range (j + 1),
          Real.Gamma ((n : ℝ) + ((u + 2 : ℕ) : ℝ)) / ((((u + 2).factorial : ℕ) : ℝ)) :=
      Finset.sum_range_reflect
        (fun u ↦ Real.Gamma ((n : ℝ) + ((u + 2 : ℕ) : ℝ)) /
          ((((u + 2).factorial : ℕ) : ℝ))) (j + 1)
    rw [hrefl, Finset.sum_range_succ'
      (fun v ↦ Real.Gamma ((n : ℝ) + (v : ℝ)) / (v.factorial : ℝ)) (j + 2),
      Finset.sum_range_succ' (fun v ↦ Real.Gamma ((n : ℝ) + ((v + 1 : ℕ) : ℝ)) /
      ((((v + 1).factorial : ℕ) : ℝ))) (j + 1)]
    have h0 : 0 ≤ Real.Gamma ((n : ℝ) + ((0 : ℕ) : ℝ)) / ((0 : ℕ).factorial : ℝ) :=
      div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
    have h1 : 0 ≤ Real.Gamma ((n : ℝ) + ((0 + 1 : ℕ) : ℝ)) /
        (((0 + 1 : ℕ).factorial : ℕ) : ℝ) :=
      div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
    linarith
  calc
    ∑ r ∈ Finset.range (j + 1), ‖tsPCoeff b c r * u_seq (j - r + 1)‖
      ≤ ((2 * C_P * C_P2 * M) / ((n : ℝ) * ‖χ₀‖ ^ (n + j + 1))) *
          ∑ v ∈ Finset.range (j + 3), Real.Gamma ((n : ℝ) + (v : ℝ)) / (v.factorial : ℝ) :=
        ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
    _ = ((2 * C_P * C_P2) / (n : ℝ) ^ 2) * M *
          (((n + j + 2).factorial : ℝ) /
            ((((j + 2).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (n + j + 1))) := by
        rw [sum_gamma_div_factorial_eq hn_pos (j + 2)]
        have hgam_top : Real.Gamma ((n : ℝ) + ((j + 2 : ℕ) : ℝ) + 1) =
            (((n + j + 2).factorial : ℕ) : ℝ) := by
          have hrw : (n : ℝ) + ((j + 2 : ℕ) : ℝ) + 1 = ((n + j + 2 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show n + (j + 2) + 1 = (n + j + 2) + 1 by omega)
          rw [hrw, Real.Gamma_nat_eq_factorial]
        rw [hgam_top]
        have hj2f : (((j + 2).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hR₀.ne', hn_pos.ne', hj2f]

/-! ### Section 2: Barrier potential `tsPsiPot`, `tsPhi`, `tsRate`, and `tsA1Tilde` convolutions -/

/-- Barrier potential `Ψ(m, j) = B₁ √(m / (m + j)) - 1 / √m`. -/
def tsPsiPot (B₁ : ℝ) (m j : ℕ) : ℝ :=
  B₁ * Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) - 1 / Real.sqrt (m : ℝ)

/-- Exponential barrier factor `Φ(m, j) = exp(tsPsiPot B₁ m j)`. -/
def tsPhi (B₁ : ℝ) (m j : ℕ) : ℝ :=
  Real.exp (tsPsiPot B₁ m j)

/-- Strict 1-step contraction rate `1 / √(m (m + j)) + 1 / (m √m)`. -/
def tsRate (m j : ℕ) : ℝ :=
  1 / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) + 1 / ((m : ℝ) * Real.sqrt (m : ℝ))

theorem tsPsiPot_def (B₁ : ℝ) (m j : ℕ) :
    tsPsiPot B₁ m j = B₁ * Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) - 1 / Real.sqrt (m : ℝ) := by
  rw [tsPsiPot]

theorem tsPhi_def (B₁ : ℝ) (m j : ℕ) : tsPhi B₁ m j = Real.exp (tsPsiPot B₁ m j) := by
  rw [tsPhi]

theorem tsRate_def (m j : ℕ) :
    tsRate m j =
      1 / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) + 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
  rw [tsRate]

theorem tsPhi_pos (B₁ : ℝ) (m j : ℕ) : 0 < tsPhi B₁ m j := by
  rw [tsPhi_def]; exact Real.exp_pos _

theorem tsRate_pos {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : 0 < tsRate m j := by
  rw [tsRate_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem tsPhi_bounds {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    Real.exp (-1) ≤ tsPhi B₁ m j ∧ tsPhi B₁ m j ≤ Real.exp B₁ := by
  rw [tsPhi_def, tsPsiPot_def]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_m : 1 ≤ Real.sqrt (m : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm1
  have hinv_le : 1 / Real.sqrt (m : ℝ) ≤ 1 := div_le_one_of_le₀ hsq_m (Real.sqrt_nonneg _)
  have hinv_nn : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
  have hrat_le : (m : ℝ) / ((m + j : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_add_right m j)) hmj_pos.le
  have hsq_le : Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) ≤ 1 := by
    calc Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrat_le
      _ = 1 := Real.sqrt_one
  have hB_nn : 0 ≤ B₁ * Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) :=
    mul_nonneg hB₁ (Real.sqrt_nonneg _)
  have hB_le : B₁ * Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) ≤ B₁ :=
    (mul_le_mul_of_nonneg_left hsq_le hB₁).trans_eq (mul_one B₁)
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

theorem inv_tsPhi_le {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    1 / tsPhi B₁ m j ≤ Real.exp 1 := by
  have hlb := (tsPhi_bounds hB₁ hm j).1
  exact (one_div_le_one_div_of_le (Real.exp_pos _) hlb).trans_eq
    (by rw [one_div, ← Real.exp_neg, neg_neg])

theorem tsPhi_pred_le {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    tsPhi B₁ (m - 1) j ≤ tsPhi B₁ m j := by
  rw [tsPhi_def, tsPhi_def, Real.exp_le_exp, tsPsiPot_def, tsPsiPot_def]
  have hm1_pos : (0 : ℝ) < ((m - 1 + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_le : ((m - 1 : ℕ) : ℝ) / ((m - 1 + j : ℕ) : ℝ) ≤ (m : ℝ) / ((m + j : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hm1_pos hmj_pos]
    exact_mod_cast (show (m - 1) * (m + j) ≤ m * (m - 1 + j) by
      have : (m - 1) * (m + j) + j = m * (m - 1 + j) := by
        rcases m with _ | m'
        · omega
        · simp only [Nat.add_sub_cancel]; ring
      omega)
  have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hB₁
  have h2 : 1 / Real.sqrt (m : ℝ) ≤ 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
  linarith

theorem inv_add_le_tsRate {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    1 / ((m + j : ℕ) : ℝ) ≤ tsRate m j := by
  rw [tsRate_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_le : Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) ≤ ((m + j : ℕ) : ℝ) := by
    have h1 : (m : ℝ) * ((m + j : ℕ) : ℝ) ≤ ((m + j : ℕ) : ℝ) ^ 2 := by
      have hle : (m : ℝ) ≤ ((m + j : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right m j)
      nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hmj_pos.le)
  have h1 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hm_pos hmj_pos)) hsq_le
  have h2 : 0 ≤ 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by positivity
  linarith

theorem inv_mul_add_le_tsRate {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    1 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) ≤ (1 / Real.sqrt (m : ℝ)) * tsRate m j := by
  rw [tsRate_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmj1 : (1 : ℝ) ≤ ((m + j : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by linarith
  have hsq_mj : Real.sqrt ((m + j : ℕ) : ℝ) ≤ ((m + j : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left hmj_pos.le]; nlinarith
  have hprod : Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) =
      (m : ℝ) * Real.sqrt ((m + j : ℕ) : ℝ) := by
    rw [Real.sqrt_mul hm_pos.le, ← mul_assoc, Real.mul_self_sqrt hm_pos.le]
  have h1 : 1 / ((m : ℝ) * ((m + j : ℕ) : ℝ)) ≤
      (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) := by
    rw [one_div_mul_one_div, hprod]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq_mj hm_pos.le)
  have hextra : 0 ≤ (1 / Real.sqrt (m : ℝ)) * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by positivity
  linarith

theorem inv_sq_le_tsRate {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    1 / (m : ℝ) ^ 2 ≤ (1 / Real.sqrt (m : ℝ)) * tsRate m j := by
  rw [tsRate_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have heq : 1 / (m : ℝ) ^ 2 =
      (1 / Real.sqrt (m : ℝ)) * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
    rw [one_div_mul_one_div]
    congr 1
    calc
      (m : ℝ) ^ 2 = (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [Real.mul_self_sqrt hm_pos.le]; ring
      _ = Real.sqrt (m : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by ring
  have hextra : 0 ≤ (1 / Real.sqrt (m : ℝ)) *
      (1 / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) := by positivity
  linarith

/-- One-step transport contraction of `tsPhi` for `m ≥ 2` and `2 * (B₁ + 2) ≤ m`. -/
theorem tsPhi_transport_le {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {m : ℕ} (hm : 2 ≤ m)
    (hm_large : 2 * (B₁ + 2) ≤ (m : ℝ)) (j : ℕ) :
    tsPhi B₁ (m - 1) (j + 1) ≤
      (1 - (B₁ / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) -
        (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ))) * tsPhi B₁ m j := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  -- Potential drop `t := tsPsiPot B₁ m j - tsPsiPot B₁ (m - 1) (j + 1)`
  set t := tsPsiPot B₁ m j - tsPsiPot B₁ (m - 1) (j + 1)
  have hsq_diff_lb : 1 / (2 * Real.sqrt (m : ℝ)) ≤
      Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
    have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
    have hprod : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
      calc
        (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))
          = Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
        _ = (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by
            rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]
        _ = 1 := by rw [hm1_eq]; ring
    have hle : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      linarith [Real.sqrt_le_sqrt (Nat.cast_le.mpr (show m - 1 ≤ m by omega))]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (m : ℝ),
      show 0 ≤ Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) from
        sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))]
  have hsub_inv : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
      (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
        (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by
    field_simp [(Real.sqrt_pos.mpr hm1_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
  have ht_lb : (B₁ / 2) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
      (1 / 2) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ t := by
    have hmj_id : m - 1 + (j + 1) = m + j := by omega
    dsimp only [t]
    rw [tsPsiPot_def, tsPsiPot_def, hmj_id]
    have h1 : (B₁ / 2) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) ≤
        B₁ * (Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) -
          Real.sqrt (((m - 1 : ℕ) : ℝ) / ((m + j : ℕ) : ℝ))) := by
      rw [Real.sqrt_div hm_pos.le, Real.sqrt_div hm1_pos.le, ← sub_div,
        Real.sqrt_mul hm_pos.le]
      have hd := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_diff_lb hB₁) (Real.sqrt_nonneg ((m + j : ℕ) : ℝ))
      calc
        (B₁ / 2) / (Real.sqrt (m : ℝ) * Real.sqrt ((m + j : ℕ) : ℝ))
          = B₁ * (1 / (2 * Real.sqrt (m : ℝ))) / Real.sqrt ((m + j : ℕ) : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hmj_pos).ne']
        _ ≤ B₁ * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
              Real.sqrt ((m + j : ℕ) : ℝ) := hd
        _ = B₁ * ((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
              Real.sqrt ((m + j : ℕ) : ℝ)) := mul_div_assoc _ _ _
    have h2 : (1 / 2) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) := by
      rw [hsub_inv]
      have hden_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
            ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
                (Real.sqrt_nonneg _)
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      calc
        (1 / 2) / ((m : ℝ) * Real.sqrt (m : ℝ))
          = (1 / (2 * Real.sqrt (m : ℝ))) / (m : ℝ) := by
            field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
        _ ≤ (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) / (m : ℝ) :=
            div_le_div_of_nonneg_right hsq_diff_lb hm_pos.le
        _ ≤ (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
              (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) :=
            div_le_div_of_nonneg_left
              (sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))))
              (by positivity) hden_le
    rw [mul_sub] at h1
    linarith
  have ht_ub : t ≤ 1 := by
    have hmj_id : m - 1 + (j + 1) = m + j := by omega
    dsimp only [t]
    rw [tsPsiPot_def, tsPsiPot_def, hmj_id]
    have hsq_diff_ub : Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) ≤
        1 / Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      have hprod : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
        calc
          (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))
            = Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
          _ = (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by
              rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]
          _ = 1 := by rw [hm1_eq]; ring
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hm1_pos)]
      have hle : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤
          Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by linarith [Real.sqrt_nonneg (m : ℝ)]
      nlinarith [show 0 ≤ Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) from
        sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))]
    have h1 : B₁ * (Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) -
        Real.sqrt (((m - 1 : ℕ) : ℝ) / ((m + j : ℕ) : ℝ))) ≤
        B₁ / ((m - 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_div hm_pos.le, Real.sqrt_div hm1_pos.le, ← sub_div]
      have hmj_ge : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt ((m + j : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
      calc
        B₁ * ((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) / Real.sqrt ((m + j : ℕ) : ℝ))
          ≤ B₁ * ((1 / Real.sqrt ((m - 1 : ℕ) : ℝ)) / Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hsq_diff_ub (Real.sqrt_pos.mpr hm1_pos) hmj_ge) hB₁
        _ = B₁ / ((m - 1 : ℕ) : ℝ) := by
            rw [div_div, Real.mul_self_sqrt hm1_pos.le, mul_one_div]
    have h2 : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) ≤
        1 / ((m - 1 : ℕ) : ℝ) := by
      rw [hsub_inv]
      calc
        (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ))
          ≤ (1 / Real.sqrt ((m - 1 : ℕ) : ℝ)) /
              (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
            div_le_div₀ (by positivity) hsq_diff_ub (by positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
                (Real.sqrt_nonneg _))
        _ ≤ 1 / ((m - 1 : ℕ) : ℝ) := by
            rw [Real.mul_self_sqrt hm1_pos.le]
            have hs1 : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 1 := by
              refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ Real.sqrt ((m - 1 : ℕ) : ℝ) :=
                  Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (by omega))
            exact div_le_div_of_nonneg_right hs1 hm1_pos.le
    have hsum_le : (B₁ + 1) / ((m - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hm1_pos, hm1_eq]; linarith
    rw [mul_sub] at h1; rw [add_div] at hsum_le
    linarith
  -- For `0 ≤ t ≤ 1`, `exp(-t) ≤ 1 / (1 + t) ≤ 1 - t / 2`!
  have hexp_neg : Real.exp (-t) ≤ 1 - t / 2 := by
    have ht_nn : 0 ≤ t := (by positivity : (0 : ℝ) ≤ (B₁ / 2) /
      Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) + (1 / 2) / ((m : ℝ) * Real.sqrt (m : ℝ))).trans ht_lb
    have h1t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hinv : Real.exp (-t) ≤ 1 / (1 + t) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h1t
    have halg : 1 / (1 + t) ≤ 1 - t / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact hinv.trans halg
  have hphi_eq : tsPhi B₁ (m - 1) (j + 1) = Real.exp (-t) * tsPhi B₁ m j := by
    rw [tsPhi_def, tsPhi_def, ← Real.exp_add]
    congr 1; dsimp only [t]; ring
  rw [hphi_eq]
  refine mul_le_mul_of_nonneg_right ?_ (tsPhi_pos B₁ m j).le
  have hdiv2 : (B₁ / 4) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
      (1 / 4) / ((m : ℝ) * Real.sqrt (m : ℝ)) =
      ((B₁ / 2) / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ)) +
        (1 / 2) / ((m : ℝ) * Real.sqrt (m : ℝ))) / 2 := by ring
  linarith

theorem sum_telescoping_Icc {a b : ℕ} (f : ℕ → ℝ) (hab : a ≤ b) :
    ∑ q ∈ Finset.Icc a b, (f (q - 1) - f q) = f (a - 1) - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have h1 : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

/-- Universal exponentially damped `1 / √(r + 1)` convolution sum (`m ≥ 1`). -/
theorem sum_inv_sqrt_mul_exp_le {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ∑ r ∈ Finset.range (j + 1),
      (1 / Real.sqrt ((r : ℝ) + 1)) *
        Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) ≤
      21 * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set N := (4 * (m + j)) / m
  have hN_le : (N : ℝ) ≤ 4 * ((m + j : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self (4 * (m + j)) m
  have hN1_gt : 4 * ((m + j : ℕ) : ℝ) / (m : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have hlt : 4 * (m + j) < (N + 1) * m := by
      dsimp only [N]
      have h := Nat.lt_div_mul_add (a := 4 * (m + j)) hm
      linarith
    exact_mod_cast hlt.le
  -- Split `range (j + 1)` into `r ≤ N` and `N < r`
  have ht_r : ∀ r ∈ Finset.range (j + 1),
      (1 / Real.sqrt ((r : ℝ) + 1)) *
        Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) ≤
      (if r ≤ N then 1 / Real.sqrt ((r : ℝ) + 1) else 0) +
        (if N < r then
          (1 / Real.sqrt (((N + 1 : ℕ) : ℝ))) *
            (128 * ((m + j : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2) *
            (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))
        else 0) := by
    intro r _
    by_cases hrN : r ≤ N
    · simp only [hrN, ↓reduceIte, not_lt.mpr hrN, add_zero]
      have hexp_le : Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg r)) hm_pos.le)
          (by positivity))
      exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _)
    · have hgt : N < r := Nat.lt_of_not_ge hrN
      simp only [hrN, ↓reduceIte, hgt, zero_add]
      have hr1 : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le N) hgt
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      set x := (r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))
      have hx_pos : 0 < x := by dsimp only [x]; positivity
      have hexp_x : Real.exp (-x) ≤ 4 / x ^ 2 := by
        have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
        have hsq : x ^ 2 / 4 ≤ Real.exp x := by
          calc x ^ 2 / 4 = (x / 2) ^ 2 := by ring
            _ ≤ Real.exp (x / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = Real.exp x := by rw [sq, ← Real.exp_add]; ring_nf
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
        linarith
      have hx_rw : -(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ)) = -x := by
        dsimp only [x]; ring
      have h4x : 4 / x ^ 2 = (64 * ((m + j : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2) * (1 / (r : ℝ) ^ 2) := by
        dsimp only [x]; field_simp [hm_pos.ne', hmj_pos.ne', hr_pos.ne']; ring
      have hsq_r : 1 / (r : ℝ) ^ 2 ≤ 2 * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) := by
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hdiff : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) =
            1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
          field_simp [hr_pos.ne', hr1_pos.ne']; push_cast; ring
        rw [hdiff, mul_one_div, div_le_div_iff₀ (pow_pos hr_pos 2) (mul_pos hr_pos hr1_pos)]
        have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
        push_cast; nlinarith
      have hsr_le : 1 / Real.sqrt ((r : ℝ) + 1) ≤ 1 / Real.sqrt (((N + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by push_cast; exact_mod_cast Nat.succ_le_succ hgt.le))
      rw [hx_rw]
      calc
        (1 / Real.sqrt ((r : ℝ) + 1)) * Real.exp (-x)
          ≤ (1 / Real.sqrt (((N + 1 : ℕ) : ℝ))) * (4 / x ^ 2) :=
            mul_le_mul hsr_le hexp_x (Real.exp_pos _).le (by positivity)
        _ = (1 / Real.sqrt (((N + 1 : ℕ) : ℝ))) *
              (64 * ((m + j : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2) * (1 / (r : ℝ) ^ 2) := by
            rw [h4x]; ring
        _ ≤ (1 / Real.sqrt (((N + 1 : ℕ) : ℝ))) *
              (64 * ((m + j : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2) *
              (2 * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq_r (by positivity)
        _ = (1 / Real.sqrt (((N + 1 : ℕ) : ℝ))) *
              (128 * ((m + j : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2) *
              (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) := by ring
  -- Bound head sum by `5 * √((m + j) / m)`
  have hhead : ∑ r ∈ Finset.range (j + 1),
      (if r ≤ N then 1 / Real.sqrt ((r : ℝ) + 1) else 0) ≤
      5 * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ)) := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.range (j + 1)).filter (· ≤ N) ⊆ Finset.range (N + 1) := by
      intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_inv_sqrt_le_two_sqrt N)
    have hN1_ub : (N : ℝ) + 1 ≤ 5 * (((m + j : ℕ) : ℝ) / (m : ℝ)) := by
      have hmj_m : 1 ≤ ((m + j : ℕ) : ℝ) / (m : ℝ) :=
        (one_le_div hm_pos).mpr (Nat.cast_le.mpr (Nat.le_add_right m j))
      rw [mul_div_assoc] at hN_le
      linarith
    have h25 : 2 * Real.sqrt 5 ≤ 5 := by
      have hsq : (2 * Real.sqrt 5) ^ 2 ≤ (5 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    calc
      ∑ r ∈ (Finset.range (j + 1)).filter (· ≤ N), 1 / Real.sqrt ((r : ℝ) + 1)
        ≤ 2 * Real.sqrt ((N : ℝ) + 1) := h1
      _ ≤ 2 * Real.sqrt (5 * (((m + j : ℕ) : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN1_ub) zero_le_two
      _ = (2 * Real.sqrt 5) * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 5 * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right h25 (Real.sqrt_nonneg _)
  -- Bound tail sum by `16 * √((m + j) / m)`
  have htail : ∑ r ∈ Finset.range (j + 1),
      (if N < r then
        (1 / Real.sqrt (((N + 1 : ℕ) : ℝ))) *
          (128 * ((m + j : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2) *
          (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))
      else 0) ≤
      16 * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ)) := by
    rw [← Finset.sum_filter]
    by_cases hNj : N + 1 ≤ j
    · have hfilt : (Finset.range (j + 1)).filter (fun r ↦ N < r) = Finset.Icc (N + 1) j := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt, ← Finset.mul_sum]
      set g : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
      have htel : ∑ r ∈ Finset.Icc (N + 1) j, (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) ≤
          1 / ((N + 1 : ℕ) : ℝ) := by
        have hcongr : ∑ r ∈ Finset.Icc (N + 1) j, (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) =
            ∑ r ∈ Finset.Icc (N + 1) j, (g (r - 1) - g r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr1 : 1 ≤ r := (Nat.succ_pos N).trans_le (Finset.mem_Icc.mp hr).1
          dsimp only [g]
          rw [show r - 1 + 1 = r by omega]
        rw [hcongr, sum_telescoping_Icc g hNj]
        dsimp only [g]
        rw [Nat.add_sub_cancel]
        have hj1_nn : 0 ≤ 1 / ((j + 1 : ℕ) : ℝ) := by positivity
        linarith
      have hinv_N1 : 1 / ((N + 1 : ℕ) : ℝ) ≤ (m : ℝ) / (4 * ((m + j : ℕ) : ℝ)) :=
        (one_div_le_one_div_of_le (by positivity) hN1_gt).trans_eq
          (by field_simp [hm_pos.ne', hmj_pos.ne'])
      have hsq_N1 : 1 / Real.sqrt (((N + 1 : ℕ) : ℝ)) ≤
          (1 / 2) * Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ)) := by
        have h1 := one_div_le_one_div_of_le
          (Real.sqrt_pos.mpr (show 0 < 4 * ((m + j : ℕ) : ℝ) / (m : ℝ) by positivity))
          (Real.sqrt_le_sqrt hN1_gt)
        refine h1.trans_eq ?_
        rw [show 4 * ((m + j : ℕ) : ℝ) / (m : ℝ) = 4 * (((m + j : ℕ) : ℝ) / (m : ℝ)) by ring,
          Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          Real.sqrt_div hmj_pos.le, Real.sqrt_div hm_pos.le]
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hmj_pos).ne']
      calc
        ((1 / Real.sqrt (((N + 1 : ℕ) : ℝ))) *
            (128 * ((m + j : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
            ∑ r ∈ Finset.Icc (N + 1) j, (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ))
          ≤ (((1 / 2) * Real.sqrt ((m : ℝ) / ((m + j : ℕ) : ℝ))) *
              (128 * ((m + j : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
              ((m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right hsq_N1 (by positivity))
              (htel.trans hinv_N1)
              (Finset.sum_nonneg fun r hr ↦ sub_nonneg.mpr
                (one_div_le_one_div_of_le (Nat.cast_pos.mpr
                  ((Nat.succ_pos N).trans_le (Finset.mem_Icc.mp hr).1))
                  (Nat.cast_le.mpr (Nat.le_succ r))))
              (by positivity)
        _ = 16 * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ)) := by
            rw [Real.sqrt_div hm_pos.le, Real.sqrt_div hmj_pos.le]
            have hsm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
            have hsmj : Real.sqrt ((m + j : ℕ) : ℝ) ^ 2 = ((m + j : ℕ) : ℝ) :=
              Real.sq_sqrt hmj_pos.le
            field_simp [hm_pos.ne', hmj_pos.ne',
              (Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hmj_pos).ne']
            rw [hsm, hsmj]; ring
    · have hemp : (Finset.range (j + 1)).filter (fun r ↦ N < r) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty]; positivity
  exact ((Finset.sum_le_sum ht_r).trans_eq (Finset.sum_add_distrib)).trans
    ((add_le_add hhead htail).trans_eq (by ring))

/-- Step ratio `q ↦ q + 1` for `tsPhi B₁ (m - 1) q * ((m - 1 + q)! / (q + 1)!)`. -/
private lemma tsPhi_fac_step_le {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {m : ℕ} (hm : 4 ≤ m) (q : ℕ) :
    tsPhi B₁ (m - 1) q * ((((m - 1 + q).factorial : ℕ) : ℝ) / (((q + 1).factorial : ℕ) : ℝ)) ≤
      Real.exp ((B₁ - ((m - 2 : ℕ) : ℝ)) / ((m + q : ℕ) : ℝ)) *
        (tsPhi B₁ (m - 1) (q + 1) *
          ((((m + q).factorial : ℕ) : ℝ) / (((q + 2).factorial : ℕ) : ℝ))) := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmq_pos : (0 : ℝ) < ((m + q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1q_pos : (0 : ℝ) < ((m - 1 + q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpsi_diff : tsPsiPot B₁ (m - 1) q - tsPsiPot B₁ (m - 1) (q + 1) ≤
      B₁ / ((m + q : ℕ) : ℝ) := by
    rw [tsPsiPot_def, tsPsiPot_def, show m - 1 + (q + 1) = m + q by omega]
    have hdiff : Real.sqrt (((m - 1 : ℕ) : ℝ) / ((m - 1 + q : ℕ) : ℝ)) -
        Real.sqrt (((m - 1 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ)) ≤ 1 / ((m + q : ℕ) : ℝ) := by
      rw [Real.sqrt_div hm1_pos.le, Real.sqrt_div hm1_pos.le,
        div_sub_div _ _ (Real.sqrt_pos.mpr hm1q_pos).ne' (Real.sqrt_pos.mpr hmq_pos).ne']
      have hsq_d : Real.sqrt ((m + q : ℕ) : ℝ) - Real.sqrt ((m - 1 + q : ℕ) : ℝ) ≤
          1 / Real.sqrt ((m + q : ℕ) : ℝ) := by
        have hprod : (Real.sqrt ((m + q : ℕ) : ℝ) - Real.sqrt ((m - 1 + q : ℕ) : ℝ)) *
            (Real.sqrt ((m + q : ℕ) : ℝ) + Real.sqrt ((m - 1 + q : ℕ) : ℝ)) = 1 := by
          have h1 := Real.sq_sqrt hmq_pos.le
          have h2 := Real.sq_sqrt hm1q_pos.le
          have hsub : ((m + q : ℕ) : ℝ) - ((m - 1 + q : ℕ) : ℝ) = 1 := by
            rw [← Nat.cast_sub (by omega : m - 1 + q ≤ m + q)]
            exact_mod_cast (show m + q - (m - 1 + q) = 1 by omega)
          nlinarith
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hmq_pos)]
        nlinarith [Real.sqrt_nonneg ((m - 1 + q : ℕ) : ℝ),
          show 0 ≤ Real.sqrt ((m + q : ℕ) : ℝ) - Real.sqrt ((m - 1 + q : ℕ) : ℝ) from
            sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))]
      have hsm_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt ((m - 1 + q : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_right _ q))
      have hnum : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt ((m + q : ℕ) : ℝ) -
          Real.sqrt ((m - 1 + q : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ) =
          Real.sqrt ((m - 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + q : ℕ) : ℝ) - Real.sqrt ((m - 1 + q : ℕ) : ℝ)) := by ring
      rw [hnum]
      calc
        (Real.sqrt ((m - 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + q : ℕ) : ℝ) - Real.sqrt ((m - 1 + q : ℕ) : ℝ))) /
            (Real.sqrt ((m - 1 + q : ℕ) : ℝ) * Real.sqrt ((m + q : ℕ) : ℝ))
          ≤ (Real.sqrt ((m - 1 + q : ℕ) : ℝ) * (1 / Real.sqrt ((m + q : ℕ) : ℝ))) /
              (Real.sqrt ((m - 1 + q : ℕ) : ℝ) * Real.sqrt ((m + q : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hsm_le hsq_d
                (sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))))
                (Real.sqrt_nonneg _)) (by positivity)
        _ = 1 / ((m + q : ℕ) : ℝ) := by
            have h1 := Real.mul_self_sqrt hmq_pos.le
            field_simp [(Real.sqrt_pos.mpr hm1q_pos).ne', (Real.sqrt_pos.mpr hmq_pos).ne']
            linarith
    have hm_b := mul_le_mul_of_nonneg_left hdiff hB₁
    rw [mul_sub, mul_one_div] at hm_b
    linarith
  have hfac_rel : ((((m - 1 + q).factorial : ℕ) : ℝ) / (((q + 1).factorial : ℕ) : ℝ)) =
      (((q + 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ)) *
        ((((m + q).factorial : ℕ) : ℝ) / (((q + 2).factorial : ℕ) : ℝ)) := by
    have h1 : (m + q).factorial = (m + q) * (m - 1 + q).factorial := by
      conv_lhs => rw [show m + q = (m - 1 + q) + 1 by omega, Nat.factorial_succ]
      rw [show m - 1 + q + 1 = m + q by omega]
    have h2 : (q + 2).factorial = (q + 2) * (q + 1).factorial := Nat.factorial_succ (q + 1)
    rw [h1, h2, Nat.cast_mul, Nat.cast_mul]
    have hq2 : ((q + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hq1f : (((q + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hmq_pos.ne', hq2, hq1f]
  have hfac_exp : ((q + 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ) ≤
      Real.exp (-(((m - 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ))) := by
    have heq : ((q + 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ) =
        (-(((m - 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ))) + 1 := by
      have hsum : ((q + 2 : ℕ) : ℝ) + ((m - 2 : ℕ) : ℝ) = ((m + q : ℕ) : ℝ) := by
        exact_mod_cast (show (q + 2) + (m - 2) = m + q by omega)
      field_simp [hmq_pos.ne']; linarith
    rw [heq]
    exact Real.add_one_le_exp _
  have hphi_rel : tsPhi B₁ (m - 1) q ≤
      Real.exp (B₁ / ((m + q : ℕ) : ℝ)) * tsPhi B₁ (m - 1) (q + 1) := by
    rw [tsPhi_def, tsPhi_def, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hphi_q1 := tsPhi_pos B₁ (m - 1) (q + 1)
  rw [hfac_rel]
  calc
    tsPhi B₁ (m - 1) q * ((((q + 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ)) *
        ((((m + q).factorial : ℕ) : ℝ) / (((q + 2).factorial : ℕ) : ℝ)))
      = (tsPhi B₁ (m - 1) q * (((q + 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ))) *
          ((((m + q).factorial : ℕ) : ℝ) / (((q + 2).factorial : ℕ) : ℝ)) := by ring
    _ ≤ ((Real.exp (B₁ / ((m + q : ℕ) : ℝ)) * tsPhi B₁ (m - 1) (q + 1)) *
          Real.exp (-(((m - 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ)))) *
          ((((m + q).factorial : ℕ) : ℝ) / (((q + 2).factorial : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hphi_rel hfac_exp (by positivity) (by positivity)) (by positivity)
    _ = Real.exp ((B₁ - ((m - 2 : ℕ) : ℝ)) / ((m + q : ℕ) : ℝ)) *
          (tsPhi B₁ (m - 1) (q + 1) *
            ((((m + q).factorial : ℕ) : ℝ) / (((q + 2).factorial : ℕ) : ℝ))) := by
        have hexp_c : Real.exp (B₁ / ((m + q : ℕ) : ℝ)) *
            Real.exp (-(((m - 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ))) =
            Real.exp ((B₁ - ((m - 2 : ℕ) : ℝ)) / ((m + q : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          ((Real.exp (B₁ / ((m + q : ℕ) : ℝ)) * tsPhi B₁ (m - 1) (q + 1)) *
              Real.exp (-(((m - 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ)))) *
              ((((m + q).factorial : ℕ) : ℝ) / (((q + 2).factorial : ℕ) : ℝ))
            = (Real.exp (B₁ / ((m + q : ℕ) : ℝ)) *
                Real.exp (-(((m - 2 : ℕ) : ℝ) / ((m + q : ℕ) : ℝ)))) *
                (tsPhi B₁ (m - 1) (q + 1) *
                  ((((m + q).factorial : ℕ) : ℝ) / (((q + 2).factorial : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hexp_c]

/-- Plain `tsPhi`-weighted `tsA1Tilde` convolution bound (`m ≥ 4`, `2 * B₁ + 4 ≤ m`). -/
theorem tsA1Tilde_plain_phi_conv_bound {b c C_A1 B₁ : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hCA1_pos : 0 < C_A1) (hB₁ : 0 ≤ B₁)
    (hCA1 : ∀ r : ℕ,
      ‖tsA1TildeCoeff b c r‖ ≤ C_A1 / (Real.sqrt ((r : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ r))
    {m : ℕ} (hm : 4 ≤ m) (hm_large : 2 * B₁ + 4 ≤ (m : ℝ)) (j : ℕ) :
    ∑ r ∈ Finset.range (j + 1),
      ‖tsA1TildeCoeff b c r‖ * tsPhi B₁ (m - 1) (j - r) * tsW1 b c (m - 1) (j - r) ≤
      (21 * C_A1 * ‖tsSingulant₀ b c‖ / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) *
        tsPhi B₁ m j * tsW1 b c m j := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- `r`-step backward induction from `j - r` to `j`
  have hr_step : ∀ r : ℕ, r ≤ j →
      tsPhi B₁ (m - 1) (j - r) *
        ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) / ((((j - r) + 1).factorial : ℕ) : ℝ)) ≤
      Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
        (tsPhi B₁ (m - 1) j *
          ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ))) := by
    intro r hr
    induction r with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < j := by omega
      have h1 := tsPhi_fac_step_le hB₁ hm (j - (k + 1))
      conv at h1 =>
        rhs
        rw [show j - (k + 1) + 1 = j - k by omega,
          show (j - (k + 1)) + 2 = (j - k) + 1 by omega,
          show m + (j - (k + 1)) = m - 1 + (j - k) by omega]
      have hphi_jk := tsPhi_pos B₁ (m - 1) (j - k)
      have hexp_le : (B₁ - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ) ≤
          -(m : ℝ) / (4 * ((m + j : ℕ) : ℝ)) := by
        have hm2_eq : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
        have hnum_le : B₁ - ((m - 2 : ℕ) : ℝ) ≤ -(m : ℝ) / 4 := by rw [hm2_eq]; linarith
        have hden_le : ((m - 1 + (j - k) : ℕ) : ℝ) ≤ ((m + j : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        have hden_pos : (0 : ℝ) < ((m - 1 + (j - k) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        calc
          (B₁ - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ)
            ≤ (-(m : ℝ) / 4) / ((m - 1 + (j - k) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ = -(((m : ℝ) / 4) / ((m - 1 + (j - k) : ℕ) : ℝ)) := by ring
          _ ≤ -(((m : ℝ) / 4) / ((m + j : ℕ) : ℝ)) :=
              neg_le_neg (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
          _ = -(m : ℝ) / (4 * ((m + j : ℕ) : ℝ)) := by ring
      calc
        tsPhi B₁ (m - 1) (j - (k + 1)) *
            ((((m - 1 + (j - (k + 1))).factorial : ℕ) : ℝ) /
              ((((j - (k + 1)) + 1).factorial : ℕ) : ℝ))
          ≤ Real.exp (-(m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
              (tsPhi B₁ (m - 1) (j - k) *
                ((((m - 1 + (j - k)).factorial : ℕ) : ℝ) /
                  ((((j - k) + 1).factorial : ℕ) : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (by positivity))
        _ ≤ Real.exp (-(m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
              (Real.exp (-(k : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
                (tsPhi B₁ (m - 1) j *
                  ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
        _ = Real.exp (-((k + 1 : ℕ) : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
              (tsPhi B₁ (m - 1) j *
                ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ))) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hphi_mj := tsPhi_pos B₁ m j
  have hw_mj := tsW1_pos hb hc m j
  have ht_r : ∀ r ∈ Finset.range (j + 1),
      ‖tsA1TildeCoeff b c r‖ * tsPhi B₁ (m - 1) (j - r) * tsW1 b c (m - 1) (j - r) ≤
        ((C_A1 * ‖χ₀‖ / ((m + j : ℕ) : ℝ)) * tsPhi B₁ m j * tsW1 b c m j) *
          ((1 / Real.sqrt ((r : ℝ) + 1)) *
            Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ)))) := by
    intro r hr
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := hCA1 r
    have h2 := hr_step r hr_le
    have hphi_j := tsPhi_pred_le hB₁ (by omega : 2 ≤ m) j
    have hphi_jr := tsPhi_pos B₁ (m - 1) (j - r)
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [tsW1_def b c (m - 1) (j - r), hχ']
    have hrew : ‖tsA1TildeCoeff b c r‖ * tsPhi B₁ (m - 1) (j - r) *
        ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) /
          ((((j - r + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m - 1 + (j - r) + 1))) ≤
        (C_A1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r)) *
          (1 / ‖χ₀‖ ^ (m - 1 + (j - r) + 1)) *
          (Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
            (tsPhi B₁ m j *
              ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)))) := by
      have ha : ‖tsA1TildeCoeff b c r‖ * tsPhi B₁ (m - 1) (j - r) *
          ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) /
            ((((j - r + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m - 1 + (j - r) + 1))) =
          (‖tsA1TildeCoeff b c r‖ * (1 / ‖χ₀‖ ^ (m - 1 + (j - r) + 1))) *
            (tsPhi B₁ (m - 1) (j - r) *
              ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) /
                ((((j - r) + 1).factorial : ℕ) : ℝ))) := by ring
      rw [ha]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right h1 (by positivity))
        (h2.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hphi_j (by positivity)) (Real.exp_pos _).le))
        (by positivity) (by positivity)
    refine hrew.trans_eq ?_
    rw [tsW1_def b c m j, hχ']
    have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (m - 1 + (j - r) + 1) * ‖χ₀‖ = ‖χ₀‖ ^ (m + j + 1) := by
      rw [← pow_add, ← pow_succ, show r + (m - 1 + (j - r) + 1) + 1 = m + j + 1 by omega]
    have hfmj : ((m + j).factorial : ℝ) =
        ((m + j : ℕ) : ℝ) * (((m - 1 + j).factorial : ℕ) : ℝ) := by
      conv_lhs => rw [show m + j = (m - 1 + j) + 1 by omega, Nat.factorial_succ]
      rw [show m - 1 + j + 1 = m + j by omega, Nat.cast_mul]
    rw [hfmj]
    have hs_ne : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hs_ne, hR₀.ne', hmj_pos.ne', hj1f]; rw [← hp]
  calc
    ∑ r ∈ Finset.range (j + 1),
        ‖tsA1TildeCoeff b c r‖ * tsPhi B₁ (m - 1) (j - r) * tsW1 b c (m - 1) (j - r)
      ≤ ((C_A1 * ‖χ₀‖ / ((m + j : ℕ) : ℝ)) * tsPhi B₁ m j * tsW1 b c m j) *
          (21 * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ))) :=
        ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left (sum_inv_sqrt_mul_exp_le (by omega) j) (by positivity))
    _ = (21 * C_A1 * ‖χ₀‖ / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) *
          tsPhi B₁ m j * tsW1 b c m j := by
        rw [Real.sqrt_div hmj_pos.le, Real.sqrt_mul hm_pos.le]
        have hsmj : Real.sqrt ((m + j : ℕ) : ℝ) ^ 2 = ((m + j : ℕ) : ℝ) :=
          Real.sq_sqrt hmj_pos.le
        field_simp [hmj_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne',
          (Real.sqrt_pos.mpr hmj_pos).ne']
        rw [hsmj]

/-- `1 / √(m - 1 + q)`-weighted `tsPhi` `tsA1Tilde` convolution bound (`m ≥ 8`, `2 * B₁ + 8 ≤ m`),
used in Pass 2 (`TwoSingularitiesConvergence`) to propagate the decaying `√(S_1 / (m + j))`
barrier without tail leakage. -/
theorem tsA1Tilde_sqrt_phi_conv_bound {b c C_A1 B₁ : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hCA1_pos : 0 < C_A1) (hB₁ : 0 ≤ B₁)
    (hCA1 : ∀ r : ℕ,
      ‖tsA1TildeCoeff b c r‖ ≤ C_A1 / (Real.sqrt ((r : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ r))
    {m : ℕ} (hm : 8 ≤ m) (hm_large : 2 * B₁ + 8 ≤ (m : ℝ)) {j : ℕ} (hj : 1 ≤ j) :
    ∑ r ∈ Finset.range j,
      ‖tsA1TildeCoeff b c r‖ * (1 / Real.sqrt ((m - 1 + (j - r) : ℕ) : ℝ)) *
        tsPhi B₁ (m - 1) (j - r) * tsW1 b c (m - 1) (j - r) ≤
      (30 * C_A1 * ‖tsSingulant₀ b c‖ / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) *
        (1 / Real.sqrt ((m + j : ℕ) : ℝ)) * tsPhi B₁ m j * tsW1 b c m j := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_step : ∀ q : ℕ,
      (1 / Real.sqrt ((m - 1 + q : ℕ) : ℝ)) ≤
        Real.exp (1 / ((m + q : ℕ) : ℝ)) * (1 / Real.sqrt ((m + q : ℕ) : ℝ)) := by
    intro q
    have hmq_pos : (0 : ℝ) < ((m + q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1q_pos : (0 : ℝ) < ((m - 1 + q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat_sq : ((m + q : ℕ) : ℝ) ≤
        ((m - 1 + q : ℕ) : ℝ) * (1 + 1 / ((m + q : ℕ) : ℝ)) ^ 2 := by
      have hm1q_eq : ((m - 1 + q : ℕ) : ℝ) = ((m + q : ℕ) : ℝ) - 1 := by
        have h : ((m - 1 + q : ℕ) : ℝ) + 1 = ((m + q : ℕ) : ℝ) := by
          exact_mod_cast (show m - 1 + q + 1 = m + q by omega)
        linarith
      have hge8 : (8 : ℝ) ≤ ((m + q : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      rw [hm1q_eq]
      field_simp [hmq_pos.ne']
      nlinarith
    have hsq_le : Real.sqrt ((m + q : ℕ) : ℝ) ≤
        Real.sqrt ((m - 1 + q : ℕ) : ℝ) * (1 + 1 / ((m + q : ℕ) : ℝ)) :=
      (Real.sqrt_le_sqrt hrat_sq).trans_eq
        (by rw [Real.sqrt_mul hm1q_pos.le, Real.sqrt_sq (by positivity)])
    have hdiv : 1 / Real.sqrt ((m - 1 + q : ℕ) : ℝ) ≤
        (1 + 1 / ((m + q : ℕ) : ℝ)) * (1 / Real.sqrt ((m + q : ℕ) : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hm1q_pos) (Real.sqrt_pos.mpr hmq_pos)]
      linarith
    have hexp1 : 1 + 1 / ((m + q : ℕ) : ℝ) ≤ Real.exp (1 / ((m + q : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / ((m + q : ℕ) : ℝ))]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hexp1 (by positivity))
  have hr_step : ∀ r : ℕ, r ≤ j →
      (1 / Real.sqrt ((m - 1 + (j - r) : ℕ) : ℝ)) * tsPhi B₁ (m - 1) (j - r) *
        ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) / ((((j - r) + 1).factorial : ℕ) : ℝ)) ≤
      Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
        ((1 / Real.sqrt ((m - 1 + j : ℕ) : ℝ)) * tsPhi B₁ (m - 1) j *
          ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ))) := by
    intro r hr
    induction r with
    | zero => simp
    | succ k ih =>
      have h1 := tsPhi_fac_step_le hB₁ (by omega : 4 ≤ m) (j - (k + 1))
      have h2 := hsq_step (j - (k + 1))
      conv at h1 =>
        rhs
        rw [show j - (k + 1) + 1 = j - k by omega,
          show (j - (k + 1)) + 2 = (j - k) + 1 by omega,
          show m + (j - (k + 1)) = m - 1 + (j - k) by omega]
      rw [show m + (j - (k + 1)) = m - 1 + (j - k) by omega] at h2
      have hphi_k1 := tsPhi_pos B₁ (m - 1) (j - (k + 1))
      have hphi_jk := tsPhi_pos B₁ (m - 1) (j - k)
      have hexp_le : (B₁ + 1 - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ) ≤
          -(m : ℝ) / (4 * ((m + j : ℕ) : ℝ)) := by
        have hm2_eq : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
        have hnum_le : B₁ + 1 - ((m - 2 : ℕ) : ℝ) ≤ -(m : ℝ) / 4 := by rw [hm2_eq]; linarith
        have hden_le : ((m - 1 + (j - k) : ℕ) : ℝ) ≤ ((m + j : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        have hden_pos : (0 : ℝ) < ((m - 1 + (j - k) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        calc
          (B₁ + 1 - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ)
            ≤ (-(m : ℝ) / 4) / ((m - 1 + (j - k) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ = -(((m : ℝ) / 4) / ((m - 1 + (j - k) : ℕ) : ℝ)) := by ring
          _ ≤ -(((m : ℝ) / 4) / ((m + j : ℕ) : ℝ)) :=
              neg_le_neg (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
          _ = -(m : ℝ) / (4 * ((m + j : ℕ) : ℝ)) := by ring
      have hcomb12 : (1 / Real.sqrt ((m - 1 + (j - (k + 1)) : ℕ) : ℝ)) *
          (tsPhi B₁ (m - 1) (j - (k + 1)) *
            ((((m - 1 + (j - (k + 1))).factorial : ℕ) : ℝ) /
              ((((j - (k + 1)) + 1).factorial : ℕ) : ℝ))) ≤
          Real.exp (-(m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
            ((1 / Real.sqrt ((m - 1 + (j - k) : ℕ) : ℝ)) * tsPhi B₁ (m - 1) (j - k) *
              ((((m - 1 + (j - k)).factorial : ℕ) : ℝ) /
                ((((j - k) + 1).factorial : ℕ) : ℝ))) := by
        have hm12 := mul_le_mul h2 h1 (by positivity) (by positivity)
        refine hm12.trans ?_
        have heq : (Real.exp (1 / ((m - 1 + (j - k) : ℕ) : ℝ)) *
              (1 / Real.sqrt ((m - 1 + (j - k) : ℕ) : ℝ))) *
            (Real.exp ((B₁ - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ)) *
              (tsPhi B₁ (m - 1) (j - k) *
                ((((m - 1 + (j - k)).factorial : ℕ) : ℝ) /
                  ((((j - k) + 1).factorial : ℕ) : ℝ)))) =
            Real.exp ((B₁ + 1 - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ)) *
              ((1 / Real.sqrt ((m - 1 + (j - k) : ℕ) : ℝ)) * tsPhi B₁ (m - 1) (j - k) *
                ((((m - 1 + (j - k)).factorial : ℕ) : ℝ) /
                  ((((j - k) + 1).factorial : ℕ) : ℝ))) := by
          have hexp_add : Real.exp (1 / ((m - 1 + (j - k) : ℕ) : ℝ)) *
              Real.exp ((B₁ - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ)) =
              Real.exp ((B₁ + 1 - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            (Real.exp (1 / ((m - 1 + (j - k) : ℕ) : ℝ)) *
                  (1 / Real.sqrt ((m - 1 + (j - k) : ℕ) : ℝ))) *
                (Real.exp ((B₁ - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ)) *
                  (tsPhi B₁ (m - 1) (j - k) *
                    ((((m - 1 + (j - k)).factorial : ℕ) : ℝ) /
                      ((((j - k) + 1).factorial : ℕ) : ℝ))))
              = (Real.exp (1 / ((m - 1 + (j - k) : ℕ) : ℝ)) *
                  Real.exp ((B₁ - ((m - 2 : ℕ) : ℝ)) / ((m - 1 + (j - k) : ℕ) : ℝ))) *
                  ((1 / Real.sqrt ((m - 1 + (j - k) : ℕ) : ℝ)) * tsPhi B₁ (m - 1) (j - k) *
                    ((((m - 1 + (j - k)).factorial : ℕ) : ℝ) /
                      ((((j - k) + 1).factorial : ℕ) : ℝ))) := by ring
            _ = _ := by rw [hexp_add]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (by positivity)
      rw [mul_assoc (1 / Real.sqrt ((m - 1 + (j - (k + 1)) : ℕ) : ℝ))]
      calc
        (1 / Real.sqrt ((m - 1 + (j - (k + 1)) : ℕ) : ℝ)) *
            (tsPhi B₁ (m - 1) (j - (k + 1)) *
              ((((m - 1 + (j - (k + 1))).factorial : ℕ) : ℝ) /
                ((((j - (k + 1)) + 1).factorial : ℕ) : ℝ)))
          ≤ Real.exp (-(m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
              (Real.exp (-(k : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
                ((1 / Real.sqrt ((m - 1 + j : ℕ) : ℝ)) * tsPhi B₁ (m - 1) j *
                  ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)))) :=
            hcomb12.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le)
        _ = Real.exp (-((k + 1 : ℕ) : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
              ((1 / Real.sqrt ((m - 1 + j : ℕ) : ℝ)) * tsPhi B₁ (m - 1) j *
                ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ))) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hsq_top : 1 / Real.sqrt ((m - 1 + j : ℕ) : ℝ) ≤
      (10 / 7) * (1 / Real.sqrt ((m + j : ℕ) : ℝ)) := by
    have hm1j_pos : (0 : ℝ) < ((m - 1 + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcmp : (49 : ℝ) * ((m + j : ℕ) : ℝ) ≤ 100 * ((m - 1 + j : ℕ) : ℝ) := by
      have h1 : ((m - 1 + j : ℕ) : ℝ) + 1 = ((m + j : ℕ) : ℝ) := by
        exact_mod_cast (show m - 1 + j + 1 = m + j by omega)
      have hge8 : (8 : ℝ) ≤ ((m + j : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      linarith
    have hsq : 7 * Real.sqrt ((m + j : ℕ) : ℝ) ≤ 10 * Real.sqrt ((m - 1 + j : ℕ) : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hcmp
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
        show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
      exact h1
    rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hm1j_pos) (Real.sqrt_pos.mpr hmj_pos)]
    linarith
  have hphi_mj := tsPhi_pos B₁ m j
  have hw_mj := tsW1_pos hb hc m j
  have ht_r : ∀ r ∈ Finset.range j,
      ‖tsA1TildeCoeff b c r‖ * (1 / Real.sqrt ((m - 1 + (j - r) : ℕ) : ℝ)) *
        tsPhi B₁ (m - 1) (j - r) * tsW1 b c (m - 1) (j - r) ≤
      (((10 / 7) * C_A1 * ‖χ₀‖ / ((m + j : ℕ) : ℝ)) *
        (1 / Real.sqrt ((m + j : ℕ) : ℝ)) * tsPhi B₁ m j * tsW1 b c m j) *
        ((1 / Real.sqrt ((r : ℝ) + 1)) *
          Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ)))) := by
    intro r hr
    have hr_le : r ≤ j := (Finset.mem_range.mp hr).le
    have h1 := hCA1 r
    have h2 := hr_step r hr_le
    have hphi_j := tsPhi_pred_le hB₁ (by omega : 2 ≤ m) j
    have hphi_jr := tsPhi_pos B₁ (m - 1) (j - r)
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [tsW1_def b c (m - 1) (j - r), hχ']
    have hrew : ‖tsA1TildeCoeff b c r‖ * (1 / Real.sqrt ((m - 1 + (j - r) : ℕ) : ℝ)) *
        tsPhi B₁ (m - 1) (j - r) *
        ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) /
          ((((j - r + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m - 1 + (j - r) + 1))) ≤
        (C_A1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r)) *
          (1 / ‖χ₀‖ ^ (m - 1 + (j - r) + 1)) *
          (Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) *
            (((10 / 7) * (1 / Real.sqrt ((m + j : ℕ) : ℝ))) * tsPhi B₁ m j *
              ((((m - 1 + j).factorial : ℕ) : ℝ) / (((j + 1).factorial : ℕ) : ℝ)))) := by
      have ha : ‖tsA1TildeCoeff b c r‖ * (1 / Real.sqrt ((m - 1 + (j - r) : ℕ) : ℝ)) *
          tsPhi B₁ (m - 1) (j - r) *
          ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) /
            ((((j - r + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m - 1 + (j - r) + 1))) =
          (‖tsA1TildeCoeff b c r‖ * (1 / ‖χ₀‖ ^ (m - 1 + (j - r) + 1))) *
            ((1 / Real.sqrt ((m - 1 + (j - r) : ℕ) : ℝ)) * tsPhi B₁ (m - 1) (j - r) *
              ((((m - 1 + (j - r)).factorial : ℕ) : ℝ) /
                ((((j - r) + 1).factorial : ℕ) : ℝ))) := by ring
      rw [ha]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right h1 (by positivity))
        (h2.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul hsq_top hphi_j (tsPhi_pos _ _ _).le
            (by positivity)) (by positivity)) (Real.exp_pos _).le))
        (by positivity) (by positivity)
    refine hrew.trans_eq ?_
    rw [tsW1_def b c m j, hχ']
    have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (m - 1 + (j - r) + 1) * ‖χ₀‖ = ‖χ₀‖ ^ (m + j + 1) := by
      rw [← pow_add, ← pow_succ, show r + (m - 1 + (j - r) + 1) + 1 = m + j + 1 by omega]
    have hfmj : ((m + j).factorial : ℝ) =
        ((m + j : ℕ) : ℝ) * (((m - 1 + j).factorial : ℕ) : ℝ) := by
      conv_lhs => rw [show m + j = (m - 1 + j) + 1 by omega, Nat.factorial_succ]
      rw [show m - 1 + j + 1 = m + j by omega, Nat.cast_mul]
    rw [hfmj]
    have hs_ne : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hs_ne, hR₀.ne', hmj_pos.ne', (Real.sqrt_pos.mpr hmj_pos).ne', hj1f]
    rw [← hp]
  have hsub_sum : ∑ r ∈ Finset.range j,
      (1 / Real.sqrt ((r : ℝ) + 1)) *
        Real.exp (-(r : ℝ) * (m : ℝ) / (4 * ((m + j : ℕ) : ℝ))) ≤
      21 * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j))
      fun _ _ _ ↦ by positivity).trans (sum_inv_sqrt_mul_exp_le (by omega) j)
  calc
    ∑ r ∈ Finset.range j,
        ‖tsA1TildeCoeff b c r‖ * (1 / Real.sqrt ((m - 1 + (j - r) : ℕ) : ℝ)) *
          tsPhi B₁ (m - 1) (j - r) * tsW1 b c (m - 1) (j - r)
      ≤ (((10 / 7) * C_A1 * ‖χ₀‖ / ((m + j : ℕ) : ℝ)) *
          (1 / Real.sqrt ((m + j : ℕ) : ℝ)) * tsPhi B₁ m j * tsW1 b c m j) *
          (21 * Real.sqrt (((m + j : ℕ) : ℝ) / (m : ℝ))) :=
        ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
    _ = (30 * C_A1 * ‖χ₀‖ / Real.sqrt ((m : ℝ) * ((m + j : ℕ) : ℝ))) *
          (1 / Real.sqrt ((m + j : ℕ) : ℝ)) * tsPhi B₁ m j * tsW1 b c m j := by
        rw [Real.sqrt_div hmj_pos.le, Real.sqrt_mul hm_pos.le]
        have hsmj : Real.sqrt ((m + j : ℕ) : ℝ) ^ 2 = ((m + j : ℕ) : ℝ) :=
          Real.sq_sqrt hmj_pos.le
        field_simp [hmj_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne',
          (Real.sqrt_pos.mpr hmj_pos).ne']
        rw [hsmj]; ring

end Papers.arxiv_2509_14763
