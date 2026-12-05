module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12346.PartitionCardBounds

/-!
# Analytic Open-Unit-Disk Evaluation of Formal q-Pochhammer Power Series

This module bridges the formal power series $q$-Pochhammer products `qPochhammerInfPS`, their
formal inverses `PowerSeries.invOfUnit`, and formal infinite error-series sums in `ℂ⟦X⟧` with
their complex analytic counterparts `TauCeti.qPochhammerInf` on the open unit disk
$\lVert q \rVert < 1$, supporting George E. Andrews and Aritram Dhar, *On Glaisher's Partition
Theorem* (`arXiv:2512.12346v3`, 2026).

## Main declarations

* `hasSum_coeff_qPochhammerInfPS`, `hasSum_coeff_invOfUnit_qPochhammerInfPS`: analytic evaluation
  on $\lVert q \rVert < 1$ of `qPochhammerInfPS` and its formal inverse.
* `hasSum_coeff_tsum_error_general`: coefficient-sum / termwise-evaluation swap for the general
  error power series on $\lVert q \rVert < 1$.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology

/-! ### 2. Analytic open-unit-disk evaluations -/

private theorem summable_norm_coeff_mul {f g : ℂ⟦X⟧} {q : ℂ}
    (hf : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d f * q ^ d‖)
    (hg : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d g * q ^ d‖) :
    Summable fun d : ℕ ↦ ‖PowerSeries.coeff d (f * g) * q ^ d‖ := by
  have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  refine hsum.congr fun d ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

private theorem tsum_coeff_mul {f g : ℂ⟦X⟧} {q : ℂ}
    (hf : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d f * q ^ d‖)
    (hg : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d g * q ^ d‖) :
    (∑' d : ℕ, PowerSeries.coeff d (f * g) * q ^ d) =
      (∑' d : ℕ, PowerSeries.coeff d f * q ^ d) * (∑' d : ℕ, PowerSeries.coeff d g * q ^ d) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  refine tsum_congr fun d ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

private theorem summable_norm_coeff_one_sub_C_mul_X_pow (a q : ℂ) (k : ℕ) :
    Summable fun d : ℕ ↦
      ‖PowerSeries.coeff d ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ k) * q ^ d‖ := by
  refine summable_of_ne_finset_zero (s := ({0, k} : Finset ℕ)) fun d hd ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    hd.1, hd.2, ↓reduceIte, mul_zero, sub_self, zero_mul, norm_zero]

private theorem tsum_coeff_one_sub_C_mul_X_pow (a q : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (∑' d : ℕ, PowerSeries.coeff d ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ k) * q ^ d) =
      1 - a * q ^ k := by
  rw [tsum_eq_sum (s := ({0, k} : Finset ℕ))]
  · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ k)]
    simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ↓reduceIte, pow_zero, mul_one, show (0 : ℕ) ≠ k by omega, show k ≠ (0 : ℕ) by omega,
      mul_zero, sub_zero, zero_sub]
    ring
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      hd.1, hd.2, ↓reduceIte, mul_zero, sub_self, zero_mul]

private theorem summable_norm_and_tsum_qPochhammer_prod_range (a q : ℂ) {s step : ℕ}
    (hs : 1 ≤ s) (N : ℕ) :
    Summable (fun d : ℕ ↦ ‖PowerSeries.coeff d (∏ i ∈ Finset.range N,
        ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))) * q ^ d‖) ∧
      (∑' d : ℕ, PowerSeries.coeff d (∏ i ∈ Finset.range N,
        ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))) * q ^ d) =
      TauCeti.qPochhammer (a * q ^ s) (q ^ step) N := by
  induction N with
  | zero =>
    have hsm : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d (1 : ℂ⟦X⟧) * q ^ d‖ := by
      refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun d hd ↦ ?_
      rw [Finset.mem_singleton] at hd
      simp only [PowerSeries.coeff_one, hd, ↓reduceIte, zero_mul, norm_zero]
    refine ⟨by simpa only [Finset.prod_range_zero] using hsm, ?_⟩
    simp only [Finset.prod_range_zero, TauCeti.qPochhammer_zero]
    rw [tsum_eq_sum (s := ({0} : Finset ℕ))]
    · simp
    · intro d hd
      rw [Finset.mem_singleton] at hd
      simp only [PowerSeries.coeff_one, hd, ↓reduceIte, zero_mul]
  | succ N ih =>
    have hfac := summable_norm_coeff_one_sub_C_mul_X_pow a q (s + step * N)
    have hts := tsum_coeff_one_sub_C_mul_X_pow a q (by omega : 1 ≤ s + step * N)
    rw [Finset.prod_range_succ, TauCeti.qPochhammer_succ]
    refine ⟨summable_norm_coeff_mul ih.1 hfac, ?_⟩
    rw [tsum_coeff_mul ih.1 hfac, ih.2, hts, ← pow_mul, mul_assoc, ← pow_add]

private theorem summable_norm_coeff_qPochhammerInfPS {a : ℂ} (ha : ‖a‖ ≤ 1) {s step : ℕ}
    (hs : 1 ≤ s) (hstep : 1 ≤ step) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun d : ℕ ↦ ‖PowerSeries.coeff d (qPochhammerInfPS a s step) * q ^ d‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
    (summable_partition_card_mul_pow (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_qPochhammerInfPS_le ha hs hstep d)
    (pow_nonneg (norm_nonneg q) d)

private theorem summable_norm_coeff_invOfUnit_qPochhammerInfPS {a : ℂ} (ha : ‖a‖ ≤ 1)
    {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun d : ℕ ↦
      ‖PowerSeries.coeff d (PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1) * q ^ d‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
    (summable_partition_card_mul_pow (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_invOfUnit_qPochhammerInfPS_le ha hs hstep d)
    (pow_nonneg (norm_nonneg q) d)

private theorem norm_tsum_coeff_qPochhammerInfPS_sub_prod_le {a : ℂ} (ha : ‖a‖ ≤ 1)
    {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    ‖(∑' d : ℕ, PowerSeries.coeff d (∏ i ∈ Finset.range N,
          ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))) * q ^ d) -
        ∑' d : ℕ, PowerSeries.coeff d (qPochhammerInfPS a s step) * q ^ d‖ ≤
      (∑' d : ℕ, 2 * ((Fintype.card (Nat.Partition d) : ℝ) * ‖q‖ ^ d)) -
        ∑ d ∈ Finset.range N, 2 * ((Fintype.card (Nat.Partition d) : ℝ) * ‖q‖ ^ d) := by
  have hp := summable_partition_card_mul_pow (norm_nonneg q) hq
  let F : ℂ⟦X⟧ := qPochhammerInfPS a s step
  let P : ℂ⟦X⟧ :=
    ∏ i ∈ Finset.range N, ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))
  have hF_norm := summable_norm_coeff_qPochhammerInfPS ha hs hstep hq
  have hPN_norm := (summable_norm_and_tsum_qPochhammer_prod_range a q (step := step) hs N).1
  have hdiff_rev_norm : Summable fun d : ℕ ↦
      ‖PowerSeries.coeff d F * q ^ d - PowerSeries.coeff d P * q ^ d‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
      (hF_norm.add hPN_norm)
  have hsum0 : ∑ d ∈ Finset.range N,
      ‖PowerSeries.coeff d F * q ^ d - PowerSeries.coeff d P * q ^ d‖ = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [show PowerSeries.coeff d F = PowerSeries.coeff d P from
      coeff_qPochhammerInfPS_eq_prod_range a hs hstep (Finset.mem_range.mp hd), sub_self, norm_zero]
  let b : ℕ → ℝ := fun d ↦ 2 * ((Fintype.card (Nat.Partition d) : ℝ) * ‖q‖ ^ d)
  have hb : Summable b := hp.mul_left 2
  have htail_le : ∑' k : ℕ, ‖PowerSeries.coeff (k + N) F * q ^ (k + N) -
        PowerSeries.coeff (k + N) P * q ^ (k + N)‖ ≤ ∑' k : ℕ, b (k + N) := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hdiff_rev_norm) ((summable_nat_add_iff N).mpr hb)
    rw [← sub_mul, norm_mul, norm_pow]
    have hsub_le : ‖PowerSeries.coeff (k + N) F - PowerSeries.coeff (k + N) P‖ ≤
        2 * (Fintype.card (Nat.Partition (k + N)) : ℝ) := by
      calc ‖PowerSeries.coeff (k + N) F - PowerSeries.coeff (k + N) P‖
          ≤ ‖PowerSeries.coeff (k + N) F‖ + ‖PowerSeries.coeff (k + N) P‖ := norm_sub_le _ _
        _ ≤ (Fintype.card (Nat.Partition (k + N)) : ℝ) +
              (Fintype.card (Nat.Partition (k + N)) : ℝ) :=
            add_le_add (norm_coeff_qPochhammerInfPS_le ha hs hstep (k + N))
              (norm_coeff_qPochhammerInfPS_prod_range_le ha hs hstep N (k + N))
        _ = 2 * (Fintype.card (Nat.Partition (k + N)) : ℝ) := (two_mul _).symm
    exact (mul_le_mul_of_nonneg_right hsub_le (pow_nonneg (norm_nonneg q) _)).trans_eq
      (mul_assoc 2 _ _)
  rw [norm_sub_rev, ← hF_norm.of_norm.tsum_sub hPN_norm.of_norm]
  have hdiff_split := hdiff_rev_norm.sum_add_tsum_nat_add N
  rw [hsum0, zero_add] at hdiff_split
  have hb_split : ∑' k : ℕ, b (k + N) =
      (∑' d : ℕ, b d) - ∑ d ∈ Finset.range N, b d :=
    eq_sub_of_add_eq' (hb.sum_add_tsum_nat_add N)
  calc ‖∑' d : ℕ, (PowerSeries.coeff d F * q ^ d - PowerSeries.coeff d P * q ^ d)‖
      ≤ ∑' d : ℕ, ‖PowerSeries.coeff d F * q ^ d - PowerSeries.coeff d P * q ^ d‖ :=
        norm_tsum_le_tsum_norm hdiff_rev_norm
    _ = ∑' k : ℕ, ‖PowerSeries.coeff (k + N) F * q ^ (k + N) -
          PowerSeries.coeff (k + N) P * q ^ (k + N)‖ := hdiff_split.symm
    _ ≤ ∑' k : ℕ, b (k + N) := htail_le
    _ = (∑' d : ℕ, b d) - ∑ d ∈ Finset.range N, b d := hb_split

/-- Analytic evaluation of `qPochhammerInfPS a s step` on the open unit disk `‖q‖ < 1` when
`‖a‖ ≤ 1`. -/
theorem hasSum_coeff_qPochhammerInfPS {a : ℂ} (ha : ‖a‖ ≤ 1) {s step : ℕ}
    (hs : 1 ≤ s) (hstep : 1 ≤ step) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun d : ℕ ↦ PowerSeries.coeff d (qPochhammerInfPS a s step) * q ^ d)
      (TauCeti.qPochhammerInf (a * q ^ s) (q ^ step)) := by
  have hF_norm := summable_norm_coeff_qPochhammerInfPS ha hs hstep hq
  let b : ℕ → ℝ := fun d ↦ 2 * ((Fintype.card (Nat.Partition d) : ℝ) * ‖q‖ ^ d)
  have hb : Summable b := (summable_partition_card_mul_pow (norm_nonneg q) hq).mul_left 2
  have ht_ev : Tendsto (fun N : ℕ ↦ ∑' d : ℕ, PowerSeries.coeff d (∏ i ∈ Finset.range N,
        ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))) * q ^ d)
      atTop (𝓝 (∑' d : ℕ, PowerSeries.coeff d (qPochhammerInfPS a s step) * q ^ d)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun N : ℕ ↦ (∑' d : ℕ, b d) - ∑ d ∈ Finset.range N, b d) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' d : ℕ, b d)).sub hb.hasSum.tendsto_sum_nat
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (norm_tsum_coeff_qPochhammerInfPS_sub_prod_le ha hs hstep hq) hlim0
  have ht_q : Tendsto (fun N : ℕ ↦ ∑' d : ℕ, PowerSeries.coeff d (∏ i ∈ Finset.range N,
        ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))) * q ^ d)
      atTop (𝓝 (TauCeti.qPochhammerInf (a * q ^ s) (q ^ step))) := by
    have hqstep : ‖q ^ step‖ < 1 := TauCeti.norm_pow_lt_one hq (by omega)
    exact (TauCeti.tendsto_qPochhammer hqstep (a * q ^ s)).congr fun N ↦
      ((summable_norm_and_tsum_qPochhammer_prod_range a q (step := step) hs N).2).symm
  exact (tendsto_nhds_unique ht_ev ht_q) ▸ hF_norm.of_norm.hasSum

/-- Analytic evaluation of `PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1` on the open unit
disk `‖q‖ < 1` when `‖a‖ ≤ 1`. -/
theorem hasSum_coeff_invOfUnit_qPochhammerInfPS {a : ℂ} (ha : ‖a‖ ≤ 1) {s step : ℕ}
    (hs : 1 ≤ s) (hstep : 1 ≤ step) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun d : ℕ ↦
        PowerSeries.coeff d (PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1) * q ^ d)
      (TauCeti.qPochhammerInf (a * q ^ s) (q ^ step))⁻¹ := by
  let F : ℂ⟦X⟧ := qPochhammerInfPS a s step
  let G : ℂ⟦X⟧ := PowerSeries.invOfUnit F 1
  have hF_norm := summable_norm_coeff_qPochhammerInfPS ha hs hstep hq
  have hG_norm := summable_norm_coeff_invOfUnit_qPochhammerInfPS ha hs hstep hq
  have hF_eval := (hasSum_coeff_qPochhammerInfPS ha hs hstep hq).tsum_eq
  have hFG_one : F * G = 1 :=
    PowerSeries.mul_invOfUnit F 1 (by simp [F, constantCoeff_qPochhammerInfPS a hs hstep])
  have hprod : TauCeti.qPochhammerInf (a * q ^ s) (q ^ step) *
      (∑' d : ℕ, PowerSeries.coeff d G * q ^ d) = 1 := by
    rw [← hF_eval, ← tsum_coeff_mul hF_norm hG_norm, hFG_one, tsum_eq_single 0]
    · simp
    · intro d hd
      simp only [PowerSeries.coeff_one, hd, ↓reduceIte, zero_mul]
  exact (eq_inv_of_mul_eq_one_right hprod) ▸ hG_norm.of_norm.hasSum

private theorem hasSum_coeff_mul {f g : ℂ⟦X⟧} {q L₁ L₂ : ℂ}
    (hf_norm : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d f * q ^ d‖)
    (hg_norm : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d g * q ^ d‖)
    (hf : HasSum (fun d : ℕ ↦ PowerSeries.coeff d f * q ^ d) L₁)
    (hg : HasSum (fun d : ℕ ↦ PowerSeries.coeff d g * q ^ d) L₂) :
    HasSum (fun d : ℕ ↦ PowerSeries.coeff d (f * g) * q ^ d) (L₁ * L₂) := by
  have heq : (∑' d : ℕ, PowerSeries.coeff d (f * g) * q ^ d) = L₁ * L₂ := by
    rw [tsum_coeff_mul hf_norm hg_norm, hf.tsum_eq, hg.tsum_eq]
  exact heq ▸ (summable_norm_coeff_mul hf_norm hg_norm).of_norm.hasSum

private theorem hasSum_coeff_X_pow_mul {H : ℂ⟦X⟧} {q L : ℂ} (k : ℕ)
    (hH : HasSum (fun d : ℕ ↦ PowerSeries.coeff d H * q ^ d) L) :
    HasSum (fun d : ℕ ↦ PowerSeries.coeff d ((PowerSeries.X : ℂ⟦X⟧) ^ k * H) * q ^ d)
      (q ^ k * L) := by
  have hmul : HasSum (fun d : ℕ ↦ q ^ k * (PowerSeries.coeff d H * q ^ d)) (q ^ k * L) :=
    hH.mul_left (q ^ k)
  refine ((add_left_injective k).hasSum_iff (f := fun d : ℕ ↦
    PowerSeries.coeff d ((PowerSeries.X : ℂ⟦X⟧) ^ k * H) * q ^ d) ?_).mp ?_
  · intro d hd
    have hlt : ¬ k ≤ d := fun hle ↦ hd ⟨d - k, Nat.sub_add_cancel hle⟩
    simp only [PowerSeries.coeff_X_pow_mul', hlt, ↓reduceIte, zero_mul]
  · refine hmul.congr_fun fun d ↦ ?_
    dsimp only [Function.comp_def]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left k d) h,
      Nat.add_sub_cancel, pow_add]
    ring

private theorem norm_zeta_pow_le_one (m j : ℕ) : ‖zeta m ^ j‖ ≤ 1 := by
  rw [norm_pow, zeta_def, show (2 * Real.pi * Complex.I / (m : ℕ)) =
    ((2 * Real.pi / m : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_pow]

private noncomputable def errorGeneralTerm (m stepA n : ℕ) : ℂ⟦X⟧ :=
  (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) * qPochhammerInfPS (1 : ℂ) (m * (n + 1)) stepA *
    ∑ j ∈ Finset.Icc 1 (m - 1),
      PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1

private noncomputable def partAntidiagWeight (r : ℝ) (k : ℕ) : ℝ :=
  ∑ ab ∈ Finset.antidiagonal k,
    ((Fintype.card (Nat.Partition ab.1) : ℝ) * r ^ ab.1) *
      ((Fintype.card (Nat.Partition ab.2) : ℝ) * r ^ ab.2)

private noncomputable def errorBoundTerm (m : ℕ) (r : ℝ) (p : ℕ × ℕ) : ℝ :=
  if m * p.1 ≤ p.2 then ((m - 1 : ℕ) : ℝ) * r ^ (m * p.1) * partAntidiagWeight r (p.2 - m * p.1)
  else 0

private theorem partAntidiagWeight_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ partAntidiagWeight r k :=
  Finset.sum_nonneg fun ab _ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr ab.1))
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr ab.2))

private theorem errorBoundTerm_nonneg {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (p : ℕ × ℕ) :
    0 ≤ errorBoundTerm m r p := by
  dsimp only [errorBoundTerm]
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _))
      (partAntidiagWeight_nonneg hr _)
  · exact le_rfl

private theorem norm_coeff_errorGeneralTerm_mul_pow_le {m stepA : ℕ} (hm : 2 ≤ m)
    (hstepA : 1 ≤ stepA) (q : ℂ) (n d : ℕ) :
    ‖PowerSeries.coeff d (errorGeneralTerm m stepA n) * q ^ d‖ ≤
      errorBoundTerm m ‖q‖ (n, d) := by
  have hm₁ : 1 ≤ m := by omega
  have hF_assoc : errorGeneralTerm m stepA n = (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) *
      (qPochhammerInfPS (1 : ℂ) (m * (n + 1)) stepA *
        ∑ j ∈ Finset.Icc 1 (m - 1),
          PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1) := by
    dsimp only [errorGeneralTerm]; exact mul_assoc _ _ _
  dsimp only [errorBoundTerm]
  rw [hF_assoc, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [norm_mul, norm_pow, PowerSeries.coeff_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (norm_nonneg q) d)).trans ?_
    rw [Finset.sum_mul, partAntidiagWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    have h1 := norm_coeff_qPochhammerInfPS_le (a := (1 : ℂ)) norm_one.le
      (Nat.mul_pos hm₁ (Nat.succ_pos n)) hstepA ab.1
    have h2 : ‖PowerSeries.coeff ab.2 (∑ j ∈ Finset.Icc 1 (m - 1),
          PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1)‖ ≤
        ((m - 1 : ℕ) : ℝ) * (Fintype.card (Nat.Partition ab.2) : ℝ) := by
      rw [map_sum]
      refine (norm_sum_le _ _).trans ?_
      have hcard : #(Finset.Icc 1 (m - 1)) = m - 1 := by rw [Nat.card_Icc]; omega
      calc ∑ j ∈ Finset.Icc 1 (m - 1),
            ‖PowerSeries.coeff ab.2
              (PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1)‖
          ≤ ∑ _j ∈ Finset.Icc 1 (m - 1), (Fintype.card (Nat.Partition ab.2) : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ norm_coeff_invOfUnit_qPochhammerInfPS_le
              (norm_zeta_pow_le_one m j) (Nat.succ_pos n) le_rfl ab.2
        _ = ((m - 1 : ℕ) : ℝ) * (Fintype.card (Nat.Partition ab.2) : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hqpow : ‖q‖ ^ d = ‖q‖ ^ (m * n) * ‖q‖ ^ ab.1 * ‖q‖ ^ ab.2 := by
      rw [show d = m * n + (ab.1 + ab.2) by omega, pow_add, pow_add, mul_assoc]
    have hq_nn : 0 ≤ ‖q‖ ^ (m * n) * ‖q‖ ^ ab.1 * ‖q‖ ^ ab.2 :=
      mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg q) _))
        (pow_nonneg (norm_nonneg q) _)
    rw [norm_mul, hqpow]
    calc ‖PowerSeries.coeff ab.1 (qPochhammerInfPS (1 : ℂ) (m * (n + 1)) stepA)‖ *
          ‖PowerSeries.coeff ab.2 (∑ j ∈ Finset.Icc 1 (m - 1),
            PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1)‖ *
          (‖q‖ ^ (m * n) * ‖q‖ ^ ab.1 * ‖q‖ ^ ab.2)
        ≤ (Fintype.card (Nat.Partition ab.1) : ℝ) *
            (((m - 1 : ℕ) : ℝ) * (Fintype.card (Nat.Partition ab.2) : ℝ)) *
            (‖q‖ ^ (m * n) * ‖q‖ ^ ab.1 * ‖q‖ ^ ab.2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)) hq_nn
      _ = ((m - 1 : ℕ) : ℝ) * ‖q‖ ^ (m * n) *
            (((Fintype.card (Nat.Partition ab.1) : ℝ) * ‖q‖ ^ ab.1) *
              ((Fintype.card (Nat.Partition ab.2) : ℝ) * ‖q‖ ^ ab.2)) := by ring
  · rw [zero_mul, norm_zero]

private theorem sum_range_errorBoundTerm_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hw : Summable (partAntidiagWeight r)) (N D : ℕ) :
    ∑ n ∈ Finset.range N, ∑ d ∈ Finset.range D, errorBoundTerm m r (n, d) ≤
      ∑ n ∈ Finset.range N,
        ((m - 1 : ℕ) : ℝ) * (∑' k : ℕ, partAntidiagWeight r k) * (r ^ m) ^ n := by
  have hw_nn := partAntidiagWeight_nonneg hr
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hfilt : ∑ d ∈ Finset.range D, errorBoundTerm m r (n, d) =
      ((m - 1 : ℕ) : ℝ) * r ^ (m * n) *
        ∑ d ∈ (Finset.range D).filter (fun d ↦ m * n ≤ d), partAntidiagWeight r (d - m * n) := by
    dsimp only [errorBoundTerm]
    rw [← Finset.sum_filter, Finset.mul_sum]
  have hinj : Set.InjOn (fun d : ℕ ↦ d - m * n)
      ((Finset.range D).filter (fun d ↦ m * n ≤ d)) := fun d₁ hd₁ d₂ hd₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp hd₁).2
    have h2 := (Finset.mem_filter.mp hd₂).2
    dsimp only at heq
    omega
  have hw_le : ∑ d ∈ (Finset.range D).filter (fun d ↦ m * n ≤ d),
      partAntidiagWeight r (d - m * n) ≤ ∑' k : ℕ, partAntidiagWeight r k := by
    rw [← Finset.sum_image hinj]
    exact hw.sum_le_tsum _ fun _ _ ↦ hw_nn _
  rw [hfilt, pow_mul]
  calc ((m - 1 : ℕ) : ℝ) * (r ^ m) ^ n *
        ∑ d ∈ (Finset.range D).filter (fun d ↦ m * n ≤ d), partAntidiagWeight r (d - m * n)
      ≤ ((m - 1 : ℕ) : ℝ) * (r ^ m) ^ n * ∑' k : ℕ, partAntidiagWeight r k :=
        mul_le_mul_of_nonneg_left hw_le
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (pow_nonneg hr m) n))
    _ = ((m - 1 : ℕ) : ℝ) * (∑' k : ℕ, partAntidiagWeight r k) * (r ^ m) ^ n := by ring

private theorem summable_error_bound_prod_of_summable {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) (hw : Summable (partAntidiagWeight r)) :
    Summable (errorBoundTerm m r) := by
  have hw_nn := partAntidiagWeight_nonneg hr
  have hrm : r ^ m < 1 := pow_lt_one₀ hr hr1 (by omega)
  have hgeom : Summable fun n : ℕ ↦
      ((m - 1 : ℕ) : ℝ) * (∑' k : ℕ, partAntidiagWeight r k) * (r ^ m) ^ n :=
    (summable_geometric_of_lt_one (pow_nonneg hr m) hrm).mul_left
      (((m - 1 : ℕ) : ℝ) * ∑' k : ℕ, partAntidiagWeight r k)
  refine summable_of_sum_le (errorBoundTerm_nonneg hr)
    (c := ∑' n : ℕ, ((m - 1 : ℕ) : ℝ) * (∑' k : ℕ, partAntidiagWeight r k) * (r ^ m) ^ n)
    fun u ↦ ?_
  have hu_sub : u ⊆ Finset.range (u.sup Prod.fst + 1) ×ˢ Finset.range (u.sup Prod.snd + 1) :=
    fun p hp' ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp'),
        Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp')⟩
  have hbox : ∑ p ∈ u, errorBoundTerm m r p ≤
      ∑ n ∈ Finset.range (u.sup Prod.fst + 1),
        ∑ d ∈ Finset.range (u.sup Prod.snd + 1), errorBoundTerm m r (n, d) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu_sub
      fun _ _ _ ↦ errorBoundTerm_nonneg hr _).trans_eq ?_
    rw [Finset.sum_product]
  have hrow := sum_range_errorBoundTerm_le m hr hw (u.sup Prod.fst + 1) (u.sup Prod.snd + 1)
  have hsum_row :
      (∑ n ∈ Finset.range (u.sup Prod.fst + 1),
        ((m - 1 : ℕ) : ℝ) * (∑' k : ℕ, partAntidiagWeight r k) * (r ^ m) ^ n) ≤
      ∑' n : ℕ, ((m - 1 : ℕ) : ℝ) * (∑' k : ℕ, partAntidiagWeight r k) * (r ^ m) ^ n :=
    hgeom.sum_le_tsum (Finset.range (u.sup Prod.fst + 1)) fun _ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hw_nn))
        (pow_nonneg (pow_nonneg hr m) _)
  exact hbox.trans (hrow.trans hsum_row)

private theorem summable_error_bound_prod {m : ℕ} (hm : 2 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (errorBoundTerm m ‖q‖) := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  let f : ℕ → ℝ := fun n ↦ (Fintype.card (Nat.Partition n) : ℝ) * ‖q‖ ^ n
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n)
  have hp : Summable f := summable_partition_card_mul_pow hq0 hq
  have hp_norm : Summable fun n ↦ ‖f n‖ :=
    hp.congr fun n ↦ (Real.norm_of_nonneg (hf_nn n)).symm
  have hw_norm : Summable fun k : ℕ ↦ ‖∑ ab ∈ Finset.antidiagonal k, f ab.1 * f ab.2‖ :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm hp_norm hp_norm
  have hw : Summable (partAntidiagWeight ‖q‖) := by
    refine hw_norm.congr fun k ↦ ?_
    dsimp only [partAntidiagWeight, f]
    exact Real.norm_of_nonneg (Finset.sum_nonneg fun ab _ ↦ mul_nonneg (hf_nn ab.1) (hf_nn ab.2))
  exact summable_error_bound_prod_of_summable hm hq0 hq hw

private theorem hasSum_coeff_errorGeneralTerm_d_fiber {m stepA : ℕ} (hm : 2 ≤ m)
    (q : ℂ) (d : ℕ) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff d (errorGeneralTerm m stepA n) * q ^ d)
      (PowerSeries.coeff d (∑' n : ℕ, errorGeneralTerm m stepA n) * q ^ d) := by
  have hm₁ : 1 ≤ m := by omega
  have hcoeff := coeff_tsum_of_X_pow_dvd hm₁ (errorGeneralTerm m stepA)
    (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _) d
  rw [hcoeff, Finset.sum_mul]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range (d / m + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  have hgt : d + 1 ≤ m * n := by
    have := Nat.div_add_mod d m
    have := Nat.mod_lt d (by omega : 0 < m)
    have hmul := Nat.mul_le_mul_left m hn
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hdvd : (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣ errorGeneralTerm m stepA n :=
    (pow_dvd_pow _ hgt).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [(PowerSeries.X_pow_dvd_iff.mp hdvd) d (Nat.lt_succ_self d), zero_mul]

private theorem hasSum_coeff_errorGeneralTerm_n_fiber {m stepA : ℕ} (hm : 2 ≤ m)
    (hstepA : 1 ≤ stepA) {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    HasSum (fun d : ℕ ↦ PowerSeries.coeff d (errorGeneralTerm m stepA n) * q ^ d)
      (q ^ (m * n) * TauCeti.qPochhammerInf (q ^ (m * (n + 1))) (q ^ stepA) *
        ∑ j ∈ Finset.Icc 1 (m - 1), (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹) := by
  have hm₁ : 1 ≤ m := by omega
  let A : ℂ⟦X⟧ := qPochhammerInfPS (1 : ℂ) (m * (n + 1)) stepA
  let Bj : ℕ → ℂ⟦X⟧ := fun j ↦ PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1
  let B : ℂ⟦X⟧ := ∑ j ∈ Finset.Icc 1 (m - 1), Bj j
  have hA_has : HasSum (fun d : ℕ ↦ PowerSeries.coeff d A * q ^ d)
      (TauCeti.qPochhammerInf (q ^ (m * (n + 1))) (q ^ stepA)) := by
    simpa only [one_mul] using
      hasSum_coeff_qPochhammerInfPS (a := (1 : ℂ)) norm_one.le
        (Nat.mul_pos hm₁ (Nat.succ_pos n)) hstepA hq
  have hA_norm := summable_norm_coeff_qPochhammerInfPS (a := (1 : ℂ)) norm_one.le
    (Nat.mul_pos hm₁ (Nat.succ_pos n)) hstepA hq
  have hBj_has : ∀ j ∈ Finset.Icc 1 (m - 1),
      HasSum (fun d : ℕ ↦ PowerSeries.coeff d (Bj j) * q ^ d)
        (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹ := fun j _ ↦ by
    simpa only [pow_one] using
      hasSum_coeff_invOfUnit_qPochhammerInfPS (norm_zeta_pow_le_one m j) (Nat.succ_pos n) le_rfl hq
  have hB_has : HasSum (fun d : ℕ ↦ PowerSeries.coeff d B * q ^ d)
      (∑ j ∈ Finset.Icc 1 (m - 1), (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹) :=
    (hasSum_sum hBj_has).congr_fun fun d ↦ by simp only [B, map_sum, Finset.sum_mul]
  have hB_norm : Summable fun d : ℕ ↦ ‖PowerSeries.coeff d B * q ^ d‖ := by
    have hsumj : Summable fun d : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
        ‖PowerSeries.coeff d (Bj j) * q ^ d‖ :=
      summable_sum fun j _ ↦ summable_norm_coeff_invOfUnit_qPochhammerInfPS
        (norm_zeta_pow_le_one m j) (Nat.succ_pos n) le_rfl hq
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hsumj
    simp only [B, map_sum, Finset.sum_mul]
    exact norm_sum_le _ _
  rw [mul_assoc (q ^ (m * n))]
  refine (hasSum_coeff_X_pow_mul (m * n) (hasSum_coeff_mul hA_norm hB_norm hA_has hB_has)).congr_fun
    fun d ↦ ?_
  dsimp only [errorGeneralTerm, A, B, Bj]
  rw [mul_assoc ((PowerSeries.X : ℂ⟦X⟧) ^ (m * n))]

/-- Analytic coefficient-sum evaluation of the general $m$-th-order error series on the open unit
disk `‖q‖ < 1`. -/
theorem hasSum_coeff_tsum_error_general {m stepA : ℕ} (hm : 2 ≤ m) (hstepA : 1 ≤ stepA)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun d : ℕ ↦ PowerSeries.coeff d (∑' n : ℕ,
        (PowerSeries.X : ℂ⟦X⟧) ^ (m * n) *
          qPochhammerInfPS (1 : ℂ) (m * (n + 1)) stepA *
          ∑ j ∈ Finset.Icc 1 (m - 1),
            PowerSeries.invOfUnit (qPochhammerInfPS (zeta m ^ j) (n + 1) 1) 1) * q ^ d)
      (∑' n : ℕ, q ^ (m * n) * TauCeti.qPochhammerInf (q ^ (m * (n + 1))) (q ^ stepA) *
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (TauCeti.qPochhammerInf (zeta m ^ j * q ^ (n + 1)) q)⁻¹) := by
  let T : ℕ × ℕ → ℂ := fun p ↦ PowerSeries.coeff p.2 (errorGeneralTerm m stepA p.1) * q ^ p.2
  have hST : Summable T :=
    Summable.of_norm_bounded (summable_error_bound_prod hm hq) fun ⟨n, d⟩ ↦
      norm_coeff_errorGeneralTerm_mul_pow_le hm hstepA q n d
  have hHasSumSwap : HasSum (fun p : ℕ × ℕ ↦ T p.swap) (∑' p : ℕ × ℕ, T p) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff).mpr hST.hasSum
  have hres1 := hHasSumSwap.prod_fiberwise
    (hasSum_coeff_errorGeneralTerm_d_fiber hm (stepA := stepA) q)
  have hres2 := hST.hasSum.prod_fiberwise (hasSum_coeff_errorGeneralTerm_n_fiber hm hstepA hq)
  rw [← hres2.tsum_eq] at hres1
  exact hres1

end Papers.arxiv_2512_12346
