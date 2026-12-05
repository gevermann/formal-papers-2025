module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca,
"MacMahon-type q-series", arXiv:2512.00978 (v1), https://arxiv.org/abs/2512.00978v1.
Original paper copyright (c) 2025 Mircea Merca, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_00978/README.md. -/

public import Papers.arxiv_2512_00978.TruncatedTheorems
public import Papers.arxiv_2512_00978.ThetaAndPartitions
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Evaluation

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Infinite-Limit MacMahon-Type $q$-Series Identities

Formalizes Theorems 3 (`\label{T4}`, lines 367–374, 429–434, 670–681) and 4 (`\label{TT4}`,
lines 448–467) together with the Section 5 concluding remarks identities (lines 787–792) of
`arXiv:2512.00978v1` (`elsarticle-template-num-names_1.tex`) in
`namespace Papers.arxiv_2512_00978` under standard Lean axioms. -/

public section

namespace Papers.arxiv_2512_00978

open scoped ArithmeticFunction.sigma PowerSeries PowerSeries.WithPiTopology
open TauCeti (qPochhammer qPochhammerInf)

private lemma norm_unit_cast {𝕜 : Type*} [NormedField 𝕜] (ε : ℤˣ) : ‖((ε : ℤ) : 𝕜)‖ = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
private lemma norm_sq_lt_one' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
private lemma ps_unit_pow_mul_nat' (ε : ℤˣ) (a b : ℕ) :
    (ε : ℤ⟦X⟧) ^ a * (b : ℤ⟦X⟧) = PowerSeries.C ((ε : ℤ) ^ a * (b : ℤ)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
private lemma ps_neg_unit_pow_mul_nat' (ε : ℤˣ) (a b : ℕ) :
    (-ε : ℤ⟦X⟧) ^ a * (b : ℤ⟦X⟧) = PowerSeries.C ((-(ε : ℤ)) ^ a * (b : ℤ)) := by simp
private lemma choose_le_four_pow' (j l : ℕ) : ((2 * j).choose l : ℝ) ≤ 4 ^ j := by
  by_cases hlj : l ≤ 2 * j
  · exact_mod_cast (Nat.sum_range_choose (2 * j) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (by rw [pow_mul]; norm_num)
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]; positivity
private lemma qPochhammerInf_div_sq_ne_zero {𝕜 : Type*} [NormedField 𝕜] {a b : 𝕜}
    (hb : ‖b‖ < 1) (ha : ‖a‖ < 1) : qPochhammerInf a b ^ 2 / qPochhammerInf b b ^ 2 ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hb ha))
    (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hb hb))

/-! ### Formal product series and `HasEvalAt` bridges -/

/-- Formal power series lift of $(\pm q; q)_\infty^2 / (q; q)_\infty^2$. -/
noncomputable def vProdSeries (ε : ℤˣ) : ℤ⟦X⟧ := if ε = 1 then 1 else overpartitionPairSeries ℤ
/-- Definitional unfolding of `vProdSeries`. -/
theorem vProdSeries_def (ε : ℤˣ) :
    vProdSeries ε = if ε = 1 then 1 else overpartitionPairSeries ℤ := by rfl
/-- Evaluation of `vProdSeries` at $\varepsilon = 1$. -/
@[simp, grind =] theorem vProdSeries_one : vProdSeries 1 = 1 := by simp [vProdSeries_def]
/-- Evaluation of `vProdSeries` at $\varepsilon = -1$. -/
@[simp, grind =] theorem vProdSeries_neg_one : vProdSeries (-1) = overpartitionPairSeries ℤ := by
  simp [vProdSeries_def]
/-- Formal power series lift of $(\pm q; q^2)_\infty^2 / (q^2; q^2)_\infty^2$. -/
noncomputable def wProdSeries (ε : ℤˣ) : ℤ⟦X⟧ :=
  (PowerSeries.rescale (-(ε : ℤ)) (Nat.Partition.oddDistinctsSeries ℤ) *
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ)) ^ 2
/-- Definitional unfolding of `wProdSeries`. -/
theorem wProdSeries_def (ε : ℤˣ) :
    wProdSeries ε = (PowerSeries.rescale (-(ε : ℤ)) (Nat.Partition.oddDistinctsSeries ℤ) *
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ)) ^ 2 := by rfl
/-- Evaluation of `wProdSeries` at $\varepsilon = -1$ as `podBipartitionSeries ℤ`. -/
@[simp, grind =] theorem wProdSeries_neg_one : wProdSeries (-1) = podBipartitionSeries ℤ := by
  rw [wProdSeries_def, podBipartitionSeries_eq_sq,
    Nat.Partition.podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries]; simp
/-- Analytic `HasEvalAt` evaluation of `vProdSeries ε` at $q$ across $\lVert q \rVert < 1$. -/
theorem hasEvalAt_vProdSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (ε : ℤˣ) {q : 𝕜}
    (hq : ‖q‖ < 1) : HasEvalAt (vProdSeries ε) q
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [vProdSeries_one, Units.val_one, Int.cast_one, one_mul,
      div_self (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))]
    exact HasEvalAt.one q
  · rw [vProdSeries_neg_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, ← div_pow]; exact hasEvalAt_overpartitionPairSeries hq
/-- Analytic `HasEvalAt` evaluation of `wProdSeries ε` at $q$ across $\lVert q \rVert < 1$. -/
theorem hasEvalAt_wProdSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (ε : ℤˣ) {q : 𝕜}
    (hq : ‖q‖ < 1) : HasEvalAt (wProdSeries ε) q
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) := by
  have hodd : HasEvalAt (PowerSeries.rescale (-(ε : ℤ)) (Nat.Partition.oddDistinctsSeries ℤ)) q
      (qPochhammerInf ((ε : 𝕜) * q) (q ^ 2)) := by
    have h := (hasEvalAt_oddDistinctsSeries (q := (((-(ε : ℤ) : ℤ) : 𝕜) * q)) (by
      rw [norm_mul, Int.cast_neg, norm_neg, norm_unit_cast, one_mul]; exact hq)).rescale (-(ε : ℤ))
    rwa [show -(((-(ε : ℤ) : ℤ) : 𝕜) * q) = (ε : 𝕜) * q by simp,
      show (((-(ε : ℤ) : ℤ) : 𝕜) * q) ^ 2 = q ^ 2 by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp] at h
  rw [wProdSeries_def, ← div_pow, div_eq_mul_inv]
  exact (hodd.mul ((hasEvalAt_partitionSeries (norm_sq_lt_one' hq)).expand (NeZero.ne 2))).pow 2

/-! ### Uniform domination, $m \to \infty$ limit, and analytic infinite-limit identities -/

private lemma norm_trunc_sum_le {𝕜 : Type*} [NormedField 𝕜] (ε : ℤˣ) (j m : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) (e : ℕ → ℕ) (he : ∀ x, 1 ≤ x → 1 ≤ e x) :
    ‖∑ f ∈ truncWeaklyIncFinset j m,
        ∏ i : Fin j, q ^ (e (f i)) / (1 - (ε : 𝕜) * q ^ (e (f i))) ^ 2‖ ≤
      ∑ f ∈ truncWeaklyIncFinset j m,
        ∏ i : Fin j, ‖q‖ ^ (e (f i)) / (1 - ‖q‖ ^ (e (f i))) ^ 2 := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f hf ↦ ?_); rw [norm_prod]; gcongr with i
  have hfi : 1 ≤ e (f i) := he (f i) ((mem_truncWeaklyIncFinset.mp hf).1 i).1
  have hqr : ‖q‖ ^ (e (f i)) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [norm_div, norm_pow, norm_pow]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _)
    (sq_pos_of_pos (sub_pos.mpr hqr)) (pow_le_pow_left₀ (sub_pos.mpr hqr).le (by
      simpa only [norm_one, norm_mul, norm_unit_cast, one_mul, norm_pow] using
        norm_sub_norm_le (1 : 𝕜) ((ε : 𝕜) * q ^ (e (f i)))) 2)
private lemma summable_four_pow_of_rec {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrad : 4 * r < (1 - r) ^ 2) {s : ℕ} (hs : 1 ≤ s) (V : ℕ → ℕ → ℝ) (Vinf : ℕ → ℝ)
    (hV0 : ∀ j, V j 0 = if j = 0 then 1 else 0)
    (hVrec : ∀ m j, V j (m + 1) = ∑ i ∈ Finset.range (j + 1),
      V i m * (r ^ (s * m + 1) / (1 - r ^ (s * m + 1)) ^ 2) ^ (j - i))
    (htend : ∀ j, Filter.Tendsto (V j) Filter.atTop (nhds (Vinf j))) :
    (∀ j m, V j m ≤ Vinf j) ∧ Summable (fun j : ℕ ↦ (4 : ℝ) ^ j * Vinf j) := by
  let c (m : ℕ) : ℝ := 4 * (r ^ (s * m + 1) / (1 - r ^ (s * m + 1)) ^ 2)
  have hden1 : 0 < 1 - r := sub_pos.mpr hr1
  have hc0_lt : c 0 < 1 := by
    simpa [c] using ((div_lt_one (sq_pos_of_pos hden1)).mpr hrad).trans_eq' (by ring)
  have hrt1 (m : ℕ) : r ^ (s * m + 1) ≤ r := by
    simpa using pow_le_pow_of_le_one hr0 hr1.le (by omega : 1 ≤ s * m + 1)
  have hc_le (m : ℕ) : c m ≤ (4 / (1 - r) ^ 2) * r ^ (m + 1) :=
    (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
      (pow_le_pow_of_le_one hr0 hr1.le (by nlinarith : m + 1 ≤ s * m + 1)) (sq_pos_of_pos hden1)
      (pow_le_pow_left₀ hden1.le (sub_le_sub_left (hrt1 m) 1) 2)) (by norm_num)).trans_eq (by ring)
  have hc_b (m : ℕ) : 0 ≤ c m ∧ c m ≤ c 0 ∧ c m < 1 := by
    have hle0 : c m ≤ c 0 := by
      simpa [c] using mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (hrt1 m)
        (sq_pos_of_pos hden1) (pow_le_pow_left₀ hden1.le (sub_le_sub_left (hrt1 m) 1) 2))
        (by norm_num : (0 : ℝ) ≤ 4)
    exact ⟨by positivity, hle0, hle0.trans_lt hc0_lt⟩
  have hstep : ∀ m, (∀ j, 0 ≤ V j m) ∧ Summable (fun j ↦ (4 : ℝ) ^ j * V j m) ∧
      (∑' j : ℕ, (4 : ℝ) ^ j * V j m) = ∏ i ∈ Finset.range m, (1 - c i)⁻¹ := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨fun j ↦ by rw [hV0]; split_ifs <;> positivity, summable_of_ne_finset_zero (s := {0})
        fun j hj ↦ by simp [hV0, show j ≠ 0 from by simpa using hj], ?_⟩
      rw [Finset.prod_range_zero, tsum_eq_single 0 fun j hj ↦ by simp [hV0, hj], hV0]; simp
    | succ m ih =>
      have hcg (j : ℕ) : (∑ x ∈ Finset.antidiagonal j, ((4 : ℝ) ^ x.1 * V x.1 m) * c m ^ x.2) =
          (4 : ℝ) ^ j * V j (m + 1) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i d ↦ ((4 : ℝ) ^ i * V i m) * c m ^ d), hVrec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; rw [mul_pow, show (4 : ℝ) ^ j = 4 ^ i * 4 ^ (j - i) by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]]; ring
      have hcs := summable_geometric_of_lt_one (hc_b m).1 (hc_b m).2.2
      have hn1 := ih.2.1.congr fun i ↦
        (Real.norm_of_nonneg (mul_nonneg (by positivity) (ih.1 i))).symm
      have hn2 := hcs.congr fun n ↦ (Real.norm_of_nonneg (pow_nonneg (hc_b m).1 n)).symm
      refine ⟨fun j ↦ hVrec m j ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih.1 i) (by positivity),
        (summable_sum_mul_antidiagonal_of_summable_norm' hn1 ih.2.1 hn2 hcs).congr hcg, ?_⟩
      rw [Finset.prod_range_succ, ← ih.2.2, ← tsum_geometric_of_lt_one (hc_b m).1 (hc_b m).2.2,
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm' hn1 ih.2.1 hn2 hcs]
      exact tsum_congr fun j ↦ (hcg j).symm
  have hle_inf (j m : ℕ) : V j m ≤ Vinf j := ge_of_tendsto (htend j) (Filter.eventually_atTop.mpr
    ⟨m, fun _ hn ↦ (monotone_nat_of_le_succ fun k ↦ by
      rw [hVrec k j]
      exact (by simp : V j k = V j k * (r ^ (s * k + 1) / (1 - r ^ (s * k + 1)) ^ 2) ^ (j - j))
        |>.trans_le (Finset.single_le_sum (f := fun i ↦ V i k * (r ^ (s * k + 1) /
            (1 - r ^ (s * k + 1)) ^ 2) ^ (j - i))
          (fun i _ ↦ mul_nonneg ((hstep k).1 i) (by positivity))
          (Finset.mem_range.mpr (Nat.lt_succ_self j)))) hn⟩)
  have hsum_c : Summable fun i : ℕ ↦ c i / (1 - c 0) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left
      ((4 / (1 - r) ^ 2) * r / (1 - c 0))).of_nonneg_of_le
      (fun i ↦ div_nonneg (hc_b i).1 (sub_pos.mpr hc0_lt).le) fun i ↦
        (div_le_div_of_nonneg_right (hc_le i) (sub_pos.mpr hc0_lt).le).trans_eq
          (by rw [pow_succ']; ring)
  have hprod_le (m : ℕ) : (∏ i ∈ Finset.range m, (1 - c i)⁻¹) ≤
      Real.exp (∑' i : ℕ, c i / (1 - c 0)) := by
    have hle1 : (∏ i ∈ Finset.range m, (1 - c i)⁻¹) ≤
        ∏ i ∈ Finset.range m, Real.exp (c i / (1 - c 0)) := by
      gcongr with i
      · exact fun j _ ↦ inv_nonneg.mpr (sub_pos.mpr (hc_b j).2.2).le
      · have h1 := sub_pos.mpr (hc_b i).2.2
        have : (1 - c i)⁻¹ = c i / (1 - c i) + 1 := by field_simp [h1.ne']; ring
        have := div_le_div_of_nonneg_left (hc_b i).1 (sub_pos.mpr hc0_lt)
          (sub_le_sub_left (hc_b i).2.1 1)
        linarith [Real.add_one_le_exp (c i / (1 - c 0))]
    exact (Real.exp_sum _ _ ▸ hle1).trans (Real.exp_le_exp.mpr (hsum_c.sum_le_tsum _ fun i _ ↦
      div_nonneg (hc_b i).1 (sub_pos.mpr hc0_lt).le))
  refine ⟨hle_inf, summable_of_sum_le (fun j ↦ mul_nonneg (by positivity)
    (((hstep 0).1 j).trans (hle_inf j 0))) fun F ↦ le_of_tendsto
      (tendsto_finsetSum F fun j _ ↦ (htend j).const_mul ((4 : ℝ) ^ j))
      (Filter.Eventually.of_forall fun m ↦ ((hstep m).2.1.sum_le_tsum F fun j _ ↦
        mul_nonneg (by positivity) ((hstep m).1 j)).trans ((hstep m).2.2.symm ▸ hprod_le m))⟩
private lemma macMahonVTrunc_dom {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) : (∀ j m, macMahonVTrunc 1 j m ‖q‖ ≤ macMahonV 1 j ‖q‖) ∧
      Summable (fun j : ℕ ↦ (4 : ℝ) ^ j * macMahonV 1 j ‖q‖) :=
  summable_four_pow_of_rec (norm_nonneg q) hq hq_rad le_rfl (macMahonVTrunc 1 · · ‖q‖)
    (macMahonV 1 · ‖q‖) (macMahonVTrunc_zero_right 1 · ‖q‖)
    (fun m j ↦ by rw [macMahonVTrunc_succ_right, one_mul]; simp [Units.val_one])
    (fun j ↦ tendsto_macMahonVTrunc 1 j (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq))
private lemma macMahonWTrunc_dom {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) : (∀ j m, macMahonWTrunc 1 j m ‖q‖ ≤ macMahonW 1 j ‖q‖) ∧
      Summable (fun j : ℕ ↦ (4 : ℝ) ^ j * macMahonW 1 j ‖q‖) :=
  summable_four_pow_of_rec (norm_nonneg q) hq hq_rad (by omega : 1 ≤ 2)
    (macMahonWTrunc 1 · · ‖q‖) (macMahonW 1 · ‖q‖) (macMahonWTrunc_zero_right 1 · ‖q‖)
    (fun m j ↦ by rw [macMahonWTrunc_succ_right]; simp [Units.val_one])
    (fun j ↦ tendsto_macMahonWTrunc 1 j (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq))
private lemma tendsto_mul_seriesH_sq_atTop {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ q ^ k * seriesH k m (q ^ 2) (q ^ 2)) Filter.atTop
      (nhds (∑' j : ℕ, q ^ (2 * j + k) /
        (qPochhammer (q ^ 2) (q ^ 2) j * qPochhammer (q ^ 2) (q ^ 2) (j + k)))) := by
  set Q : 𝕜 := q ^ 2; have hQ : ‖Q‖ < 1 := norm_sq_lt_one' hq
  have hQr : ‖(‖Q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg Q)]
  have hinf_pos : 0 < qPochhammerInf ‖Q‖ ‖Q‖ :=
    lt_of_le_of_ne (ge_of_tendsto (TauCeti.tendsto_qPochhammer hQr ‖Q‖)
      (Filter.Eventually.of_forall fun n ↦ (TauCeti.qPochhammer_pos hQ (norm_nonneg Q) hQ.le n).le))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQr hQr).symm
  set B : ℝ := Real.exp (1 / (1 - ‖Q‖)) / qPochhammerInf ‖Q‖ ‖Q‖
  have hfac (m n : ℕ) : ‖qPochhammer (Q ^ m) Q n / qPochhammer Q Q n‖ ≤ B := by
    rw [div_eq_mul_inv, norm_mul, norm_inv]
    have htail : qPochhammerInf (‖Q‖ * ‖Q‖ ^ n) ‖Q‖ ≤ 1 :=
      le_of_tendsto (TauCeti.tendsto_qPochhammer hQr (‖Q‖ * ‖Q‖ ^ n))
        (Filter.Eventually.of_forall fun M ↦ (TauCeti.qPochhammer_def _ _ _).trans_le <|
          (show (∏ r ∈ Finset.range M, (1 - ‖Q‖ * ‖Q‖ ^ n * ‖Q‖ ^ r)) ≤
              ∏ _ ∈ Finset.range M, (1 : ℝ) by
            gcongr with r
            · exact fun j _ ↦ sub_nonneg.mpr (by
                rw [← pow_succ', ← pow_add]; exact pow_le_one₀ (norm_nonneg Q) hQ.le)
            · linarith [show 0 ≤ ‖Q‖ * ‖Q‖ ^ n * ‖Q‖ ^ r by positivity]).trans_eq
              Finset.prod_const_one)
    have hden_le : qPochhammerInf ‖Q‖ ‖Q‖ ≤ ‖qPochhammer Q Q n‖ := by
      refine ((TauCeti.qPochhammerInf_eq_qPochhammer_mul hQr ‖Q‖ n).symm ▸ mul_le_of_le_one_right
        (TauCeti.qPochhammer_pos hQ (norm_nonneg Q) hQ.le n).le htail).trans ?_
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]; gcongr with r
      · exact fun j _ ↦ sub_nonneg.mpr (by
          rw [← pow_succ']; exact pow_le_one₀ (norm_nonneg Q) hQ.le)
      · simpa only [norm_one, norm_mul, norm_pow] using norm_sub_norm_le (1 : 𝕜) (Q * Q ^ r)
    exact mul_le_mul ((QCalculus.norm_qPochhammer_le_exp (Q ^ m) hQ n).trans <| Real.exp_le_exp.mpr
      <| div_le_div_of_nonneg_right (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg Q) hQ.le)
        (sub_pos.mpr hQ).le) (inv_anti₀ hinf_pos hden_le) (inv_nonneg.mpr (norm_nonneg _))
      (Real.exp_pos _).le
  have hp1 (n : ℕ) :
      Filter.Tendsto (fun m : ℕ ↦ qPochhammer (Q ^ m) Q n) Filter.atTop (nhds 1) := by
    have hp := tendsto_finsetProd (Finset.range n) fun r _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : 𝕜))).sub
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).mul_const (Q ^ r))
    rw [Finset.prod_const_one] at hp; simpa only [TauCeti.qPochhammer_def] using hp
  simp_rw [seriesH_def, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ ↦ ‖q ^ k‖ * (B * B * ‖Q‖ ^ j))
    (((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left (B * B)).mul_left ‖q ^ k‖)
    (fun j ↦ ?_) (Filter.Eventually.of_forall fun m j ↦ ?_)
  · have hlim := tendsto_const_nhds (x := q ^ k).mul ((((hp1 j).div_const (qPochhammer Q Q j)).mul
      ((hp1 (k + j)).div_const (qPochhammer Q Q (k + j)))).mul_const (Q ^ j))
    rwa [show q ^ k * ((1 / qPochhammer Q Q j * (1 / qPochhammer Q Q (k + j))) * Q ^ j) =
        q ^ (2 * j + k) / (qPochhammer Q Q j * qPochhammer Q Q (j + k)) by
      rw [show Q ^ j = q ^ (2 * j) by rw [← pow_mul], add_comm k j]
      field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hQ j,
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hQ (j + k)]
      rw [← pow_add, add_comm k (2 * j)]] at hlim
  · rw [norm_mul (q ^ k), norm_mul, norm_mul, norm_pow Q]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul (hfac m j) (hfac m (k + j)) (norm_nonneg _) (div_nonneg (Real.exp_pos _).le
        hinf_pos.le)) (pow_nonneg (norm_nonneg Q) j)) (norm_nonneg _)

private lemma hasSum_choose_mul_limit_aux {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (ε : ℤˣ) (k : ℕ) {L : 𝕜} (Vtrunc : ℕ → ℕ → 𝕜) (Vinf : ℕ → 𝕜) (V1inf : ℕ → ℝ) (R : ℕ → 𝕜)
    (hVlim : ∀ j, Filter.Tendsto (Vtrunc j) Filter.atTop (nhds (Vinf j)))
    (hVdom : ∀ j m, ‖Vtrunc j m‖ ≤ V1inf j) (hV1sum : Summable fun j : ℕ ↦ (4 : ℝ) ^ j * V1inf j)
    (htrunc : ∀ m, (∑' j : ℕ, if k ≤ j then (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) *
      Vtrunc j m else 0) = R m) (hRlim : Filter.Tendsto R Filter.atTop (nhds L)) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
      (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * Vinf j else 0) L := by
  have hb (m j : ℕ) : ‖if k ≤ j then (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) *
      Vtrunc j m else 0‖ ≤ (4 : ℝ) ^ j * V1inf j := by
    by_cases hkj : k ≤ j <;> simp only [hkj, ↓reduceIte]
    · simp only [norm_mul, norm_pow, norm_neg, norm_unit_cast, one_pow, one_mul]
      exact mul_le_mul ((Nat.norm_cast_le (α := 𝕜) _).trans (by
        rw [norm_one, mul_one]; exact choose_le_four_pow' j _)) (hVdom j m) (norm_nonneg _)
        (by positivity)
    · rw [norm_zero]; exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hVdom j 0))
  have htl (j : ℕ) : Filter.Tendsto (fun m : ℕ ↦ if k ≤ j then (-ε : 𝕜) ^ (j - k) *
      ((2 * j).choose (j - k) : 𝕜) * Vtrunc j m else 0) Filter.atTop
      (nhds (if k ≤ j then (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * Vinf j else 0)) := by
    by_cases hkj : k ≤ j <;> simp only [hkj, ↓reduceIte]
    · exact (hVlim j).const_mul _
    · exact tendsto_const_nhds
  have hlim := tendsto_tsum_of_dominated_convergence hV1sum htl (Filter.Eventually.of_forall hb)
  simp_rw [htrunc] at hlim
  exact (tendsto_nhds_unique hlim hRlim) ▸ (hV1sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦
    le_of_tendsto (htl j).norm (Filter.Eventually.of_forall fun m ↦ hb m j)).of_norm.hasSum
private lemma subtype_tsum_of_ite_hasSum {𝕜 : Type*} [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    [T2Space 𝕜] {k : ℕ} {f : ℕ → 𝕜} {L : 𝕜}
    (h : HasSum (fun j : ℕ ↦ if k ≤ j then f j else 0) L) : (∑' j : {j : ℕ // k ≤ j}, f j) = L :=
  ((((Subtype.val_injective (p := fun j : ℕ ↦ k ≤ j)).hasSum_iff fun j hj ↦ by
    simp [show ¬ k ≤ j from fun hkj ↦ hj ⟨⟨j, hkj⟩, rfl⟩]).mpr h).congr_fun
      fun j ↦ by simp [j.2]).tsum_eq

section AnalyticTheorem3Public
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Pre-false-theta $m \to \infty$ limit (`HasSum`) for $V_j^\pm(q)$. -/
theorem hasSum_choose_mul_macMahonV_eq_qPochhammerInf (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonV ε j q else 0)
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 * ∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k))) := by
  obtain ⟨hle, hsum⟩ := macMahonVTrunc_dom hq hq_rad
  exact hasSum_choose_mul_limit_aux ε k (fun j m ↦ macMahonVTrunc ε j m q)
    (fun j ↦ macMahonV ε j q) (fun j ↦ macMahonV 1 j ‖q‖)
    (fun m ↦ qPochhammer ((ε : 𝕜) * q) q m ^ 2 * (q ^ k * seriesH k m q (q ^ 2)))
    (fun j ↦ tendsto_macMahonVTrunc ε j hq) (fun j m ↦ (by
      rw [macMahonVTrunc_def, macMahonVTrunc_def]
      simpa using norm_trunc_sum_le ε j m hq id fun _ h ↦ h : _ ≤ _).trans (hle j m)) hsum
    (fun m ↦ by rw [tsum_choose_mul_macMahonVTrunc ε k m hq hq_rad, mul_assoc])
    (((TauCeti.tendsto_qPochhammer hq ((ε : 𝕜) * q)).pow 2).mul (tendsto_mul_seriesH_atTop k hq))
/-- Pre-false-theta $m \to \infty$ limit (`tsum`) for $V_j^\pm(q)$. -/
theorem tsum_choose_mul_macMahonV_eq_qPochhammerInf (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : ℕ, if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonV ε j q else 0) =
      TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 * ∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k)) :=
  (hasSum_choose_mul_macMahonV_eq_qPochhammerInf ε k hq hq_rad).tsum_eq
/-- Pre-false-theta $m \to \infty$ limit (`HasSum`) for $W_j^\pm(q)$. -/
theorem hasSum_choose_mul_macMahonW_eq_qPochhammerInf (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonW ε j q else 0)
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 * ∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j + k))) := by
  obtain ⟨hle, hsum⟩ := macMahonWTrunc_dom hq hq_rad
  exact hasSum_choose_mul_limit_aux ε k (fun j m ↦ macMahonWTrunc ε j m q)
    (fun j ↦ macMahonW ε j q) (fun j ↦ macMahonW 1 j ‖q‖)
    (fun m ↦ qPochhammer ((ε : 𝕜) * q) (q ^ 2) m ^ 2 * (q ^ k * seriesH k m (q ^ 2) (q ^ 2)))
    (fun j ↦ tendsto_macMahonWTrunc ε j hq) (fun j m ↦ (by
      rw [macMahonWTrunc_def, macMahonWTrunc_def]
      simpa using norm_trunc_sum_le ε j m hq (fun x ↦ 2 * x - 1) fun _ h ↦ by omega :
        _ ≤ _).trans (hle j m)) hsum
    (fun m ↦ by rw [tsum_choose_mul_macMahonWTrunc ε k m hq hq_rad, mul_assoc])
    (((TauCeti.tendsto_qPochhammer (norm_sq_lt_one' hq) ((ε : 𝕜) * q)).pow 2).mul
      (tendsto_mul_seriesH_sq_atTop k hq))
/-- Pre-false-theta $m \to \infty$ limit (`tsum`) for $W_j^\pm(q)$. -/
theorem tsum_choose_mul_macMahonW_eq_qPochhammerInf (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : ℕ, if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonW ε j q else 0) =
      TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 * ∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j + k)) :=
  (hasSum_choose_mul_macMahonW_eq_qPochhammerInf ε k hq hq_rad).tsum_eq
/-- Analytic binomial inversion (`HasSum`) for $V_j^\pm(q)$ in product–false-theta form. -/
theorem hasSum_choose_mul_macMahonV (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonV ε j q else 0)
      ((TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) *
        (-1 + (1 + q ^ k) * ∑' j : {j : ℕ // k ≤ j},
          (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2))) := by
  have hne := pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  rw [← qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV k hq, div_eq_mul_inv, mul_assoc,
    inv_mul_cancel_left₀ hne]
  exact hasSum_choose_mul_macMahonV_eq_qPochhammerInf ε k hq hq_rad
/-- Analytic binomial inversion (`ℕ`-`tsum`) for $V_j^\pm(q)$ in product–false-theta form. -/
theorem tsum_choose_mul_macMahonV (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : ℕ, if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonV ε j q else 0) =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) *
        (-1 + (1 + q ^ k) * ∑' j : {j : ℕ // k ≤ j},
          (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2)) :=
  (hasSum_choose_mul_macMahonV ε k hq hq_rad).tsum_eq
/-- Analytic binomial inversion (subtype-`tsum`) for $V_j^\pm(q)$ in product–false-theta form. -/
theorem tsum_subtype_choose_mul_macMahonV (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : {j : ℕ // k ≤ j}, (-ε : 𝕜) ^ ((j : ℕ) - k) *
        ((2 * (j : ℕ)).choose ((j : ℕ) - k) : 𝕜) * macMahonV ε (j : ℕ) q) =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) *
        (-1 + (1 + q ^ k) * ∑' j : {j : ℕ // k ≤ j},
          (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2)) :=
  subtype_tsum_of_ite_hasSum (hasSum_choose_mul_macMahonV ε k hq hq_rad)
/-- Analytic binomial inversion (`HasSum`) for $W_j^\pm(q)$ in product–false-theta form. -/
theorem hasSum_choose_mul_macMahonW (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonW ε j q else 0)
      ((TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) *
        ∑' j : {j : ℕ // k ≤ j},
          (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2)) := by
  have hq2 := norm_sq_lt_one' hq
  have hne := pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  rw [← qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW k hq, div_eq_mul_inv, mul_assoc,
    inv_mul_cancel_left₀ hne]
  exact hasSum_choose_mul_macMahonW_eq_qPochhammerInf ε k hq hq_rad
/-- Analytic binomial inversion (`ℕ`-`tsum`) for $W_j^\pm(q)$ in product–false-theta form. -/
theorem tsum_choose_mul_macMahonW (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : ℕ, if k ≤ j then
        (-ε : 𝕜) ^ (j - k) * ((2 * j).choose (j - k) : 𝕜) * macMahonW ε j q else 0) =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) *
        ∑' j : {j : ℕ // k ≤ j},
          (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2) :=
  (hasSum_choose_mul_macMahonW ε k hq hq_rad).tsum_eq
/-- Analytic binomial inversion (subtype-`tsum`) for $W_j^\pm(q)$ in product–false-theta form. -/
theorem tsum_subtype_choose_mul_macMahonW (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : {j : ℕ // k ≤ j}, (-ε : 𝕜) ^ ((j : ℕ) - k) *
        ((2 * (j : ℕ)).choose ((j : ℕ) - k) : 𝕜) * macMahonW ε (j : ℕ) q) =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) *
        ∑' j : {j : ℕ // k ≤ j},
          (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2) :=
  subtype_tsum_of_ite_hasSum (hasSum_choose_mul_macMahonW ε k hq hq_rad)
/-- Specialization at $k = 0$ of the analytic product–false-theta identity for $V_j^\pm(q)$. -/
theorem tsum_choose_mul_macMahonV_zero (ε : ℤˣ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : ℕ, (-ε : 𝕜) ^ j * ((2 * j).choose j : 𝕜) * macMahonV ε j q) =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) *
        (-1 + 2 * ∑' j : ℕ, (-1 : 𝕜) ^ j * q ^ (j * (j + 1) / 2)) := by
  have h := tsum_choose_mul_macMahonV_eq_qPochhammerInf ε 0 hq hq_rad
  have hft := qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV_nat 0 hq
  simp only [Nat.zero_le, ↓reduceIte, tsub_zero, add_zero] at h
  simp only [add_zero, zero_mul, Nat.zero_div, tsub_zero, pow_zero] at hft
  rw [show (1 + 1 : 𝕜) = 2 by norm_num] at hft
  rw [h, ← hft, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀
    (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))]
/-- Specialization at $k = 0$ of the analytic product–false-theta identity for $W_j^\pm(q)$. -/
theorem tsum_choose_mul_macMahonW_zero (ε : ℤˣ) {q : 𝕜} (hq : ‖q‖ < 1)
    (hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2) :
    (∑' j : ℕ, (-ε : 𝕜) ^ j * ((2 * j).choose j : 𝕜) * macMahonW ε j q) =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) *
        ∑' j : ℕ, (-1 : 𝕜) ^ j * q ^ (j * (j + 1)) := by
  have h := tsum_choose_mul_macMahonW_eq_qPochhammerInf ε 0 hq hq_rad
  have hft := qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW_nat 0 hq
  simp only [Nat.zero_le, ↓reduceIte, tsub_zero, add_zero] at h
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsub_zero] at hft
  rw [h, ← hft, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one' hq) (norm_sq_lt_one' hq)))]
end AnalyticTheorem3Public

private lemma not_summable_of_norm_ge_two_pow (sgn : ℝ) (V : ℕ → ℝ) (hsgn : ‖sgn‖ = 1)
    (hV : ∀ j, (2 : ℝ) ^ j ≤ ‖V j‖) :
    ¬ Summable (fun j : ℕ ↦ sgn ^ j * ((2 * j).choose j : ℝ) * V j) := fun hs ↦ by
  have hge (j : ℕ) : 1 ≤ ‖sgn ^ j * ((2 * j).choose j : ℝ) * V j‖ := by
    rw [norm_mul, norm_mul, norm_pow, hsgn, one_pow, one_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * j))
      ((one_le_pow₀ (by norm_num)).trans (hV j))
  linarith [ge_of_tendsto (by simpa using hs.tendsto_atTop_zero.norm)
    (Filter.Eventually.of_forall hge)]
private lemma two_pow_le_macMahonW_half (j : ℕ) : (2 : ℝ) ^ j ≤ macMahonW 1 j (1 / 2 : ℝ) := by
  let f1 : WeaklyIncPosTuple j := ⟨fun _ ↦ 1, ⟨fun _ ↦ le_rfl, monotone_const⟩⟩
  rw [macMahonW_def]
  refine le_trans ?_ (((summable_norm_macMahonW_term 1 j
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).of_norm).le_tsum f1 fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ div_nonneg (by positivity) (sq_nonneg _))
  simp only [f1, Units.val_one, Int.cast_one, one_mul, Finset.prod_const, Finset.card_fin]; norm_num
private lemma falseThetaW_half_pos :
    (0 : ℝ) < ∑' j : ℕ, (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * (j + 1)) := by
  have hs : Summable fun j : ℕ ↦ (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * (j + 1)) := by
    simpa using summable_falseThetaW_nat 0 (q := (1 / 2 : ℝ)) (by norm_num)
  have htail_le : ∑' n : ℕ, ‖(-1 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ ((n + 1) * (n + 1 + 1))‖ ≤
      1 / 3 := by
    refine ((hs.norm.comp_injective Nat.succ_injective).tsum_le_tsum (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 4 : ℝ))).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith :
      2 * (n + 1) ≤ (n + 1) * (n + 1 + 1))).trans_eq (by rw [pow_mul, pow_succ']; norm_num)
  have hsplit := hs.tsum_eq_zero_add; simp only [pow_zero, one_mul] at hsplit
  linarith [neg_le_of_abs_le ((norm_tsum_le_tsum_norm
    (hs.norm.comp_injective Nat.succ_injective)).trans htail_le)]
/-- Counterexample showing $V_j^+(1/2)$ gives a divergent binomial sum for $|q| < 1$. -/
theorem theorem3_v_not_summable_at_half :
    ‖(1 / 2 : ℝ)‖ < 1 ∧
      ¬ Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonV 1 j (1 / 2 : ℝ)) ∧
      (∑' j : ℕ, (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonV 1 j (1 / 2 : ℝ)) ≠
        (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2 : ℝ) ^ 2 /
            TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2 : ℝ) ^ 2) *
          (-1 + 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * (j + 1) / 2)) := by
  have hns := not_summable_of_norm_ge_two_pow (-1) (macMahonV 1 · (1 / 2)) (by norm_num) fun j ↦ by
    refine le_trans ?_ (le_abs_self _); rw [macMahonV_def]
    let f1 : WeaklyIncPosTuple j := ⟨fun _ ↦ 1, ⟨fun _ ↦ le_rfl, monotone_const⟩⟩
    refine le_trans ?_ (((summable_norm_macMahonV_term 1 j
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).of_norm).le_tsum f1 fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ div_nonneg (by positivity) (sq_nonneg _))
    simp only [f1, Units.val_one, Int.cast_one, one_mul, Finset.prod_const, Finset.card_fin]
    norm_num
  refine ⟨by norm_num, hns, ?_⟩
  rw [tsum_eq_zero_of_not_summable hns, div_self (pow_ne_zero 2
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num))), one_mul]
  have hs : Summable fun j : ℕ ↦ (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * (j + 1) / 2) := by
    simpa using summable_falseThetaV_nat 0 (q := (1 / 2 : ℝ)) (by norm_num)
  have hsplit := hs.sum_add_tsum_nat_add 3
  have hsum3 : (∑ i ∈ Finset.range 3, (-1 : ℝ) ^ i * (1 / 2 : ℝ) ^ (i * (i + 1) / 2)) = 5 / 8 := by
    simp [Finset.sum_range_succ]; norm_num
  have htail_norm := (summable_nat_add_iff 3).mpr hs.norm
  have htail_le : ∑' n : ℕ, ‖(-1 : ℝ) ^ (n + 3) * (1 / 2 : ℝ) ^ ((n + 3) * (n + 3 + 1) / 2)‖ ≤
      1 / 32 := by
    refine (htail_norm.tsum_le_tsum (fun n ↦ ?_) ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_left (1 / 64 : ℝ))).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith :
        (6 + n) * 2 ≤ (n + 3) * (n + 3 + 1)))).trans_eq (by rw [pow_add]; norm_num)
  linarith [neg_le_of_abs_le ((norm_tsum_le_tsum_norm htail_norm).trans htail_le)]
/-- Counterexample showing $W_j^+(1/2)$ gives a divergent binomial sum for $|q| < 1$. -/
theorem theorem3_w_not_summable_at_half :
    ‖(1 / 2 : ℝ)‖ < 1 ∧
      ¬ Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonW 1 j (1 / 2 : ℝ)) ∧
      (∑' j : ℕ, (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonW 1 j (1 / 2 : ℝ)) ≠
        (TauCeti.qPochhammerInf (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) ^ 2 /
            TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) ^ 2) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * (j + 1)) := by
  have hns := not_summable_of_norm_ge_two_pow (-1) (macMahonW 1 · (1 / 2)) (by norm_num)
    fun j ↦ (two_pow_le_macMahonW_half j).trans (le_abs_self _)
  refine ⟨by norm_num, hns, ?_⟩; rw [tsum_eq_zero_of_not_summable hns]
  exact Ne.symm (mul_ne_zero (qPochhammerInf_div_sq_ne_zero (by norm_num) (by norm_num))
    falseThetaW_half_pos.ne')
/-- Counterexample showing $W_j^-(-1/2) = (-1)^j W_j^+(1/2)$ diverges for $|q| < 1$. -/
theorem theorem3_w_neg_not_summable_at_neg_half :
    ‖(-1 / 2 : ℝ)‖ < 1 ∧
      ¬ Summable (fun j : ℕ ↦
          (1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonW (-1) j (-1 / 2 : ℝ)) ∧
      (∑' j : ℕ, (1 : ℝ) ^ j * ((2 * j).choose j : ℝ) * macMahonW (-1) j (-1 / 2 : ℝ)) ≠
        (TauCeti.qPochhammerInf (((-1 : ℤˣ) : ℝ) * (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) ^ 2) ^ 2 /
            TauCeti.qPochhammerInf ((-1 / 2 : ℝ) ^ 2) ((-1 / 2 : ℝ) ^ 2) ^ 2) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * (-1 / 2 : ℝ) ^ (j * (j + 1)) := by
  have heq_w (j : ℕ) : macMahonW (-1) j (-1 / 2 : ℝ) =
      (-1 : ℝ) ^ j * macMahonW 1 j (1 / 2 : ℝ) := by
    rw [macMahonW_def, macMahonW_def, ← tsum_mul_left]; refine tsum_congr fun f ↦ ?_
    have hfac (i : Fin j) : (-1 / 2 : ℝ) ^ (2 * f.1 i - 1) /
        (1 - ((-1 : ℤˣ) : ℝ) * (-1 / 2 : ℝ) ^ (2 * f.1 i - 1)) ^ 2 =
        (-1 : ℝ) * ((1 / 2 : ℝ) ^ (2 * f.1 i - 1) / (1 - (1 / 2 : ℝ) ^ (2 * f.1 i - 1)) ^ 2) := by
      have hodd : Odd (2 * f.1 i - 1) := ⟨f.1 i - 1, by have := f.2.1 i; omega⟩
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, hodd.neg_pow]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; simp
  have hns := not_summable_of_norm_ge_two_pow 1 (macMahonW (-1) · (-1 / 2)) (by norm_num) fun j ↦ by
    rw [heq_w, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (two_pow_le_macMahonW_half j).trans (le_abs_self _)
  refine ⟨by norm_num, hns, ?_⟩; rw [tsum_eq_zero_of_not_summable hns]
  rw [tsum_congr fun j ↦ by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, (Nat.even_mul_succ_self j).neg_pow]]
  exact Ne.symm (mul_ne_zero (qPochhammerInf_div_sq_ne_zero (by norm_num)
    (by norm_num : ‖(((-1 : ℤˣ) : ℝ) * (-1 / 2 : ℝ))‖ < 1)) falseThetaW_half_pos.ne')

/-! ### Formal power series infinite-limit identities and inversion -/

private lemma hasSum_choose_mul_series_aux (ε : ℤˣ) (k : ℕ) {V V1 : ℕ → ℤ⟦X⟧} {P F : ℤ⟦X⟧}
    (hV : ∀ j, (PowerSeries.X : ℤ⟦X⟧) ^ j ∣ V j)
    (habs : ∀ j n, |(V j).coeff n| ≤ (V1 j).coeff n)
    (v_eval v1_eval : ℕ → ℝ → ℝ) (pval fval : ℝ → ℝ)
    (hV_eval : ∀ q : ℝ, ‖q‖ < 1 → ∀ j, HasEvalAt (V j) q (v_eval j q))
    (hV1_eval : ∀ q : ℝ, ‖q‖ < 1 → ∀ j, HasEvalAt (V1 j) ‖q‖ (v1_eval j q))
    (hV1_sum : ∀ q : ℝ, ‖q‖ < 1 → 4 * ‖q‖ < (1 - ‖q‖) ^ 2 →
      Summable fun j : ℕ ↦ (4 : ℝ) ^ j * v1_eval j q)
    (hP_eval : ∀ q : ℝ, ‖q‖ < 1 → HasEvalAt P q (pval q))
    (hF_eval : ∀ q : ℝ, ‖q‖ < 1 → HasEvalAt F q (fval q))
    (hanal : ∀ q : ℝ, ‖q‖ < 1 → 4 * ‖q‖ < (1 - ‖q‖) ^ 2 →
      HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : ℝ) ^ (j - k) * ((2 * j).choose (j - k) : ℝ) * v_eval j q else 0) (pval q * fval q)) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0) (P * F) := by
  let f (j : ℕ) : ℤ⟦X⟧ := if k ≤ j then
    (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * V j else 0
  let L : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ ∑ j ∈ Finset.range (n + 1), (f j).coeff n
  have hsf : HasSum f L := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mpr fun n ↦ by
    rw [PowerSeries.coeff_mk]; refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    dsimp only [f]; split_ifs with hkj
    · simp only [ps_neg_unit_pow_mul_nat', PowerSeries.coeff_C_mul]; obtain ⟨G, hG⟩ := hV j
      simp only [Finset.mem_range] at hj
      simp [hG, PowerSeries.coeff_X_pow_mul', show ¬ j ≤ n by omega]
    · simp
  suffices hL : L = P * F from hL ▸ hsf
  refine eq_of_hasEvalAt_real_Ioo (δ := (1 / 10 : ℝ)) (by norm_num) fun q hqI ↦ ?_
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hqI.1.le]; linarith [hqI.2]
  have hq_rad : 4 * ‖q‖ < (1 - ‖q‖) ^ 2 := by
    rw [Real.norm_of_nonneg hqI.1.le]; nlinarith [hqI.1, hqI.2]
  have hf_eval (j : ℕ) : HasEvalAt (f j) q (if k ≤ j then
      (-ε : ℝ) ^ (j - k) * ((2 * j).choose (j - k) : ℝ) * v_eval j q else 0) := by
    dsimp only [f]; split_ifs with hkj
    · simp only [ps_neg_unit_pow_mul_nat']
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast] using
        (HasEvalAt.const ((-(ε : ℤ)) ^ (j - k) * ((2 * j).choose (j - k) : ℤ)) q).mul
          (hV_eval q hq j)
    · exact HasEvalAt.zero q
  have hnn (p : ℕ × ℕ) : 0 ≤ (4 : ℝ) ^ p.1 * (((V1 p.1).coeff p.2 : ℝ) * ‖q‖ ^ p.2) :=
    mul_nonneg (by positivity) (mul_nonneg
      (by exact_mod_cast (abs_nonneg _).trans (habs p.1 p.2)) (pow_nonneg (norm_nonneg q) p.2))
  have hdouble : Summable fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : ℝ) * q ^ p.2‖ := by
    refine ((summable_prod_of_nonneg hnn).mpr ⟨fun j ↦
      (hV1_eval q hq j).summable.mul_left ((4 : ℝ) ^ j), (hV1_sum q hq hq_rad).congr fun j ↦ by
        dsimp only; rw [tsum_mul_left, (hV1_eval q hq j).tsum_eq]⟩).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [f]; split_ifs with hkp
    · simp only [ps_neg_unit_pow_mul_nat', PowerSeries.coeff_C_mul, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_natCast, norm_mul, norm_pow, norm_neg, norm_unit_cast, one_pow,
        one_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul
        (show ‖((2 * p.1).choose (p.1 - k) : ℝ)‖ ≤ 4 ^ p.1 by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact choose_le_four_pow' p.1 (p.1 - k))
        (show ‖((V p.1).coeff p.2 : ℝ)‖ ≤ ((V1 p.1).coeff p.2 : ℝ) by
          rw [Real.norm_eq_abs]; exact_mod_cast habs p.1 p.2) (norm_nonneg _) (by positivity))
        (pow_nonneg (norm_nonneg q) p.2)).trans_eq (by ring)
    · simp only [map_zero, Int.cast_zero, zero_mul, norm_zero]; exact hnn p
  exact ⟨pval q * fval q, (hanal q hq hq_rad).tsum_eq ▸ (HasEvalAt.series_hasSum hsf hf_eval
    hdouble).1, (hP_eval q hq).mul (hF_eval q hq)⟩
private lemma abs_sum_unit_pow_le' {j : ℕ} (ε : ℤˣ) (s : Finset ((Fin j → ℕ) × (Fin j → ℕ))) :
    |∑ p ∈ s, (ε : ℤ) ^ ((∑ i, p.2 i) + j) * ∏ i, (p.2 i : ℤ)| ≤
      ∑ p ∈ s, (1 : ℤ) ^ ((∑ i, p.2 i) + j) * ∏ i, (p.2 i : ℤ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
    have hε : |(ε : ℤ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    simp [abs_mul, abs_pow, hε, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Int.natCast_nonneg _)])
private lemma invCoeffB_infRhs (ε : ℤˣ) (j : ℕ) {V R : ℕ → ℤ⟦X⟧}
    (hV : ∀ k, (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ V k)
    (hsum : ∀ k, HasSum (fun t : ℕ ↦ if k ≤ t then
      (-ε : ℤ⟦X⟧) ^ (t - k) * ((2 * t).choose (t - k) : ℤ⟦X⟧) * V t else 0) (R k)) :
    HasSum (fun k : ℕ ↦ if j ≤ k then
      (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) * R k else 0) (V j) :=
  ((macMahonInversion_series_int (sgn := (ε : ℤ)) hV fun k ↦ (hsum k).congr_fun fun t ↦ by
    by_cases h : k ≤ t <;> simp [h]).2 j).congr_fun fun k ↦ by by_cases h : j ≤ k <;> simp [h]

/-- Formal power series binomial inversion for $V_j^\pm(X)$. -/
theorem hasSum_choose_mul_vSeries (ε : ℤˣ) (k : ℕ) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * vSeries ε j else 0)
      (vProdSeries ε * falseThetaVSeries k) :=
  hasSum_choose_mul_series_aux ε k (X_pow_dvd_vSeries ε)
    (fun j n ↦ by simp only [coeff_vSeries, vCoeff_def]; exact abs_sum_unit_pow_le' ε _)
    (macMahonV ε · ·) (fun j q ↦ macMahonV 1 j ‖q‖)
    (fun q ↦ qPochhammerInf ((ε : ℝ) * q) q ^ 2 / qPochhammerInf q q ^ 2)
    (fun q ↦ -1 + (1 + q ^ k) * ∑' j : {j : ℕ // k ≤ j},
      (-1 : ℝ) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2))
    (fun _ hq j ↦ hasEvalAt_vSeries ε j hq)
    (fun _ hq j ↦ hasEvalAt_vSeries 1 j (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hq))
    (fun _ hq hrad ↦ (macMahonVTrunc_dom hq hrad).2) (fun _ hq ↦ hasEvalAt_vProdSeries ε hq)
    (fun _ hq ↦ ⟨summable_norm_falseThetaVSeries k hq, hasSum_falseThetaVSeries k hq⟩)
    (fun _ hq hrad ↦ hasSum_choose_mul_macMahonV ε k hq hrad)
/-- Formal power series binomial inversion for $W_j^\pm(X)$. -/
theorem hasSum_choose_mul_wSeries (ε : ℤˣ) (k : ℕ) :
    HasSum (fun j : ℕ ↦ if k ≤ j then
        (-ε : ℤ⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : ℤ⟦X⟧) * wSeries ε j else 0)
      (wProdSeries ε * falseThetaWSeries k) :=
  hasSum_choose_mul_series_aux ε k (X_pow_dvd_wSeries ε)
    (fun j n ↦ by simp only [coeff_wSeries, wCoeff_def]; exact abs_sum_unit_pow_le' ε _)
    (macMahonW ε · ·) (fun j q ↦ macMahonW 1 j ‖q‖)
    (fun q ↦ qPochhammerInf ((ε : ℝ) * q) (q ^ 2) ^ 2 / qPochhammerInf (q ^ 2) (q ^ 2) ^ 2)
    (fun q ↦ ∑' j : {j : ℕ // k ≤ j},
      (-1 : ℝ) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2))
    (fun _ hq j ↦ hasEvalAt_wSeries ε j hq)
    (fun _ hq j ↦ hasEvalAt_wSeries 1 j (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hq))
    (fun _ hq hrad ↦ (macMahonWTrunc_dom hq hrad).2) (fun _ hq ↦ hasEvalAt_wProdSeries ε hq)
    (fun _ hq ↦ ⟨summable_norm_falseThetaWSeries k hq, hasSum_falseThetaWSeries k hq⟩)
    (fun _ hq hrad ↦ hasSum_choose_mul_macMahonW ε k hq hrad)
/-- Formal Chebyshev–Catalan inverse (`HasSum`) for $V_j^\pm(X)$. -/
theorem hasSum_invCoeffB_mul_vRhs_series (ε : ℤˣ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) *
        (vProdSeries ε * falseThetaVSeries k) else 0) (vSeries ε j) :=
  invCoeffB_infRhs ε j (X_pow_dvd_vSeries ε) (hasSum_choose_mul_vSeries ε)
/-- Formal Chebyshev–Catalan inverse (`tsum`) for $V_j^\pm(X)$. -/
theorem vSeries_eq_tsum_invCoeffB (ε : ℤˣ) (j : ℕ) :
    vSeries ε j = ∑' k : ℕ, if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) *
      (vProdSeries ε * falseThetaVSeries k) else 0 :=
  (hasSum_invCoeffB_mul_vRhs_series ε j).tsum_eq.symm
/-- Formal Chebyshev–Catalan inverse (`HasSum`) for $W_j^\pm(X)$. -/
theorem hasSum_invCoeffB_mul_wRhs_series (ε : ℤˣ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) *
        (wProdSeries ε * falseThetaWSeries k) else 0) (wSeries ε j) :=
  invCoeffB_infRhs ε j (X_pow_dvd_wSeries ε) (hasSum_choose_mul_wSeries ε)
/-- Formal Chebyshev–Catalan inverse (`tsum`) for $W_j^\pm(X)$. -/
theorem wSeries_eq_tsum_invCoeffB (ε : ℤˣ) (j : ℕ) :
    wSeries ε j = ∑' k : ℕ, if j ≤ k then (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) *
      (wProdSeries ε * falseThetaWSeries k) else 0 :=
  (hasSum_invCoeffB_mul_wRhs_series ε j).tsum_eq.symm

/-- Formal power series identification $V_1^+(X) = \sum_{n=1}^\infty \sigma_1(n) X^n$. -/
theorem vSeries_one_one_eq_divisorSumSeries : vSeries 1 1 = TauCeti.divisorSumSeries 1 := by
  ext n; rw [coeff_vSeries, vCoeff_def, TauCeti.coeff_divisorSumSeries,
    ArithmeticFunction.sigma_apply]
  simp only [Units.val_one, one_pow, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, pow_one, Nat.cast_sum]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [vSupport_def, truncWeaklyIncFinset_def]
  · have hmem (p : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : p ∈ vSupport 1 n ↔
        (1 ≤ p.1 0 ∧ p.1 0 ≤ n) ∧ (1 ≤ p.2 0 ∧ p.2 0 ≤ n) ∧ p.1 0 * p.2 0 = n := by
      simp only [vSupport_def, Finset.mem_filter, Finset.mem_product, mem_truncWeaklyIncFinset,
        Fintype.mem_piFinset, Finset.mem_Icc, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      exact ⟨fun ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ ↦ ⟨h1 0, h2 0, h3⟩, fun ⟨h1, h2, h3⟩ ↦
        ⟨⟨⟨fun i ↦ Fin.eq_zero i ▸ h1, fun a b _ ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]⟩,
          fun i ↦ Fin.eq_zero i ▸ h2⟩, h3⟩⟩
    refine Finset.sum_nbij' (fun p ↦ p.2 0) (fun d ↦ (fun _ ↦ n / d, fun _ ↦ d))
      (fun p hp ↦ Nat.mem_divisors.mpr ⟨⟨p.1 0, by linarith [(hmem p).mp hp |>.2.2]⟩, hn0⟩)
      (fun d hd ↦ (hmem _).mpr <| by
        have hdn := (Nat.mem_divisors.mp hd).1; have hnpos := Nat.pos_of_ne_zero hn0
        have hdpos := Nat.pos_of_dvd_of_pos hdn hnpos
        exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hnpos hdn) hdpos, Nat.div_le_self n d⟩,
          ⟨hdpos, Nat.le_of_dvd hnpos hdn⟩, Nat.div_mul_cancel hdn⟩)
      (fun p hp ↦ Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i, ← ((hmem p).mp hp).2.2,
        Nat.mul_div_cancel _ ((hmem p).mp hp).2.1.1]) (funext fun i ↦ by rw [Fin.eq_zero i]))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-! ### Analytic inverse identities and concluding remarks across the open unit disk -/

section AnalyticDisk
variable {𝕜 : Type*} [NormedField 𝕜]

private lemma eq_tsum_invCoeffB_inf_pair (ε : ℤˣ) (j : ℕ) {P v : 𝕜} (hP0 : P ≠ 0) (fval : ℕ → 𝕜)
    (h : HasSum (fun k : ℕ ↦ if j ≤ k then
      (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * (P * fval k) else 0) v) :
    (v = P * ∑' k : ℕ, if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * fval k else 0) ∧
    (v = P * ∑' k : {k : ℕ // j ≤ k},
      (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) * fval k) := by
  have hnat : v = P * ∑' k : ℕ, if j ≤ k then
      (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * fval k else 0 := by
    rw [← h.tsum_eq, ← tsum_mul_left]; exact tsum_congr fun k ↦ by split_ifs <;> ring
  have hsum' : Summable fun k : ℕ ↦
      if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * fval k else 0 :=
    (h.summable.mul_left P⁻¹).congr fun k ↦ by split_ifs <;> [field_simp [hP0]; simp]
  exact ⟨hnat, hnat.trans <| congrArg (P * ·) (subtype_tsum_of_ite_hasSum hsum'.hasSum).symm⟩
private lemma double_tsum_of_falseTheta (ε : ℤˣ) (j : ℕ) {P Q v : 𝕜} (hQ : Q ≠ 0) {ft : ℕ → 𝕜}
    {num den : ℕ → ℕ → 𝕜} (hv : v = (P / Q) * ∑' k : {k : ℕ // j ≤ k},
      (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) * ft k)
    (hft : ∀ k : ℕ, Q * ∑' i : ℕ, num k i / den k i = ft k) :
    v = P * ∑' k : {k : ℕ // j ≤ k}, ∑' i : ℕ,
      (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) * num k i / den k i := by
  rw [hv, show (∑' k : {k : ℕ // j ≤ k}, (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) *
      ft k) = Q * ∑' k : {k : ℕ // j ≤ k}, ∑' i : ℕ,
      (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) * num k i / den k i by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [← hft (k : ℕ), ← mul_assoc, mul_comm _ Q, mul_assoc, ← tsum_mul_left]
    congr 1; exact tsum_congr fun i ↦ by ring, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hQ]
private lemma norm_unit_mul' (ε : ℤˣ) {q : 𝕜} (hq : ‖q‖ < 1) : ‖(ε : 𝕜) * q‖ < 1 := by
  rw [norm_mul, norm_unit_cast, one_mul]; exact hq

variable [CompleteSpace 𝕜]
private lemma hasSum_theorem4_analytic_aux (ε : ℤˣ) (j : ℕ) {q Pval vval : 𝕜} (hq : ‖q‖ < 1)
    {P V : ℤ⟦X⟧} {F : ℕ → ℤ⟦X⟧} {fval : ℕ → 𝕜} (hP : HasEvalAt P q Pval)
    (hF : ∀ k, HasEvalAt (F k) q (fval k))
    (hF_bdd : ∃ C ≥ (0 : ℝ), ∀ k : ℕ, (∑' n : ℕ, ‖((F k).coeff n : 𝕜) * q ^ n‖) ≤ C * ‖q‖ ^ k)
    (hV : HasEvalAt V q vval) (hformal : HasSum (fun k : ℕ ↦ if j ≤ k then
      (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) * (P * F k) else 0) V) :
    HasSum (fun k : ℕ ↦ if j ≤ k then
      (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) * (Pval * fval k) else 0) vval := by
  let f : ℕ → ℤ⟦X⟧ := fun k ↦ if j ≤ k then
    (ε : ℤ⟦X⟧) ^ (k - j) * (invCoeffB k j : ℤ⟦X⟧) * (P * F k) else 0
  have hprod : Summable fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : 𝕜) * q ^ p.2‖ := by
    obtain ⟨C, _, hC⟩ := hF_bdd
    have hf_sm (k : ℕ) : Summable fun n : ℕ ↦ ‖((f k).coeff n : 𝕜) * q ^ n‖ := by
      by_cases hjk : j ≤ k
      · simpa only [f, hjk, ↓reduceIte, ps_unit_pow_mul_nat'] using
          ((HasEvalAt.const ((ε : ℤ) ^ (k - j) * (invCoeffB k j : ℤ)) q).mul (hP.mul (hF k))).1
      · simp [f, hjk]
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hf_sm,
      ((summable_norm_invCoeffB_mul_pow j hq).mul_right ((∑' n, ‖(P.coeff n : 𝕜) * q ^ n‖) *
        C)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_⟩
    by_cases hjk : j ≤ k; swap
    · rw [show (∑' n : ℕ, ‖((f k).coeff n : 𝕜) * q ^ n‖) = 0 by simp [f, hjk]]; positivity
    have hle_term (n : ℕ) : ‖((f k).coeff n : 𝕜) * q ^ n‖ ≤ ‖(invCoeffB k j : 𝕜)‖ *
        ∑ ab ∈ Finset.antidiagonal n, ‖(P.coeff ab.1 : 𝕜) * q ^ ab.1‖ *
          ‖((F k).coeff ab.2 : 𝕜) * q ^ ab.2‖ := by
      simp only [f, hjk, ↓reduceIte, ps_unit_pow_mul_nat', PowerSeries.coeff_C_mul]
      rw [PowerSeries.coeff_mul]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sum, Finset.mul_sum,
        Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab hab ↦ ?_)
      rw [show q ^ n = q ^ ab.1 * q ^ ab.2 by rw [← pow_add, Finset.mem_antidiagonal.mp hab]]
      simp only [norm_mul, norm_pow, norm_unit_cast, one_pow, one_mul]; exact le_of_eq (by ring)
    exact ((((hf_sm k).tsum_le_tsum hle_term ((summable_sum_mul_antidiagonal_of_summable_norm'
      hP.1.norm hP.1 (hF k).1.norm (hF k).1).mul_left _)).trans_eq (by
      rw [tsum_mul_left, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm'
        hP.1.norm hP.1 (hF k).1.norm (hF k).1])).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hC k) (tsum_nonneg fun _ ↦ norm_nonneg _))
          (norm_nonneg _))).trans_eq (by rw [norm_mul, norm_pow]; ring)
  obtain ⟨_, _, hrow⟩ := hasSum_eval_intPowerSeries_of_hasSum hformal hprod
  rw [hV.tsum_eq] at hrow; refine hrow.congr_fun fun k ↦ ?_
  by_cases hjk : j ≤ k; swap; · simp [hjk]
  simp only [hjk, ↓reduceIte, ps_unit_pow_mul_nat', PowerSeries.coeff_C_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast]; simp_rw [mul_assoc]
  rw [tsum_mul_left, tsum_mul_left, (hP.mul (hF k)).tsum_eq]

/-- Analytic Chebyshev–Catalan inverse (`HasSum`) for $V_j^\pm(q)$ across $\lVert q \rVert < 1$. -/
theorem hasSum_invCoeffB_mul_falseThetaV (ε : ℤˣ) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) *
        ((TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) *
          (-1 + (1 + q ^ k) * ∑' l : {l : ℕ // k ≤ l}, (-1 : 𝕜) ^ ((l : ℕ) - k) *
            q ^ ((l : ℕ) * ((l : ℕ) + 1) / 2 - k * (k + 1) / 2))) else 0) (macMahonV ε j q) :=
  hasSum_theorem4_analytic_aux ε j hq (hasEvalAt_vProdSeries ε hq)
    (fun k ↦ ⟨summable_norm_falseThetaVSeries k hq, hasSum_falseThetaVSeries k hq⟩)
    (tsum_norm_falseThetaVSeries_le hq) (hasEvalAt_vSeries ε j hq)
    (hasSum_invCoeffB_mul_vRhs_series ε j)
/-- Analytic Chebyshev–Catalan inverse (`ℕ`-`tsum`) for $V_j^\pm(q)$, $\lVert q \rVert < 1$. -/
theorem macMahonV_eq_tsum_nat_invCoeffB (ε : ℤˣ) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonV ε j q =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) *
        ∑' k : ℕ, if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) *
          (-1 + (1 + q ^ k) * ∑' l : {l : ℕ // k ≤ l}, (-1 : 𝕜) ^ ((l : ℕ) - k) *
            q ^ ((l : ℕ) * ((l : ℕ) + 1) / 2 - k * (k + 1) / 2)) else 0 :=
  (eq_tsum_invCoeffB_inf_pair ε j (qPochhammerInf_div_sq_ne_zero hq (norm_unit_mul' ε hq)) _
    (hasSum_invCoeffB_mul_falseThetaV ε j hq)).1
/-- Analytic Chebyshev–Catalan inverse (subtype-`tsum`) for $V_j^\pm(q)$, $\lVert q \rVert < 1$. -/
theorem macMahonV_eq_tsum_invCoeffB (ε : ℤˣ) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonV ε j q =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 / TauCeti.qPochhammerInf q q ^ 2) *
        ∑' k : {k : ℕ // j ≤ k}, (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) *
          (-1 + (1 + q ^ (k : ℕ)) * ∑' l : {l : ℕ // (k : ℕ) ≤ l}, (-1 : 𝕜) ^ ((l : ℕ) - (k : ℕ)) *
            q ^ ((l : ℕ) * ((l : ℕ) + 1) / 2 - (k : ℕ) * ((k : ℕ) + 1) / 2)) :=
  (eq_tsum_invCoeffB_inf_pair ε j (qPochhammerInf_div_sq_ne_zero hq (norm_unit_mul' ε hq)) _
    (hasSum_invCoeffB_mul_falseThetaV ε j hq)).2
/-- Analytic Chebyshev–Catalan inverse (`HasSum`) for $W_j^\pm(q)$ across $\lVert q \rVert < 1$. -/
theorem hasSum_invCoeffB_mul_falseThetaW (ε : ℤˣ) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) *
        ((TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) *
          ∑' l : {l : ℕ // k ≤ l}, (-1 : 𝕜) ^ ((l : ℕ) - k) *
            q ^ ((l : ℕ) * ((l : ℕ) + 1) - k ^ 2)) else 0) (macMahonW ε j q) :=
  hasSum_theorem4_analytic_aux ε j hq (hasEvalAt_wProdSeries ε hq)
    (fun k ↦ ⟨summable_norm_falseThetaWSeries k hq, hasSum_falseThetaWSeries k hq⟩)
    (tsum_norm_falseThetaWSeries_le hq) (hasEvalAt_wSeries ε j hq)
    (hasSum_invCoeffB_mul_wRhs_series ε j)
/-- Analytic Chebyshev–Catalan inverse (`ℕ`-`tsum`) for $W_j^\pm(q)$, $\lVert q \rVert < 1$. -/
theorem macMahonW_eq_tsum_nat_invCoeffB (ε : ℤˣ) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonW ε j q =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) *
        ∑' k : ℕ, if j ≤ k then (ε : 𝕜) ^ (k - j) * (invCoeffB k j : 𝕜) *
          ∑' l : {l : ℕ // k ≤ l},
            (-1 : 𝕜) ^ ((l : ℕ) - k) * q ^ ((l : ℕ) * ((l : ℕ) + 1) - k ^ 2) else 0 :=
  (eq_tsum_invCoeffB_inf_pair ε j (qPochhammerInf_div_sq_ne_zero (norm_sq_lt_one' hq)
    (norm_unit_mul' ε hq)) _ (hasSum_invCoeffB_mul_falseThetaW ε j hq)).1
/-- Analytic Chebyshev–Catalan inverse (subtype-`tsum`) for $W_j^\pm(q)$, $\lVert q \rVert < 1$. -/
theorem macMahonW_eq_tsum_invCoeffB (ε : ℤˣ) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonW ε j q =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) *
        ∑' k : {k : ℕ // j ≤ k}, (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) *
          ∑' l : {l : ℕ // (k : ℕ) ≤ l},
            (-1 : 𝕜) ^ ((l : ℕ) - (k : ℕ)) * q ^ ((l : ℕ) * ((l : ℕ) + 1) - (k : ℕ) ^ 2) :=
  (eq_tsum_invCoeffB_inf_pair ε j (qPochhammerInf_div_sq_ne_zero (norm_sq_lt_one' hq)
    (norm_unit_mul' ε hq)) _ (hasSum_invCoeffB_mul_falseThetaW ε j hq)).2
/-- Double-sum $q$-Pochhammer expansion of $V_j^\pm(q)$ across $\lVert q \rVert < 1$. -/
theorem macMahonV_eq_tsum_double_invCoeffB (ε : ℤˣ) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonV ε j q = TauCeti.qPochhammerInf ((ε : 𝕜) * q) q ^ 2 *
      ∑' k : {k : ℕ // j ≤ k}, ∑' i : ℕ,
        (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) * q ^ (2 * i + (k : ℕ)) /
          (TauCeti.qPochhammer q q i * TauCeti.qPochhammer q q (i + (k : ℕ))) :=
  double_tsum_of_falseTheta ε j
    (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
    (macMahonV_eq_tsum_invCoeffB ε j hq) (qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV · hq)
/-- Double-sum $q$-Pochhammer expansion of $W_j^\pm(q)$ across $\lVert q \rVert < 1$. -/
theorem macMahonW_eq_tsum_double_invCoeffB (ε : ℤˣ) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonW ε j q = TauCeti.qPochhammerInf ((ε : 𝕜) * q) (q ^ 2) ^ 2 *
      ∑' k : {k : ℕ // j ≤ k}, ∑' i : ℕ,
        (ε : 𝕜) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : 𝕜) * q ^ (2 * i + (k : ℕ)) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) i *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (i + (k : ℕ))) :=
  double_tsum_of_falseTheta ε j (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_sq_lt_one' hq) (norm_sq_lt_one' hq))) (macMahonW_eq_tsum_invCoeffB ε j hq)
    (qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW · hq)
/-- Analytic evaluation $V_1^+(q) = \sum_{n=1}^\infty \sigma_1(n) q^n$ for $\lVert q \rVert < 1$. -/
theorem macMahonV_one_one_eq_divisorSumAt {q : 𝕜} (hq : ‖q‖ < 1) :
    macMahonV 1 1 q = TauCeti.divisorSumAt 1 q := by
  have h := (hasEvalAt_vSeries 1 1 hq).tsum_eq
  rw [vSeries_one_one_eq_divisorSumSeries] at h; rw [← h, TauCeti.divisorSumAt_def]
  exact tsum_congr fun n ↦ by simp [TauCeti.coeff_divisorSumSeries]
/-- Lambert series representation of $\sum_{n=1}^\infty \sigma_1(n) q^n$ (`ℕ`-indexed). -/
theorem tsum_nat_lambert_divisor_eq_divisorSumAt {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : 𝕜) * q ^ (k + 1) / (1 - q ^ (k + 1))) =
      TauCeti.divisorSumAt 1 q := by
  let F : ℕ × ℕ → 𝕜 := fun p ↦ ((p.1 + 1 : ℕ) : 𝕜) * q ^ ((p.1 + 1) * (p.2 + 1))
  have hqa' (a : ℕ) : ‖q‖ ^ (a + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero a)
  have hqa (a : ℕ) : ‖q ^ (a + 1)‖ < 1 := by rw [norm_pow]; exact hqa' a
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    have hrow (a b : ℕ) : ‖F (a, b)‖ =
        (‖((a + 1 : ℕ) : 𝕜)‖ * ‖q‖ ^ (a + 1)) * (‖q‖ ^ (a + 1)) ^ b := by
      simp only [F, norm_mul, norm_pow, mul_add, mul_one, pow_add, pow_mul]; ring
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun a ↦
      ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _) (hqa' a)).mul_left _).congr
        fun b ↦ (hrow a b).symm, ?_⟩
    have hgeom : Summable fun a : ℕ ↦ ((a + 1 : ℝ) * ‖q‖ ^ (a + 1)) * (1 - ‖q‖)⁻¹ :=
      (((summable_norm_mul_geometric_of_norm_lt_one (k := 1)
        (by rwa [Real.norm_of_nonneg (norm_nonneg q)])
        ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) Filter.atTop).congr (fun _ ↦ rfl)
          fun _ ↦ by simp)).comp_injective Nat.succ_injective).mul_right (1 - ‖q‖)⁻¹).congr
        fun a ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one, norm_mul, norm_pow,
          Nat.cast_add, Nat.cast_one, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1),
          Real.norm_of_nonneg (norm_nonneg q)]
    refine hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun a ↦ ?_
    simp_rw [hrow, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _) (hqa' a)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (by simpa using Nat.norm_cast_le (α := 𝕜) (a + 1)) (pow_nonneg (norm_nonneg q) _))
      (inv_anti₀ (sub_pos.mpr hq) (sub_le_sub_left
        (by simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ a + 1)) 1))
      (inv_nonneg.mpr (sub_pos.mpr (hqa' a)).le) (by positivity)
  have hleft : (∑' a : ℕ, ((a + 1 : ℕ) : 𝕜) * q ^ (a + 1) / (1 - q ^ (a + 1))) =
      ∑' a : ℕ, ∑' b : ℕ, F (a, b) := tsum_congr fun a ↦ by
    simp_rw [show ∀ b, F (a, b) = (((a + 1 : ℕ) : 𝕜) * q ^ (a + 1)) * (q ^ (a + 1)) ^ b from
      fun b ↦ by simp only [F, mul_add, mul_one, pow_add, pow_mul]; ring,
      tsum_mul_left, tsum_geometric_of_norm_lt_one (hqa a), div_eq_mul_inv]
  have hright : (∑' b : ℕ, ∑' a : ℕ, F (a, b)) = macMahonV 1 1 q := by
    let e : ℕ ≃ WeaklyIncPosTuple 1 := ⟨fun b ↦ ⟨fun _ ↦ b + 1, ⟨fun _ ↦ Nat.succ_pos b,
      monotone_const⟩⟩, fun f ↦ f.1 0 - 1, fun b ↦ Nat.add_sub_cancel b 1, fun f ↦ Subtype.ext <|
        funext fun i ↦ by dsimp only; rw [Fin.eq_zero i, Nat.sub_add_cancel (f.2.1 0)]⟩
    rw [macMahonV_def, ← e.tsum_eq]; refine tsum_congr fun b ↦ ?_
    set x : 𝕜 := q ^ (b + 1); have hg := summable_geometric_of_norm_lt_one (hqa b)
    have hgn := (summable_geometric_of_lt_one (norm_nonneg x) (hqa b)).congr
      fun n ↦ (norm_pow x n).symm
    simp only [e, Equiv.coe_fn_mk, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Units.val_one, Int.cast_one, one_mul]
    change (∑' a : ℕ, F (a, b)) = x / (1 - x) ^ 2
    rw [div_eq_mul_inv, sq, mul_inv, ← tsum_geometric_of_norm_lt_one (hqa b),
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm' hgn hg hgn hg, ← tsum_mul_left]
    refine tsum_congr fun a ↦ ?_
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [← pow_add, Finset.mem_antidiagonal.mp hp],
      Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    simp only [F, x, ← pow_mul]; rw [pow_succ']; ring
  rw [hleft, ← Summable.tsum_comm (f := fun a b ↦ F (a, b)) hF_norm.of_norm, hright,
    macMahonV_one_one_eq_divisorSumAt hq]
/-- Lambert series representation of $\sum_{n=1}^\infty \sigma_1(n) q^n$ (subtype-indexed). -/
theorem tsum_lambert_divisor_eq_divisorSumAt {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : {k : ℕ // 1 ≤ k}, ((k : ℕ) : 𝕜) * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) =
      TauCeti.divisorSumAt 1 q :=
  (Equiv.tsum_eq (⟨fun n ↦ ⟨n + 1, Nat.succ_pos n⟩, fun k ↦ (k : ℕ) - 1, fun n ↦ Nat.add_sub_cancel
    n 1, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩ : ℕ ≃ {k : ℕ // 1 ≤ k}) _).symm.trans
    (tsum_nat_lambert_divisor_eq_divisorSumAt hq)
/-- Double-sum identity for the sum-of-divisors Lambert series across $\lVert q \rVert < 1$. -/
theorem tsum_lambert_divisor_eq_double_sum {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : {k : ℕ // 1 ≤ k}, ((k : ℕ) : 𝕜) * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) =
      TauCeti.qPochhammerInf q q ^ 2 * ∑' k : {k : ℕ // 1 ≤ k}, ∑' i : ℕ,
        ((k : ℕ) : 𝕜) ^ 2 * q ^ (2 * i + (k : ℕ)) /
          (TauCeti.qPochhammer q q i * TauCeti.qPochhammer q q (i + (k : ℕ))) := by
  rw [tsum_lambert_divisor_eq_divisorSumAt hq, ← macMahonV_one_one_eq_divisorSumAt hq,
    macMahonV_eq_tsum_double_invCoeffB 1 1 hq]
  simp only [Units.val_one, Int.cast_one, one_mul, one_pow, invCoeffB_one_right, Nat.cast_pow]
end AnalyticDisk
end Papers.arxiv_2512_00978
