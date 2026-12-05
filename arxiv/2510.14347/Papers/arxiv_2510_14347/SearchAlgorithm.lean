module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14347.Search

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming

/-!
# Search Algorithm with Preprocessing, Polynomial-Time Corollary, and Search-to-Decision Reduction

Formalizes the concentration lemma (`lem:con_sea`), universal search-advice existence
(`lem:sea_adv`), Theorem 3.2 (`the:sea_alg`), the polynomial-time corollary, and Proposition 3.9
(`prop:s2d`, search-to-decision reduction) from Section 3.2 (`algo.tex:14-24, 570-641, 829-852`)
of Bogdanov, Chatterjee, Li, and Vasudevan, *Decoding Balanced Linear Codes With Preprocessing*
(`arXiv:2510.14347`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_14347.con_sea`: Hoeffding concentration (`algo.tex:570-600`, `lem:con_sea`).
* `Papers.arxiv_2510_14347.sea_adv_prob_of_gap`, `Papers.arxiv_2510_14347.sea_adv_prob`, and
  `Papers.arxiv_2510_14347.ceil_search_samples_le`: search advice existence probability and
  sample-count bound (`algo.tex:604-641`, `lem:sea_adv`).
* `Papers.arxiv_2510_14347.sea_alg`: Theorem 3.2 (`algo.tex:14-18, 829-831`, `the:sea_alg`) for
  all `0 < n`, `0 < m`, and `1/m ≤ β, η < 1/8`.
* `Papers.arxiv_2510_14347.polynomial_time_search_corollary`: polynomial-time specialization
  (`algo.tex:22-24`).
* `Papers.arxiv_2510_14347.punctureCol`, `Papers.arxiv_2510_14347.punctureVec`,
  `Papers.arxiv_2510_14347.searchToDecisionAlgo`, and
  `Papers.arxiv_2510_14347.search_to_decision`: search-to-decision reduction (`algo.tex:836-852`,
  `prop:s2d`).
* `Papers.arxiv_2510_14347.exists_nontrivial_bncp_search_witness`: non-degenerate `BNCP`
  search witness (`m = 16, n = 1, β = 1/9, η = 1/16`).

## Source correspondence

* `algo.tex:14-24` — `the:sea_alg` (`sea_alg`) and polynomial-time corollary
  (`polynomial_time_search_corollary`).
* `algo.tex:570-641, 829-831` — `lem:con_sea` (`con_sea`), `lem:sea_adv` (`sea_adv_prob`), proof of
  `the:sea_alg`.
* `algo.tex:836-852` — `prop:s2d` (`search_to_decision`).
-/

public section

namespace Papers.arxiv_2510_14347

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Matrix TauCeti

local instance instFactNatPrimeTwoSearchAlg : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zMod2_eq_zero_or_one_alg : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
  decide

/-! ### Concentration Lemma `lem:con_sea` (`algo.tex:570-600`) -/

private lemma hasSubgaussianMGF_negOnePow_sub {m N : ℕ} (μ0 : Measure (Fin m → ZMod 2))
    [IsProbabilityMeasure μ0] (w : Fin m → ZMod 2) (k : Fin N) :
    HasSubgaussianMGF
      (fun H : Fin N → Fin m → ZMod 2 ↦
        (-1 : ℝ) ^ (bitInner (H k) w).val - fourierCoeff μ0 w)
      1 (Measure.pi fun _ : Fin N ↦ μ0) := by
  let μ := Measure.pi fun _ : Fin N ↦ μ0
  have hmeas : Measurable (fun H : Fin N → Fin m → ZMod 2 ↦ (-1 : ℝ) ^ (bitInner (H k) w).val) :=
    (measurable_of_countable fun h : Fin m → ZMod 2 ↦ (-1 : ℝ) ^ (bitInner h w).val).comp
      (measurable_pi_apply k)
  have h := hasSubgaussianMGF_of_mem_Icc (μ := μ)
    (X := fun H ↦ (-1 : ℝ) ^ (bitInner (H k) w).val) (a := -1) (b := 1) hmeas.aemeasurable
    (ae_of_all _ fun H ↦ by
      rcases zMod2_eq_zero_or_one_alg (bitInner (H k) w) with h | h <;> simp [h])
  have hnorm : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by ext; norm_num
  have hmean : ∫ H, (-1 : ℝ) ^ (bitInner (H k) w).val ∂μ = fourierCoeff μ0 w := by
    have hlaw := (measurePreserving_eval (fun _ : Fin N ↦ μ0) k).map_eq
    conv_rhs =>
      rw [fourierCoeff_def, ← hlaw, integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
  rwa [hnorm, hmean] at h

private lemma con_sea_scaled {m n ℓ N : ℕ} (hm : 0 < m) (_hℓ : Even ℓ)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) (w₁ w₂ : Fin m → ZMod 2)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hgap : fourierCoeff (distDC C ℓ) w₁ - fourierCoeff (distDC C ℓ) w₂ > δ)
    (hN : (N : ℝ) ≥ 8 * c * (m : ℝ) / δ ^ 2) :
    (Measure.pi (fun _ : Fin N ↦ distDC C ℓ)).real
      {H : Fin N → Fin m → ZMod 2 |
        ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₂).val <
          ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₁).val} >
      1 - 2 * Real.exp (-c * (m : ℝ)) := by
  classical
  let μ0 : Measure (Fin m → ZMod 2) := distDC C ℓ
  let μ : Measure (Fin N → Fin m → ZMod 2) := Measure.pi (fun _ : Fin N ↦ μ0)
  let gap := fourierCoeff μ0 w₁ - fourierCoeff μ0 w₂
  have hgap_pos : 0 < gap := hδ.trans hgap
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  let eps := (gap / 2) * (N : ℝ)
  have heps_pos : 0 < eps := by positivity
  let X₁ : Fin N → (Fin N → Fin m → ZMod 2) → ℝ :=
    fun k H ↦ fourierCoeff μ0 w₁ - (-1 : ℝ) ^ (bitInner (H k) w₁).val
  let X₂ : Fin N → (Fin N → Fin m → ZMod 2) → ℝ :=
    fun k H ↦ (-1 : ℝ) ^ (bitInner (H k) w₂).val - fourierCoeff μ0 w₂
  have hindep := iIndepFun_pi (μ := fun _ : Fin N ↦ μ0) (fun _ ↦ measurable_id.aemeasurable)
  have hsub₁ : ∀ k : Fin N, HasSubgaussianMGF (X₁ k) 1 μ := fun k ↦ by
    convert (hasSubgaussianMGF_negOnePow_sub μ0 w₁ k).neg using 1; ext H; simp [X₁, neg_sub]
  have htail₁ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hindep.comp (fun _ h ↦ fourierCoeff μ0 w₁ - (-1 : ℝ) ^ (bitInner h w₁).val)
      (fun _ ↦ measurable_of_countable _)) (s := Finset.univ)
    (fun k _ ↦ hsub₁ k) heps_pos.le
  have htail₂ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hindep.comp (fun _ h ↦ (-1 : ℝ) ^ (bitInner h w₂).val - fourierCoeff μ0 w₂)
      (fun _ ↦ measurable_of_countable _)) (s := Finset.univ)
    (fun k _ ↦ by simpa [Function.comp_def] using hasSubgaussianMGF_negOnePow_sub μ0 w₂ k)
    heps_pos.le
  have hrate : -eps ^ 2 / (2 * ↑(∑ _k : Fin N, (1 : ℝ≥0))) = -gap ^ 2 * (N : ℝ) / 8 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast]
    dsimp [eps]; field_simp [hN_pos.ne']; ring
  rw [hrate] at htail₁ htail₂
  change μ.real {H | eps ≤ ∑ k : Fin N, X₁ k H} ≤ Real.exp (-gap ^ 2 * (N : ℝ) / 8) at htail₁
  change μ.real {H | eps ≤ ∑ k : Fin N, X₂ k H} ≤ Real.exp (-gap ^ 2 * (N : ℝ) / 8) at htail₂
  have hbad_sub :
      {H : Fin N → Fin m → ZMod 2 | ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₁).val ≤
          ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₂).val} ⊆
      {H | eps ≤ ∑ k : Fin N, X₁ k H} ∪ {H | eps ≤ ∑ k : Fin N, X₂ k H} := by
    intro H hH; change ∑ k, _ ≤ ∑ k, _ at hH; by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [Set.mem_ofPred_eq, not_le] at hnot
    have h1 := hnot.1; have h2 := hnot.2
    simp only [X₁, X₂, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1 h2
    dsimp [eps, gap] at h1 h2; linarith
  have hexp_lt : Real.exp (-gap ^ 2 * (N : ℝ) / 8) < Real.exp (-c * (m : ℝ)) := by
    apply Real.exp_lt_exp.mpr
    have hmul := mul_lt_mul_of_pos_right (by nlinarith : δ ^ 2 < gap ^ 2) hN_pos
    have h8cm : 8 * c * (m : ℝ) ≤ δ ^ 2 * (N : ℝ) := by
      rw [mul_comm (δ ^ 2)]; exact (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp hN
    linarith
  have hbad_lt : μ.real {H : Fin N → Fin m → ZMod 2 |
        ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₁).val ≤
          ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₂).val} <
      2 * Real.exp (-c * (m : ℝ)) :=
    calc μ.real _ ≤ μ.real ({H | eps ≤ ∑ k : Fin N, X₁ k H} ∪ {H | eps ≤ ∑ k : Fin N, X₂ k H}) :=
          measureReal_mono hbad_sub (measure_ne_top μ _)
      _ ≤ μ.real {H | eps ≤ ∑ k : Fin N, X₁ k H} + μ.real {H | eps ≤ ∑ k : Fin N, X₂ k H} :=
          measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-gap ^ 2 * (N : ℝ) / 8) := by linarith
      _ < 2 * Real.exp (-c * (m : ℝ)) := by linarith
  have hcompl_eq :
      {H : Fin N → Fin m → ZMod 2 | ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₂).val <
          ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₁).val}ᶜ =
      {H : Fin N → Fin m → ZMod 2 | ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₁).val ≤
          ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₂).val} := by ext H; simp [not_lt]
  have hsum1 := measureReal_add_measureReal_compl (μ := μ) ((Set.toFinite _).measurableSet :
    MeasurableSet {H : Fin N → Fin m → ZMod 2 |
      ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₂).val <
        ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₁).val})
  rw [probReal_univ, hcompl_eq] at hsum1; linarith

/-- Concentration of empirical Fourier correlations (`lem:con_sea`, `algo.tex:570-600`):
if `D̂_C(w₁) - D̂_C(w₂) > δ > 0` and `N ≥ 8m / δ^2`, then over `H ~ D_C^⊗N`,
`∑ k (-1)^⟨H k, w₁⟩ > ∑ k (-1)^⟨H k, w₂⟩` with probability strictly greater than
`1 - 2 * exp(-m)`. -/
theorem con_sea {m n ℓ N : ℕ} (hm : 0 < m) (hℓ : Even ℓ)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) (w₁ w₂ : Fin m → ZMod 2)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : fourierCoeff (distDC C ℓ) w₁ - fourierCoeff (distDC C ℓ) w₂ > δ)
    (hN : (N : ℝ) ≥ 8 * (m : ℝ) / δ ^ 2) :
    (Measure.pi (fun _ : Fin N ↦ distDC C ℓ)).real
      {H : Fin N → Fin m → ZMod 2 |
        ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₂).val <
          ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w₁).val} >
      1 - 2 * Real.exp (-(m : ℝ)) := by
  simpa using con_sea_scaled hm hℓ C w₁ w₂ one_pos hδ hgap (by simpa using hN)

/-! ### `lem:sea_adv`, `the:sea_alg`, and Polynomial-Time Corollary (`algo.tex:14-24, 604-641`) -/

private lemma two_mul_pow_mul_exp_neg_lt {m : ℕ} (hm : 0 < m) :
    (2 : ℝ) ^ m * Real.exp (-(m : ℝ)) < (2 : ℝ) ^ (-0.4 * (m : ℝ)) := by
  have he5 : (2 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ 5 :=
    calc (2 : ℝ) ^ (7 : ℕ) < (2.7 : ℝ) ^ 5 := by norm_num
      _ < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
  have hbase : 2 * Real.exp (-1) < (2 : ℝ) ^ (-0.4 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
    have hr : ((2 : ℝ) ^ (-0.4 : ℝ)) ^ 5 = (2 : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]; norm_num
    rw [mul_pow, Real.exp_neg, inv_pow, hr, Real.rpow_neg two_pos.le, Real.rpow_two]
    exact (mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) he5) (by positivity)).trans_eq
      (by norm_num)
  have hlhs : (2 : ℝ) ^ m * Real.exp (-(m : ℝ)) = (2 * Real.exp (-1)) ^ m := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hrhs : (2 : ℝ) ^ (-0.4 * (m : ℝ)) = ((2 : ℝ) ^ (-0.4 : ℝ)) ^ m := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le, mul_comm]
  rw [hlhs, hrhs]; exact pow_lt_pow_left₀ hbase (by positivity) hm.ne'

private lemma sea_adv_union_bound {m n ℓ : ℕ} (hm : 0 < m) {β η : ℝ}
    (hβ : β < 1 / 6) (hη0 : 0 ≤ η) (hη : η < 1 / 6)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {N : ℕ} (hN_ge : (N : ℝ) ≥ 8 * c * (m : ℝ) / δ ^ 2)
    (hpos : ∀ w e : Fin m → ZMod 2, ∀ x : Fin n → ZMod 2,
      w = C *ᵥ x + e → (hammingNorm e : ℝ) ≤ η * (m : ℝ) → ∀ i : Fin m, e i = 0 →
        fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) > δ)
    (hneg : ∀ w e : Fin m → ZMod 2, ∀ x : Fin n → ZMod 2,
      w = C *ᵥ x + e → (hammingNorm e : ℝ) ≤ η * (m : ℝ) → ∀ i : Fin m, e i = 1 →
        fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) < -δ) :
    (Measure.pi (fun _ : Fin N ↦ distDC C ℓ)).real
      {H : Fin N → Fin m → ZMod 2 |
        ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            searchSolve C N H w = x}ᶜ <
      ((2 : ℝ) ^ m * (m : ℝ)) * (2 * Real.exp (-c * (m : ℝ))) := by
  classical
  let μ : Measure (Fin N → Fin m → ZMod 2) := Measure.pi (fun _ : Fin N ↦ distDC C ℓ)
  let S_w : Finset (Fin m → ZMod 2) := Finset.univ.filter (IsEtaClose η (codeOfMatrix C))
  have h0_mem : (0 : Fin m → ZMod 2) ∈ S_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [isEtaClose_iff_exists]; exact ⟨0, (codeOfMatrix C).zero_mem, by
      simp [mul_nonneg hη0 (Nat.cast_nonneg m)]⟩⟩
  let x_of : (Fin m → ZMod 2) → (Fin n → ZMod 2) := fun w ↦
    if h : IsEtaClose η (codeOfMatrix C) w then
      Classical.choose (existsUnique_close_message hm hβ hη hFR hbal h).exists
    else 0
  have hx_of_spec : ∀ w, IsEtaClose η (codeOfMatrix C) w →
      (hammingNorm (C *ᵥ x_of w + w) : ℝ) ≤ η * (m : ℝ) := fun w hw ↦ by
    have : x_of w = Classical.choose (existsUnique_close_message hm hβ hη hFR hbal hw).exists := by
      dsimp only [x_of]; split_ifs; rfl
    rw [this]; exact Classical.choose_spec (existsUnique_close_message hm hβ hη hFR hbal hw).exists
  let e_of : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun w ↦ C *ᵥ x_of w + w
  have hw_eq : ∀ w, w = C *ᵥ x_of w + e_of w := fun w ↦ by
    ext j; simp only [e_of, Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  let E : (Fin m → ZMod 2) × Fin m → Set (Fin N → Fin m → ZMod 2) := fun p ↦
    {H : Fin N → Fin m → ZMod 2 | searchErrorEst N H p.1 p.2 ≠ e_of p.1 p.2}
  have hcompl_lt : ∀ {u₁ u₂ : Fin m → ZMod 2} {p : (Fin m → ZMod 2) × Fin m},
      fourierCoeff (distDC C ℓ) u₁ - fourierCoeff (distDC C ℓ) u₂ > δ →
      (E p ⊆ {H : Fin N → Fin m → ZMod 2 |
        ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) u₂).val <
          ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) u₁).val}ᶜ) →
      μ.real (E p) < 2 * Real.exp (-c * (m : ℝ)) := by
    intro u₁ u₂ p hgap hsub
    have hcon := con_sea_scaled hm hℓ C u₁ u₂ hc hδ hgap hN_ge
    have hsum1 := measureReal_add_measureReal_compl (μ := μ) ((Set.toFinite _).measurableSet :
      MeasurableSet {H : Fin N → Fin m → ZMod 2 |
        ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) u₂).val <
          ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) u₁).val})
    rw [probReal_univ] at hsum1
    exact lt_of_le_of_lt (measureReal_mono hsub (measure_ne_top μ _)) (by linarith)
  have hE_lt : ∀ p ∈ S_w ×ˢ (Finset.univ : Finset (Fin m)),
      μ.real (E p) < 2 * Real.exp (-c * (m : ℝ)) := by
    rintro ⟨w, i⟩ hp
    have hw := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have he_norm := hx_of_spec w hw
    rcases zMod2_eq_zero_or_one_alg (e_of w i) with hi | hi
    · refine hcompl_lt (hpos w (e_of w) (x_of w) (hw_eq w) he_norm i hi) fun H hH ↦ ?_
      change searchErrorEst N H w i ≠ e_of w i at hH
      change ¬ (∑ k, (-1 : ℝ) ^ (bitInner (H k) (flipBit w i)).val <
        ∑ k, (-1 : ℝ) ^ (bitInner (H k) w).val)
      rw [← searchErrorEst_eq_zero_iff]; exact hi ▸ hH
    · refine hcompl_lt (u₁ := flipBit w i) (u₂ := w)
        (by linarith [hneg w (e_of w) (x_of w) (hw_eq w) he_norm i hi]) fun H hH ↦ ?_
      change searchErrorEst N H w i ≠ e_of w i at hH
      change ¬ (∑ k, (-1 : ℝ) ^ (bitInner (H k) w).val <
        ∑ k, (-1 : ℝ) ^ (bitInner (H k) (flipBit w i)).val)
      intro hlt; exact hH (by rw [hi]; exact searchErrorEst_apply_of_le hlt.le)
  have hbad_sub :
      {H : Fin N → Fin m → ZMod 2 | ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            searchSolve C N H w = x}ᶜ ⊆
      ⋃ p ∈ S_w ×ˢ (Finset.univ : Finset (Fin m)), E p := by
    intro H hH
    change ¬ (∀ w, IsEtaClose η (codeOfMatrix C) w → ∀ x, _ → searchSolve C N H w = x) at hH
    push Not at hH; obtain ⟨w, hw, x, hx, hneq⟩ := hH
    have hx_eq := (existsUnique_close_message hm hβ hη hFR hbal hw).unique (hx_of_spec w hw) hx
    have he_eq : searchErrorEst N H w ≠ e_of w := fun heq ↦
      hneq (searchSolve_spec hFR heq (by rw [← hx_eq]; exact (hw_eq w).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he_eq
    exact Set.mem_biUnion (x := (w, i))
      (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, Finset.mem_univ _⟩)
      hi
  have hcard_le : ((S_w ×ˢ (Finset.univ : Finset (Fin m))).card : ℝ) ≤
      (2 : ℝ) ^ m * (m : ℝ) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hSw : (S_w.card : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [ZMod.card, Fintype.card_fin])
    push_cast; exact mul_le_mul_of_nonneg_right hSw (Nat.cast_nonneg m)
  have hunion_le : μ.real (⋃ p ∈ S_w ×ˢ (Finset.univ : Finset (Fin m)), E p) ≤
      ∑ p ∈ S_w ×ˢ (Finset.univ : Finset (Fin m)), μ.real (E p) := by
    simp only [measureReal_def]; rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      (measure_biUnion_finset_le _ _)
  calc μ.real _
      ≤ μ.real (⋃ p ∈ S_w ×ˢ (Finset.univ : Finset (Fin m)), E p) :=
        measureReal_mono hbad_sub (measure_ne_top μ _)
    _ ≤ ∑ p ∈ S_w ×ˢ (Finset.univ : Finset (Fin m)), μ.real (E p) := hunion_le
    _ < ∑ _p ∈ S_w ×ˢ (Finset.univ : Finset (Fin m)), 2 * Real.exp (-c * (m : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty
          ⟨(0, ⟨0, hm⟩), Finset.mem_product.mpr ⟨h0_mem, Finset.mem_univ _⟩⟩ hE_lt
    _ = ((S_w ×ˢ (Finset.univ : Finset (Fin m))).card : ℝ) * (2 * Real.exp (-c * (m : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ m * (m : ℝ)) * (2 * Real.exp (-c * (m : ℝ))) := by gcongr

/-- Abstract advice-existence probability (`lem:sea_adv`): given any `δ > 0` separating the
Fourier correlations for `e_i = 0` vs `e_i = 1`, `N = ⌈8m / δ^2⌉` samples from `D_C` yield good
search advice for all `η`-close words with probability `> 1 - m * 2^(-0.4 m + 1)`. -/
theorem sea_adv_prob_of_gap {m n ℓ : ℕ} (hm : 0 < m) {β η : ℝ}
    (hβ : β < 1 / 6) (hη0 : 0 ≤ η) (hη : η < 1 / 6)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C)) (hℓ : Even ℓ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ w e : Fin m → ZMod 2, ∀ x : Fin n → ZMod 2,
      w = C *ᵥ x + e → (hammingNorm e : ℝ) ≤ η * (m : ℝ) → ∀ i : Fin m, e i = 0 →
        fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) > δ)
    (hneg : ∀ w e : Fin m → ZMod 2, ∀ x : Fin n → ZMod 2,
      w = C *ᵥ x + e → (hammingNorm e : ℝ) ≤ η * (m : ℝ) → ∀ i : Fin m, e i = 1 →
        fourierCoeff (distDC C ℓ) w - fourierCoeff (distDC C ℓ) (flipBit w i) < -δ) :
    let N := Nat.ceil (8 * (m : ℝ) / δ ^ 2)
    (Measure.pi (fun _ : Fin N ↦ distDC C ℓ)).real
      {H : Fin N → Fin m → ZMod 2 |
        ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            searchSolve C N H w = x} >
      1 - (m : ℝ) * (2 : ℝ) ^ (-0.4 * (m : ℝ) + 1) := by
  classical
  intro N
  let μ : Measure (Fin N → Fin m → ZMod 2) := Measure.pi (fun _ : Fin N ↦ distDC C ℓ)
  have hbad := sea_adv_union_bound hm hβ hη0 hη hFR hbal hℓ (c := 1) one_pos hδ
    (N := N) (by simpa using (Nat.le_ceil (8 * (m : ℝ) / δ ^ 2))) hpos hneg
  have heq : (2 : ℝ) * (2 : ℝ) ^ (-0.4 * (m : ℝ)) = (2 : ℝ) ^ (-0.4 * (m : ℝ) + 1) := by
    rw [add_comm, Real.rpow_add two_pos, Real.rpow_one]
  have hbad_lt :
      μ.real {H : Fin N → Fin m → ZMod 2 | ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            searchSolve C N H w = x}ᶜ < (m : ℝ) * (2 : ℝ) ^ (-0.4 * (m : ℝ) + 1) :=
    calc μ.real _
        < ((2 : ℝ) ^ m * (m : ℝ)) * (2 * Real.exp (-1 * (m : ℝ))) := hbad
      _ = (m : ℝ) * 2 * ((2 : ℝ) ^ m * Real.exp (-(m : ℝ))) := by
          rw [show -1 * (m : ℝ) = -(m : ℝ) by ring]; ring
      _ < (m : ℝ) * 2 * (2 : ℝ) ^ (-0.4 * (m : ℝ)) := by
          have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          gcongr; exact two_mul_pow_mul_exp_neg_lt hm
      _ = (m : ℝ) * (2 : ℝ) ^ (-0.4 * (m : ℝ) + 1) := by rw [mul_assoc, heq]
  have hsum1 := measureReal_add_measureReal_compl (μ := μ) ((Set.toFinite _).measurableSet :
    MeasurableSet {H : Fin N → Fin m → ZMod 2 |
      ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
        ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
          searchSolve C N H w = x})
  rw [probReal_univ] at hsum1; linarith

/-- `lem:sea_adv` (`algo.tex:604-641`): under the repaired tail-dominance condition for
`ℓ = ellSea n β η`, with `N = ⌈8m / ((ℓ/m) * (1 - 4η)^ℓ)^2⌉`, sampling `H ~ D_C^⊗N` yields
universal search advice with probability `> 1 - m * 2^(-0.4 m + 1)`. -/
theorem sea_adv_prob {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    (hbal : IsBalancedCode β (codeOfMatrix C))
    (htail : (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ ellSea n β η ≤
      ((ellSea n β η : ℝ) / (2 * (m : ℝ))) * (1 - 4 * η) ^ ellSea n β η) :
    let ℓ := ellSea n β η
    let δ := ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ
    let N := Nat.ceil (8 * (m : ℝ) / δ ^ 2)
    (Measure.pi (fun _ : Fin N ↦ distDC C ℓ)).real
      {H : Fin N → Fin m → ZMod 2 |
        ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            searchSolve C N H w = x} >
      1 - (m : ℝ) * (2 : ℝ) ^ (-0.4 * (m : ℝ) + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hα_pos : 0 < β + 2 * η := by linarith [one_div_pos.mpr hm0]
  have hℓ_even := even_ellSea n β η
  have hℓ_pos : 2 ≤ ellSea n β η := two_le_ellSea hn hα_pos (by linarith)
  have h1m4 : 0 < 1 - 4 * η := by linarith
  have hδ_pos : 0 < ((ellSea n β η : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ellSea n β η := by
    have : 0 < (ellSea n β η : ℝ) := by exact_mod_cast (by omega : 0 < ellSea n β η)
    positivity
  exact sea_adv_prob_of_gap hm (by linarith) (le_trans (one_div_nonneg.mpr hm0.le) h1mη)
    (by linarith) hFR hbal hℓ_even hδ_pos
    (fun _ _ _ hw he _ hei ↦
      bound_exp_sea_pos hm h1mβ hβ8 h1mη hη8 hFR hbal hℓ_even hℓ_pos hw he hei htail)
    (fun _ _ _ hw he _ hei ↦
      bound_exp_sea_neg hm h1mβ hβ8 h1mη hη8 hFR hbal hℓ_even hℓ_pos hw he hei htail)

/-- Explicit sample-count bound for `lem:sea_adv` (`algo.tex:608`):
`N ≤ (2 m^3 log₂²(1/α) / n^2) * (1 - 4η)^{-4(n / log₂(1/α) + 1)} + 1`. -/
lemma ceil_search_samples_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {β η : ℝ}
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8) (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8) :
    let α := β + 2 * η
    let ℓ := ellSea n β η
    let δ := ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ
    (Nat.ceil (8 * (m : ℝ) / δ ^ 2) : ℝ) ≤
      2 * (m : ℝ) ^ 3 * (Real.logb 2 (1 / α)) ^ 2 / (n : ℝ) ^ 2 *
        (1 - 4 * η) ^ (-4 * ((n : ℝ) / Real.logb 2 (1 / α) + 1)) + 1 := by
  intro α ℓ δ
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := by dsimp [α]; linarith [one_div_pos.mpr hm0]
  have hα_lt1 : α < 1 := by dsimp [α]; linarith
  have hlog2_pos := Real.logb_pos one_lt_two ((one_lt_div hα_pos).mpr hα_lt1)
  have h1m4_pos : 0 < 1 - 4 * η := by linarith
  have h1m4_lt : 1 - 4 * η < 1 := by linarith [lt_of_lt_of_le (one_div_pos.mpr hm0) h1mη]
  have hℓ_pos : 2 ≤ ℓ := two_le_ellSea hn hα_pos hα_lt1
  have hδ_pos : 0 < δ := by
    have : 0 < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    dsimp [δ]; positivity
  have hceil : (Nat.ceil (8 * (m : ℝ) / δ ^ 2) : ℝ) ≤ 8 * (m : ℝ) / δ ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hℓ_lb : 2 * (n : ℝ) / Real.logb 2 (1 / α) ≤ (ℓ : ℝ) :=
    calc 2 * (n : ℝ) / Real.logb 2 (1 / α) = 2 * ((n : ℝ) / Real.logb 2 (1 / α)) := by ring
      _ ≤ 2 * (Nat.ceil ((n : ℝ) / Real.logb 2 (1 / α)) : ℝ) := by gcongr; exact Nat.le_ceil _
      _ = (ℓ : ℝ) := by dsimp only [ℓ, α]; rw [ellSea_def]; push_cast; ring
  have hℓ_ub : (ℓ : ℝ) ≤ 2 * ((n : ℝ) / Real.logb 2 (1 / α) + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / Real.logb 2 (1 / α))).le
    dsimp only [ℓ, α] at h1 ⊢; rw [ellSea_def]; push_cast; linarith
  have h8_div : 8 * (m : ℝ) ^ 3 / (ℓ : ℝ) ^ 2 ≤
      2 * (m : ℝ) ^ 3 * (Real.logb 2 (1 / α)) ^ 2 / (n : ℝ) ^ 2 :=
    calc 8 * (m : ℝ) ^ 3 / (ℓ : ℝ) ^ 2
        ≤ 8 * (m : ℝ) ^ 3 / (2 * (n : ℝ) / Real.logb 2 (1 / α)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hℓ_lb 2)
      _ = 2 * (m : ℝ) ^ 3 * (Real.logb 2 (1 / α)) ^ 2 / (n : ℝ) ^ 2 := by
          field_simp [hn0.ne', hlog2_pos.ne']; ring
  have hexp_le : ((1 - 4 * η) ^ ℓ)⁻¹ ^ 2 ≤
      (1 - 4 * η) ^ (-4 * ((n : ℝ) / Real.logb 2 (1 / α) + 1)) := by
    rw [inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_neg h1m4_pos.le]
    exact Real.rpow_le_rpow_of_exponent_ge h1m4_pos h1m4_lt.le (by push_cast; linarith)
  have hmain : 8 * (m : ℝ) / δ ^ 2 ≤
      2 * (m : ℝ) ^ 3 * (Real.logb 2 (1 / α)) ^ 2 / (n : ℝ) ^ 2 *
        (1 - 4 * η) ^ (-4 * ((n : ℝ) / Real.logb 2 (1 / α) + 1)) := by
    rw [show 8 * (m : ℝ) / δ ^ 2 =
        (8 * (m : ℝ) ^ 3 / (ℓ : ℝ) ^ 2) * ((1 - 4 * η) ^ ℓ)⁻¹ ^ 2 by
      dsimp [δ]; field_simp [hm0.ne', h1m4_pos.ne']]
    exact mul_le_mul h8_div hexp_le (by positivity) (by positivity)
  linarith

private lemma m_mul_two_pow_lt_one {m : ℕ} (hm : 12 ≤ m) :
    (m : ℝ) * (2 : ℝ) ^ (-0.4 * (m : ℝ) + 1) < 1 := by
  have hpow5 : (2 * (m : ℝ)) ^ 5 < 2 ^ (2 * m) := by
    have hnat : ∀ t : ℕ, 12 ≤ t → (2 * t) ^ 5 < 2 ^ (2 * t) := fun t ht ↦ by
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ t ht ih =>
        have h12 : 12 ^ 5 * (2 * (t + 1)) ^ 5 < 12 ^ 5 * (4 * (2 * t) ^ 5) :=
          calc 12 ^ 5 * (2 * (t + 1)) ^ 5 = (2 * (12 * (t + 1))) ^ 5 := by ring
            _ ≤ (2 * (13 * t)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
            _ = 26 ^ 5 * t ^ 5 := by ring
            _ < 4 * 24 ^ 5 * t ^ 5 := by nlinarith [Nat.pow_pos (by omega : 0 < t) (n := 5)]
            _ = 12 ^ 5 * (4 * (2 * t) ^ 5) := by ring
        calc (2 * (t + 1)) ^ 5 < 4 * (2 * t) ^ 5 := Nat.lt_of_mul_lt_mul_left h12
          _ < 4 * 2 ^ (2 * t) := by omega
          _ = 2 ^ (2 * (t + 1)) := by rw [mul_add, pow_add]; ring
    exact_mod_cast hnat m hm
  have hpow_r : (2 * (m : ℝ)) < (2 : ℝ) ^ (0.4 * (m : ℝ)) := by
    refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
    rwa [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
      show (0.4 : ℝ) * (m : ℝ) * (5 : ℕ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have heq : (m : ℝ) * (2 : ℝ) ^ (-0.4 * (m : ℝ) + 1) =
      (2 * (m : ℝ)) / (2 : ℝ) ^ (0.4 * (m : ℝ)) := by
    rw [add_comm (-0.4 * (m : ℝ)) 1, Real.rpow_add two_pos, Real.rpow_one,
      show -0.4 * (m : ℝ) = -(0.4 * (m : ℝ)) by ring, Real.rpow_neg two_pos.le, div_eq_mul_inv]
    ring
  rw [heq, div_lt_one (by positivity)]; exact hpow_r

private lemma two_m_two_pow_exp_neg_two_lt_one {m : ℕ} (hm : 0 < m) :
    ((2 : ℝ) ^ m * (m : ℝ)) * (2 * Real.exp (-2 * (m : ℝ))) < 1 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ hexp1 (by norm_num) (by omega)
    have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (6 : ℝ) < (2.7 : ℝ) ^ 2 by norm_num]
  have hbase : 2 * Real.exp (-2) < (1 / 3 : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_iff₀ (Real.exp_pos 2)).mpr (by linarith)
  have hpow_lt : (2 * Real.exp (-2)) ^ m < (1 / 3 : ℝ) ^ m :=
    pow_lt_pow_left₀ hbase (by positivity) hm.ne'
  have h2m_le_3m : ∀ t : ℕ, 1 ≤ t → 2 * t ≤ 3 ^ t := fun t ht ↦ by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t _ ih =>
      calc 2 * (t + 1) ≤ 3 * (2 * t) := by omega
        _ ≤ 3 * 3 ^ t := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (t + 1) := by rw [pow_succ']
  have hprod_le : 2 * (m : ℝ) * (1 / 3 : ℝ) ^ m ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast h2m_le_3m m hm
  have heq : ((2 : ℝ) ^ m * (m : ℝ)) * (2 * Real.exp (-2 * (m : ℝ))) =
      2 * (m : ℝ) * (2 * Real.exp (-2)) ^ m := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  rw [heq]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hpow_lt (by positivity)) hprod_le

private lemma sea_alg_ge_64 {C_exp : ℝ} (h5760_le : 5760 ≤ C_exp)
    {m n : ℕ} {β η : ℝ} (hn : 0 < n) (hm64 : 64 ≤ m)
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8)
    (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8) :
    ∃ (N : ℕ) (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2),
      ((N * m + N * m : ℝ) ≤
        ((m : ℝ) ^ 4 * (Real.log (1 / (β + 2 * η))) ^ 2 / (n : ℝ) ^ 2) *
          Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / (β + 2 * η)))) ∧
      ∀ (C : Matrix (Fin m) (Fin n) (ZMod 2)),
        IsFullRank C → IsBalancedCode β (codeOfMatrix C) →
        let algo := searchAlgo C N H (N * m) (N * m)
        (∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            algo.eval (algo.advice C) w = x) := by
  classical
  have hm : 0 < m := by omega
  let α : ℝ := β + 2 * η
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hη0 : 0 ≤ η := le_trans (one_div_nonneg.mpr hm0.le) h1mη
  have hα_pos : 0 < α := by dsimp [α]; linarith [one_div_pos.mpr hm0]
  have hα_lt : α < 3 / 8 := by dsimp [α]; linarith
  have hα_pos' : 0 < β + 2 * η := hα_pos
  have hα_lt1 : β + 2 * η < 1 := by linarith
  have hβ6 : β < 1 / 6 := by linarith
  have hη6 : η < 1 / 6 := by linarith
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα_pos).mpr (by linarith))
  let n' : ℕ := max n 12
  have hn'12 : 12 ≤ n' := le_max_right n 12
  have hn_le_n' : n ≤ n' := le_max_left n 12
  have hn'_le_12n : n' ≤ 12 * n := Nat.max_le.mpr ⟨by omega, by omega⟩
  let ℓ : ℕ := ellSeaAlg n' β η
  let δ : ℝ := ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ
  let N : ℕ := Nat.ceil (8 * (m : ℝ) / δ ^ 2)
  have hℓ_even := even_ellSeaAlg n' β η
  have hℓ_pos : 2 ≤ ℓ := two_le_ellSeaAlg (n := n') (by omega) hα_pos' hα_lt1
  have h1m4_pos : 0 < 1 - 4 * η := by linarith
  have hδ_pos : 0 < δ := by
    have : 0 < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    dsimp [δ]; positivity
  have htail_n' := ellAlg_sharp_tail_dominance hn'12 hm64 h1mβ hβ8 h1mη hη8
  have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n' := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn_le_n'
  have htail : (2 : ℝ) ^ n * (β + 2 * η + 2 / (m : ℝ)) ^ (ℓ - 1) ≤
      (1 / 4 : ℝ) * (1 - 4 * η) ^ ℓ :=
    (mul_le_mul_of_nonneg_right h2n_le (by positivity)).trans htail_n'
  have hm_ge12 : 12 ≤ m := by omega
  have hex_good : ∀ C : Matrix (Fin m) (Fin n) (ZMod 2),
      IsFullRank C → IsBalancedCode β (codeOfMatrix C) →
      ∃ H₀ : Fin N → Fin m → ZMod 2,
        ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            searchSolve C N H₀ w = x := fun C hFR hbal ↦ by
    have hprob := sea_adv_prob_of_gap hm hβ6 hη0 hη6 hFR hbal hℓ_even hδ_pos
      (fun w e x hw he i hei ↦
        bound_exp_sea_pos_of_sharp_tail hm h1mβ hβ8 h1mη hη8 hFR hbal hℓ_even hℓ_pos
          hw he hei htail)
      (fun w e x hw he i hei ↦
        bound_exp_sea_neg_of_sharp_tail hm h1mβ hβ8 h1mη hη8 hFR hbal hℓ_even hℓ_pos
          hw he hei htail)
    have hpos := lt_trans (sub_pos.mpr (m_mul_two_pow_lt_one hm_ge12)) hprob
    by_contra hemp; rw [not_exists] at hemp
    have hempty : {H : Fin N → Fin m → ZMod 2 |
        ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            searchSolve C N H w = x} = ∅ :=
      Set.eq_empty_of_forall_notMem hemp
    rw [hempty, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  let H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2 := fun C ↦
    if h : IsFullRank C ∧ IsBalancedCode β (codeOfMatrix C) then
      Classical.choose (hex_good C h.1 h.2)
    else 0
  refine ⟨N, H, ?_, fun C hFR hbal ↦ ?_⟩
  · have hδ_le_one : δ ≤ 1 := by
      by_cases hℓm : ℓ ≤ m
      · exact (mul_le_mul ((div_le_one hm0).mpr (by exact_mod_cast hℓm))
          (pow_le_one₀ h1m4_pos.le (by linarith)) (by positivity) zero_le_one).trans_eq
          (one_mul 1)
      · have h1m4_exp : 1 - 4 * η ≤ Real.exp (-4 * η) := by
          linarith [Real.add_one_le_exp (-4 * η)]
        have hpow_exp : (1 - 4 * η) ^ ℓ ≤ Real.exp (-4 * η * (ℓ : ℝ)) :=
          (pow_le_pow_left₀ h1m4_pos.le h1m4_exp ℓ).trans_eq
            (by rw [← Real.exp_nat_mul]; congr 1; ring)
        have hη_le : (ℓ : ℝ) / (m : ℝ) ≤ η * (ℓ : ℝ) := (div_le_iff₀ hm0).mpr (by
          calc (ℓ : ℝ) = ((1 / (m : ℝ)) * (m : ℝ)) * (ℓ : ℝ) := by
                rw [one_div_mul_cancel hm0.ne', one_mul]
            _ ≤ (η * (m : ℝ)) * (ℓ : ℝ) := by gcongr
            _ = η * (ℓ : ℝ) * (m : ℝ) := by ring)
        have hprod : ((ℓ : ℝ) / (m : ℝ)) * Real.exp (-(4 * ((ℓ : ℝ) / (m : ℝ)))) ≤ 1 / 4 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith [Real.add_one_le_exp (4 * ((ℓ : ℝ) / (m : ℝ)))]
        dsimp [δ]
        calc ((ℓ : ℝ) / (m : ℝ)) * (1 - 4 * η) ^ ℓ
            ≤ ((ℓ : ℝ) / (m : ℝ)) * Real.exp (-(4 * ((ℓ : ℝ) / (m : ℝ)))) := by
              gcongr; exact hpow_exp.trans (Real.exp_le_exp.mpr (by linarith))
          _ ≤ 1 / 4 := hprod
          _ ≤ 1 := by norm_num
    have hN_le : (N : ℝ) ≤ 9 * (m : ℝ) / δ ^ 2 := by
      have h1m : 1 ≤ (m : ℝ) / δ ^ 2 := (le_div_iff₀ (by positivity)).mpr
        (by nlinarith [show (64 : ℝ) ≤ m from by exact_mod_cast hm64])
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (m : ℝ) / δ ^ 2)).le
      linarith [show 9 * (m : ℝ) / δ ^ 2 = 8 * (m : ℝ) / δ ^ 2 + (m : ℝ) / δ ^ 2 by ring]
    have hlogb_eq : Real.logb 2 (1 / α) = Real.log (1 / α) / Real.log 2 := rfl
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hn_le_n'R : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn_le_n'
    have hn'_le_12nR : (n' : ℝ) ≤ 12 * (n : ℝ) := by exact_mod_cast hn'_le_12n
    have hℓ_lb : 30 * Real.log 2 * (n : ℝ) / Real.log (1 / α) ≤ (ℓ : ℝ) :=
      calc 30 * Real.log 2 * (n : ℝ) / Real.log (1 / α)
          ≤ 30 * Real.log 2 * (n' : ℝ) / Real.log (1 / α) := by gcongr
        _ = 2 * ((15 : ℝ) * (n' : ℝ) / Real.logb 2 (1 / α)) := by
            rw [hlogb_eq]; field_simp [hlog2_pos.ne', hlog_pos.ne']; ring
        _ ≤ 2 * (Nat.ceil ((15 : ℝ) * (n' : ℝ) / Real.logb 2 (1 / α)) : ℝ) := by
            gcongr; exact Nat.le_ceil _
        _ = (ℓ : ℝ) := by dsimp only [ℓ, α]; rw [ellSeaAlg_def]; push_cast; ring
    have hinv1m4 : 1 / (1 - 4 * η) ≤ Real.exp (8 * η) :=
      calc 1 / (1 - 4 * η) ≤ 1 + 8 * η :=
            (div_le_iff₀ h1m4_pos).mpr
              (by nlinarith [show 0 ≤ 4 * η * (1 - 8 * η) by nlinarith])
        _ ≤ Real.exp (8 * η) := by linarith [Real.add_one_le_exp (8 * η)]
    have hpow_1m4 : ((1 - 4 * η) ^ ℓ)⁻¹ ^ 2 ≤
        16 * Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) := by
      have hlogb_pos : 0 < Real.logb 2 (1 / α) := div_pos hlog_pos hlog2_pos
      have h2ℓ_le : ((2 * ℓ : ℕ) : ℝ) ≤
          4 + 60 * Real.log 2 * (n' : ℝ) / Real.log (1 / α) := by
        have h1 := (Nat.ceil_lt_add_one (by positivity :
          0 ≤ (15 : ℝ) * (n' : ℝ) / Real.logb 2 (1 / α))).le
        calc ((2 * ℓ : ℕ) : ℝ)
            = 4 * (Nat.ceil ((15 : ℝ) * (n' : ℝ) / Real.logb 2 (1 / α)) : ℝ) := by
              dsimp only [ℓ, α]; rw [ellSeaAlg_def]; push_cast; ring
          _ ≤ 4 * ((15 : ℝ) * (n' : ℝ) / Real.logb 2 (1 / α) + 1) := by gcongr
          _ = 4 + 60 * Real.log 2 * (n' : ℝ) / Real.log (1 / α) := by
              rw [hlogb_eq]; field_simp [hlog2_pos.ne', hlog_pos.ne']; ring
      have hrpow : (1 / (1 - 4 * η)) ^ (2 * ℓ) ≤ (1 / (1 - 4 * η)) ^ (4 : ℝ) *
          (1 / (1 - 4 * η)) ^ (60 * Real.log 2 * (n' : ℝ) / Real.log (1 / α)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le ((one_le_div h1m4_pos).mpr (by linarith)) h2ℓ_le
      have h16 : (1 / (1 - 4 * η)) ^ (4 : ℝ) ≤ 16 := by
        have hdiv2 : 1 / (1 - 4 * η) ≤ 2 := (div_le_iff₀ h1m4_pos).mpr (by linarith)
        exact (Real.rpow_le_rpow (by positivity) hdiv2 (by norm_num)).trans_eq (by norm_num)
      have hexp_part : (1 / (1 - 4 * η)) ^ (60 * Real.log 2 * (n' : ℝ) / Real.log (1 / α)) ≤
          Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) :=
        calc (1 / (1 - 4 * η)) ^ (60 * Real.log 2 * (n' : ℝ) / Real.log (1 / α))
            ≤ (Real.exp (8 * η)) ^ (60 * Real.log 2 * (n' : ℝ) / Real.log (1 / α)) :=
              Real.rpow_le_rpow (by positivity) hinv1m4 (by positivity)
          _ = Real.exp ((480 * η * (n' : ℝ) / Real.log (1 / α)) * Real.log 2) := by
              rw [← Real.exp_mul]; congr 1; ring
          _ ≤ Real.exp (480 * η * (n' : ℝ) / Real.log (1 / α)) :=
              Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity)
                (lt_trans Real.log_two_lt_d9 (by norm_num)).le)
          _ ≤ Real.exp (480 * η * (12 * (n : ℝ)) / Real.log (1 / α)) := by gcongr
          _ = Real.exp (5760 * η * (n : ℝ) / Real.log (1 / α)) := by congr 1; ring
          _ ≤ Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) := by gcongr
      rw [show ((1 - 4 * η) ^ ℓ)⁻¹ ^ 2 = (1 / (1 - 4 * η)) ^ (2 * ℓ) by
        rw [one_div, inv_pow, inv_pow, ← pow_mul, mul_comm ℓ 2]]
      exact hrpow.trans (mul_le_mul h16 hexp_part (by positivity) (by norm_num))
    have hpre : 18 * (m : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 * 16 ≤
        (m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2 := by
      have h1 : 18 * 16 * (m : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 ≤
          18 * 16 * (m : ℝ) ^ 4 / (30 * Real.log 2 * (n : ℝ) / Real.log (1 / α)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hℓ_lb 2)
      have h2 : 18 * 16 * (m : ℝ) ^ 4 / (30 * Real.log 2 * (n : ℝ) / Real.log (1 / α)) ^ 2 =
          (18 * 16 / (900 * (Real.log 2) ^ 2)) *
            ((m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2) := by
        field_simp [hn0.ne', hlog_pos.ne', hlog2_pos.ne']; ring
      have h3 : (18 * 16 : ℝ) / (900 * (Real.log 2) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr
        (by nlinarith [show (0.69 : ℝ) < Real.log 2 by linarith [Real.log_two_gt_d9]])
      calc 18 * (m : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 * 16 = 18 * 16 * (m : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 := by ring
        _ ≤ (18 * 16 / (900 * (Real.log 2) ^ 2)) *
              ((m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2) := h1.trans_eq h2
        _ ≤ 1 * ((m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2) := by gcongr
        _ = (m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2 := one_mul _
    calc (N * m + N * m : ℝ) = 2 * (m : ℝ) * (N : ℝ) := by ring
      _ ≤ 2 * (m : ℝ) * (9 * (m : ℝ) / δ ^ 2) := by gcongr
      _ = (18 * (m : ℝ) ^ 4 / (ℓ : ℝ) ^ 2) * ((1 - 4 * η) ^ ℓ)⁻¹ ^ 2 := by
          dsimp [δ]; field_simp [hm0.ne', h1m4_pos.ne']; ring
      _ ≤ (18 * (m : ℝ) ^ 4 / (ℓ : ℝ) ^ 2 * 16) *
            Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) := by
          rw [mul_assoc]; gcongr
      _ ≤ ((m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2) *
            Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) := by gcongr
  · have hH : H C = Classical.choose (hex_good C hFR hbal) := by
      simp only [H, hFR, hbal, and_self, ↓reduceDIte]
    simpa [searchAlgo_eval, searchAlgo_advice, hH] using
      Classical.choose_spec (hex_good C hFR hbal)

private lemma sea_alg_lt_64 {C_exp δ63 B₀ : ℝ}
    (hδ63_pos : 0 < δ63) (hδ63_eq : δ63 = (1 / 63 : ℝ) * (3 / 4 : ℝ) ^ (63 : ℝ))
    (hB₀_pos : 0 < B₀) (hB₀_eq : B₀ = 2 * 63 * (16 * 63 / δ63 ^ 2 + 1))
    (hC_ge : 252 * B₀ ≤ C_exp)
    {m n : ℕ} {β η : ℝ} (hn : 0 < n) (hm : 0 < m) (hm_lt64 : m < 64)
    (h1mβ : 1 / (m : ℝ) ≤ β) (hβ8 : β < 1 / 8)
    (h1mη : 1 / (m : ℝ) ≤ η) (hη8 : η < 1 / 8) :
    ∃ (N : ℕ) (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2),
      ((N * m + N * m : ℝ) ≤
        ((m : ℝ) ^ 4 * (Real.log (1 / (β + 2 * η))) ^ 2 / (n : ℝ) ^ 2) *
          Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / (β + 2 * η)))) ∧
      ∀ (C : Matrix (Fin m) (Fin n) (ZMod 2)),
        IsFullRank C → IsBalancedCode β (codeOfMatrix C) →
        let algo := searchAlgo C N H (N * m) (N * m)
        (∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
          ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
            algo.eval (algo.advice C) w = x) := by
  classical
  let α : ℝ := β + 2 * η
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 ≤ β := le_trans (one_div_nonneg.mpr hm0.le) h1mβ
  have hη0 : 0 ≤ η := le_trans (one_div_nonneg.mpr hm0.le) h1mη
  have hα_pos : 0 < α := by dsimp [α]; linarith [one_div_pos.mpr hm0]
  have hα_lt : α < 3 / 8 := by dsimp [α]; linarith
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα_pos).mpr (by linarith))
  by_cases hn12 : 12 ≤ n
  · have hnot64 : ¬ 64 ≤ m := not_le_of_gt hm_lt64
    refine ⟨0, fun _ _ _ ↦ 0, by norm_num; positivity, fun C hFR hbal ↦
      absurd (blocklength_ge_64_of_n_ge_12 hn12 hFR hβ0 hβ8 hbal) hnot64⟩
  · have hn_le11 : n ≤ 11 := by omega
    have hm8 : 8 < m := by
      exact_mod_cast (one_div_lt_one_div hm0 (by norm_num : (0 : ℝ) < 8)).mp
        (lt_of_le_of_lt h1mη hη8)
    have hm9 : 9 ≤ m := Nat.succ_le_of_lt hm8
    have hm63 : m ≤ 63 := by omega
    obtain ⟨δ₀, hδ₀_pos, hδ₀_eq⟩ :
        ∃ z : ℝ, 0 < z ∧ z = (1 / (m : ℝ)) * (3 / 4 : ℝ) ^ (63 : ℝ) :=
      ⟨(1 / (m : ℝ)) * (3 / 4 : ℝ) ^ (63 : ℝ), by positivity, rfl⟩
    let N : ℕ := Nat.ceil (16 * (m : ℝ) / δ₀ ^ 2)
    have hβ6 : β < 1 / 6 := by linarith
    have hη6 : η < 1 / 6 := by linarith
    have heven64 : Even 64 := ⟨32, rfl⟩
    have hN_ge : 8 * 2 * (m : ℝ) / δ₀ ^ 2 ≤ (N : ℝ) := by
      rw [show (8 : ℝ) * 2 = 16 by norm_num]
      exact Nat.le_ceil (16 * (m : ℝ) / δ₀ ^ 2)
    have hlt_exp := two_m_two_pow_exp_neg_two_lt_one hm
    have hex_good : ∀ C : Matrix (Fin m) (Fin n) (ZMod 2),
        IsFullRank C → IsBalancedCode β (codeOfMatrix C) →
        ∃ H₀ : Fin N → Fin m → ZMod 2,
          ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
            ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
              searchSolve C N H₀ w = x := fun C hFR hbal ↦ by
      have hbad := sea_adv_union_bound hm hβ6 hη0 hη6 hFR hbal
        heven64 (c := 2) two_pos hδ₀_pos (N := N) hN_ge
        (fun w e x hw he i hei ↦ hδ₀_eq ▸
          bound_exp_sea_pos_small_m hm hm_lt64 h1mβ hβ8 h1mη hη8 hFR hbal hw he hei)
        (fun w e x hw he i hei ↦ hδ₀_eq ▸
          bound_exp_sea_neg_small_m hm hm_lt64 h1mβ hβ8 h1mη hη8 hFR hbal hw he hei)
      have hlt1 := lt_trans hbad hlt_exp
      set Good : Set (Fin N → Fin m → ZMod 2) :=
        {H : Fin N → Fin m → ZMod 2 |
          ∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
            ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
              searchSolve C N H w = x}
      have hsum1 := measureReal_add_measureReal_compl
        (μ := Measure.pi (fun _ : Fin N ↦ distDC C 64)) (Set.toFinite Good).measurableSet
      rw [probReal_univ] at hsum1
      have hpos : 0 < (Measure.pi (fun _ : Fin N ↦ distDC C 64)).real Good := by
        linarith
      by_contra hemp; rw [not_exists] at hemp
      have hempty : Good = ∅ := Set.eq_empty_of_forall_notMem hemp
      rw [hempty, measureReal_empty] at hpos
      exact lt_irrefl 0 hpos
    let H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2 := fun C ↦
      if h : IsFullRank C ∧ IsBalancedCode β (codeOfMatrix C) then
        Classical.choose (hex_good C h.1 h.2)
      else 0
    refine ⟨N, H, ?_, fun C hFR hbal ↦ ?_⟩
    · have hm9R : (9 : ℝ) ≤ m := by exact_mod_cast hm9
      have hm63R : (m : ℝ) ≤ 63 := by exact_mod_cast hm63
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn11R : (n : ℝ) ≤ 11 := by exact_mod_cast hn_le11
      have hδ63_le : δ63 ≤ δ₀ := by
        rw [hδ63_eq, hδ₀_eq]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm0 hm63R) (by positivity)
      have hN_le : (N : ℝ) ≤ 16 * 63 / δ63 ^ 2 + 1 := by
        have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * (m : ℝ) / δ₀ ^ 2)).le
        have hdiv : 16 * (m : ℝ) / δ₀ ^ 2 ≤ 16 * 63 / δ63 ^ 2 :=
          div_le_div₀ (by positivity) (by linarith) (by positivity)
            (pow_le_pow_left₀ hδ63_pos.le hδ63_le 2)
        linarith
      have h2mN_le : (N * m + N * m : ℝ) ≤ B₀ := by
        rw [hB₀_eq]
        calc (N * m + N * m : ℝ) = 2 * (m : ℝ) * (N : ℝ) := by ring
          _ ≤ 2 * 63 * (16 * 63 / δ63 ^ 2 + 1) :=
              mul_le_mul (by linarith) hN_le (Nat.cast_nonneg N) (by norm_num)
      have hpre_ge1 : 1 ≤ (m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2 := by
        have h1α_gt2 : (2 : ℝ) < 1 / α := (lt_div_iff₀ hα_pos).mpr (by linarith)
        have hlog_gt : (0.69 : ℝ) < Real.log (1 / α) :=
          lt_trans (lt_trans (by norm_num) Real.log_two_gt_d9)
            (Real.log_lt_log two_pos h1α_gt2)
        have hm4 : (9 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hm9R 4
        have hn2 : (n : ℝ) ^ 2 ≤ (11 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn11R 2
        have hlog2 : (0.69 : ℝ) ^ 2 ≤ (Real.log (1 / α)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hlog_gt.le 2
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hα_ge : (1 / 21 : ℝ) ≤ α := by
        have h1m_ge : (1 / 63 : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm0 hm63R
        dsimp [α]; linarith
      have hlog_le4 : Real.log (1 / α) ≤ 4 := by
        have h1α_le : 1 / α ≤ 21 := (div_le_iff₀ hα_pos).mpr (by linarith)
        have he4 : (21 : ℝ) ≤ Real.exp 4 := by
          have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hp4 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) he1.le 4
          have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          linarith [show (21 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
        simpa using Real.log_le_log (by positivity) (h1α_le.trans he4)
      have hratio_ge : (1 / 252 : ℝ) ≤ η * (n : ℝ) / Real.log (1 / α) := by
        have hη_ge : (1 / 63 : ℝ) ≤ η :=
          le_trans (one_div_le_one_div_of_le hm0 hm63R) h1mη
        have hnum_ge : (1 / 63 : ℝ) ≤ η * (n : ℝ) := by nlinarith
        calc (1 / 252 : ℝ) = (1 / 63 : ℝ) / 4 := by norm_num
          _ ≤ (η * (n : ℝ)) / Real.log (1 / α) :=
              div_le_div₀ (by positivity) hnum_ge hlog_pos hlog_le4
      have hexp_ge_B₀ : B₀ ≤ Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) := by
        have harg : B₀ ≤ C_exp * η * (n : ℝ) / Real.log (1 / α) :=
          calc B₀ = (252 * B₀) * (1 / 252 : ℝ) := by ring
            _ ≤ C_exp * (η * (n : ℝ) / Real.log (1 / α)) :=
                mul_le_mul hC_ge hratio_ge (by norm_num) (by linarith)
            _ = C_exp * η * (n : ℝ) / Real.log (1 / α) := by ring
        exact (by linarith [Real.add_one_le_exp B₀] : B₀ ≤ Real.exp B₀).trans
          (Real.exp_le_exp.mpr harg)
      calc (N * m + N * m : ℝ) ≤ B₀ := h2mN_le
        _ = 1 * B₀ := (one_mul B₀).symm
        _ ≤ ((m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2) *
              Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) :=
            mul_le_mul hpre_ge1 hexp_ge_B₀ hB₀_pos.le (by positivity)
    · have hH : H C = Classical.choose (hex_good C hFR hbal) := by
        simp only [H, hFR, hbal, and_self, ↓reduceDIte]
      simpa [searchAlgo_eval, searchAlgo_advice, hH] using
        Classical.choose_spec (hex_good C hFR hbal)

/-- **Theorem 3.2 (`the:sea_alg`, `algo.tex:14-18, 829-831`)**:
for all `0 < n`, `0 < m`, and `1/m ≤ β, η < 1/8`, there is a preprocessing search algorithm
`searchAlgo` with advice size and running time at most
`(m^4 log^2(1/α) / n^2) * exp(C_exp * η * n / log(1/α))` (where `α = β + 2η`) that recovers the
unique close message `x` (equivalently, the unique nearest message in `arg min_x dist(C · x, w)`)
on every `η`-close input `w`. -/
theorem sea_alg :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ {m n : ℕ} {β η : ℝ}, 0 < n → 0 < m →
        1 / (m : ℝ) ≤ β → β < 1 / 8 →
        1 / (m : ℝ) ≤ η → η < 1 / 8 →
        ∃ (N : ℕ) (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2),
          ((N * m + N * m : ℝ) ≤
            ((m : ℝ) ^ 4 * (Real.log (1 / (β + 2 * η))) ^ 2 / (n : ℝ) ^ 2) *
              Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / (β + 2 * η)))) ∧
          ∀ (C : Matrix (Fin m) (Fin n) (ZMod 2)),
            IsFullRank C → IsBalancedCode β (codeOfMatrix C) →
            let algo := searchAlgo C N H (N * m) (N * m)
            (∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
              ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
                algo.eval (algo.advice C) w = x) := by
  obtain ⟨δ63, hδ63_pos, hδ63_eq⟩ :
      ∃ x : ℝ, 0 < x ∧ x = (1 / 63 : ℝ) * (3 / 4 : ℝ) ^ (63 : ℝ) :=
    ⟨(1 / 63 : ℝ) * (3 / 4 : ℝ) ^ (63 : ℝ), by positivity, rfl⟩
  obtain ⟨B₀, hB₀_pos, hB₀_eq⟩ :
      ∃ y : ℝ, 0 < y ∧ y = 2 * 63 * (16 * 63 / δ63 ^ 2 + 1) :=
    ⟨2 * 63 * (16 * 63 / δ63 ^ 2 + 1), by positivity, rfl⟩
  refine ⟨max 5760 (252 * B₀), lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5760) (le_max_left _ _),
    fun {m n β η} hn hm h1mβ hβ8 h1mη hη8 ↦ ?_⟩
  by_cases hm64 : 64 ≤ m
  · exact sea_alg_ge_64 (le_max_left _ _) hn hm64 h1mβ hβ8 h1mη hη8
  · exact sea_alg_lt_64 hδ63_pos hδ63_eq hB₀_pos hB₀_eq (le_max_right _ _)
      hn hm (lt_of_not_ge hm64) h1mβ hβ8 h1mη hη8

/-- Nearest-message formulation of `sea_alg` (`pre.tex:57, 63`, `algo.tex:14-18`): under the
hypotheses of `sea_alg`, for every `BNCP_{β, η}` instance `(C, w)`, the output of `searchAlgo`
attains `arg min_{x ∈ 𝔽₂ⁿ} dist(C · x, w)` (`IsNearestMessage`). -/
theorem sea_alg_nearestMessage :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ {m n : ℕ} {β η : ℝ}, 0 < n → 0 < m →
        1 / (m : ℝ) ≤ β → β < 1 / 8 →
        1 / (m : ℝ) ≤ η → η < 1 / 8 →
        ∃ (N : ℕ) (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2),
          ((N * m + N * m : ℝ) ≤
            ((m : ℝ) ^ 4 * (Real.log (1 / (β + 2 * η))) ^ 2 / (n : ℝ) ^ 2) *
              Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / (β + 2 * η)))) ∧
          ∀ (C : Matrix (Fin m) (Fin n) (ZMod 2)) (w : Fin m → ZMod 2),
            IsBNCPInstance β η C w →
              let algo := searchAlgo C N H (N * m) (N * m)
              IsNearestMessage C w (algo.eval (algo.advice C) w) := by
  obtain ⟨C_exp, hC_pos, hsea⟩ := sea_alg
  refine ⟨C_exp, hC_pos, fun {m n β η} hn hm h1mβ hβ8 h1mη hη8 ↦ ?_⟩
  obtain ⟨N, H, hbound, hcorr⟩ := hsea hn hm h1mβ hβ8 h1mη hη8
  refine ⟨N, H, hbound, fun C w hbncp ↦ ?_⟩
  have hclose : IsEtaClose η (codeOfMatrix C) w := (isEtaClose_def η _ w).mpr hbncp.close.le
  obtain ⟨x, hx, _⟩ := existsUnique_close_message hm hbncp.beta_lt hbncp.eta_lt
    hbncp.fullRank hbncp.balanced hclose
  have heval := hcorr C hbncp.fullRank hbncp.balanced w hclose x hx
  rw [← isNearestMessage_iff_hammingNorm_le hm hbncp.beta_lt hbncp.eta_lt hbncp.balanced hclose]
  rw [heval]
  exact hx

/-- Polynomial-time specialization of `sea_alg` (`algo.tex:22-24`):
when `m ≤ n^k`, `β ≤ c₁ n^{-d}` (`d > 0`), `η ≤ c₂ (log n)^2 / n`, and `1/m ≤ β, η < 1/8`,
there is a search preprocessing algorithm with advice size and running time `O(n^K)` for all
sufficiently large `n`. -/
theorem polynomial_time_search_corollary (k : ℕ) {c₁ d c₂ : ℝ}
    (hc₁ : 0 < c₁) (hd : 0 < d) (hc₂ : 0 ≤ c₂) :
    ∃ (N₀ K : ℕ), 12 ≤ N₀ ∧
      ∀ {n m : ℕ} {β η : ℝ}, N₀ ≤ n → 0 < m → m ≤ n ^ k →
        1 / (m : ℝ) ≤ β → β < 1 / 8 → β ≤ c₁ * (n : ℝ) ^ (-d) →
        1 / (m : ℝ) ≤ η → η < 1 / 8 → η ≤ c₂ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) →
        ∃ (N : ℕ) (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2),
          ((N * m + N * m : ℝ) ≤ (n : ℝ) ^ K) ∧
          ∀ (C : Matrix (Fin m) (Fin n) (ZMod 2)),
            IsFullRank C → IsBalancedCode β (codeOfMatrix C) →
            let algo := searchAlgo C N H (N * m) (N * m)
            (∀ w : Fin m → ZMod 2, IsEtaClose η (codeOfMatrix C) w →
              ∀ x : Fin n → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
                algo.eval (algo.advice C) w = x) := by
  obtain ⟨C_exp, hC_pos, hsea⟩ := sea_alg
  let d' : ℝ := min d (1 / 2 : ℝ)
  have hd'_pos : 0 < d' := lt_min hd (by norm_num)
  let A : ℝ := c₁ + 32 * c₂
  have hA_pos : 0 < A := by positivity
  let N₀ : ℕ := max 12 (Nat.ceil (A ^ (2 / d')))
  let K₀ : ℕ := Nat.ceil (2 * C_exp * c₂ / d')
  let K : ℕ := 4 * k + K₀ + 2 * k
  refine ⟨N₀, K, le_max_left _ _, fun {n m β η} hn hm hm_nk h1mβ hβ8 hβ_ub h1mη hη8 hη_ub ↦ ?_⟩
  have hn12 : 12 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨N, H, hbound, hcorr⟩ := hsea (by omega : 0 < n) hm h1mβ hβ8 h1mη hη8
  refine ⟨N, H, ?_, hcorr⟩
  let α : ℝ := β + 2 * η
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hα_pos : 0 < α := by dsimp [α]; linarith [one_div_pos.mpr hm0]
  have hη_rpow : η ≤ 16 * c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlogn_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have heq : Real.log (n : ℝ) = 4 * Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow hn_pos]; ring
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) ^ (1 / 4 : ℝ))]
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) :=
      (pow_le_pow_left₀ hlogn_pos.le hlogn_le 2).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num)
    calc η ≤ c₂ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := hη_ub
      _ ≤ c₂ * (16 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) := by gcongr
      _ = 16 * c₂ * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_one, div_eq_mul_inv]; ring
      _ = 16 * c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hα_le_rpow : α ≤ (n : ℝ) ^ (-(d' / 2)) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hn1.le (by simp [d'] : -d ≤ -d')
    have h2 := Real.rpow_le_rpow_of_exponent_le hn1.le (by simp [d'] : -(1 / 2 : ℝ) ≤ -d')
    have hα_ub_A : α ≤ A * (n : ℝ) ^ (-d') := by
      calc α = β + 2 * η := rfl
        _ ≤ c₁ * (n : ℝ) ^ (-d) + 32 * c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
        _ ≤ c₁ * (n : ℝ) ^ (-d') + 32 * c₂ * (n : ℝ) ^ (-d') := by gcongr
        _ = A * (n : ℝ) ^ (-d') := by dsimp [A]; ring
    have hA_le : A ≤ (n : ℝ) ^ (d' / 2) := by
      have hpow := Real.rpow_le_rpow (by positivity)
        (Nat.ceil_le.mp (le_trans (le_max_right _ _) hn)) (by positivity : 0 ≤ d' / 2)
      rwa [← Real.rpow_mul hA_pos.le,
        show (2 / d') * (d' / 2) = 1 by field_simp [hd'_pos.ne'], Real.rpow_one] at hpow
    exact hα_ub_A.trans ((mul_le_mul_of_nonneg_right hA_le (by positivity)).trans_eq
      (by rw [← Real.rpow_add hn_pos]; congr 1; ring))
  have hlog_inv_ge : (d' / 2) * Real.log (n : ℝ) ≤ Real.log (1 / α) := by
    have h1 : (n : ℝ) ^ (d' / 2) ≤ 1 / α := by
      have := inv_anti₀ hα_pos hα_le_rpow
      rwa [← Real.rpow_neg hn_pos.le, neg_neg, ← one_div] at this
    simpa [Real.log_rpow hn_pos] using Real.log_le_log (by positivity) h1
  have hlog_inv_le : Real.log (1 / α) ≤ (k : ℝ) * Real.log (n : ℝ) := by
    have hmR : (m : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hm_nk
    have hα_lb : (n : ℝ) ^ (-(k : ℝ)) ≤ α := by
      calc (n : ℝ) ^ (-(k : ℝ)) = ((n : ℝ) ^ k)⁻¹ := by
            rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
        _ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm0 hmR
        _ ≤ β := by simpa [one_div] using h1mβ
        _ ≤ α := by dsimp [α]; linarith [one_div_pos.mpr hm0]
    have h1 : 1 / α ≤ (n : ℝ) ^ (k : ℝ) := by
      have := inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ (-(k : ℝ))) hα_lb
      rwa [← Real.rpow_neg hn_pos.le, neg_neg, ← one_div] at this
    simpa [Real.log_rpow hn_pos] using Real.log_le_log (by positivity) h1
  have hlog_pos : 0 < Real.log (1 / α) := lt_of_lt_of_le (by positivity) hlog_inv_ge
  have hpoly_pre : (m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ (4 * k + 2 * k) := by
    have hmR : (m : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hm_nk
    have hm4 : (m : ℝ) ^ 4 ≤ (n : ℝ) ^ (4 * k) :=
      (pow_le_pow_left₀ hm0.le hmR 4).trans_eq (by rw [← pow_mul]; ring_nf)
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hlog_sq : (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ hlog_pos.le
        (hlog_inv_le.trans (mul_le_mul_of_nonneg_left hlog_le_n (Nat.cast_nonneg k))) 2
      rw [div_le_iff₀ (by positivity)]
      linarith [show ((k : ℝ) * (n : ℝ)) ^ 2 = (k : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
    have hk_nat : k ≤ n ^ k :=
      (Nat.lt_pow_self (a := 2) (n := k) (by omega)).le.trans
        (Nat.pow_le_pow_left (by omega : 2 ≤ n) k)
    have hk_real : (k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hk_nat
    have hk_le_nk : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_real 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc (m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2
        = (m : ℝ) ^ 4 * ((Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2) := by ring
      _ ≤ (n : ℝ) ^ (4 * k) * (n : ℝ) ^ (2 * k) := by gcongr; exact hlog_sq.trans hk_le_nk
      _ = (n : ℝ) ^ (4 * k + 2 * k) := by rw [← pow_add]
  have hexp_poly : Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) ≤ (n : ℝ) ^ K₀ := by
    have hexp_arg : C_exp * η * (n : ℝ) / Real.log (1 / α) ≤
        (2 * C_exp * c₂ / d') * Real.log (n : ℝ) :=
      calc C_exp * η * (n : ℝ) / Real.log (1 / α)
          ≤ C_exp * (c₂ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (n : ℝ) /
              ((d' / 2) * Real.log (n : ℝ)) := by gcongr
        _ = (2 * C_exp * c₂ / d') * Real.log (n : ℝ) := by
            field_simp [hn_pos.ne', hlogn_pos.ne', hd'_pos.ne']
    calc Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α))
        ≤ Real.exp ((K₀ : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr
          (hexp_arg.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlogn_pos.le))
      _ = (n : ℝ) ^ K₀ := by
          rw [← Real.log_rpow hn_pos, Real.exp_log (by positivity), Real.rpow_natCast]
  calc (N * m + N * m : ℝ)
      ≤ ((m : ℝ) ^ 4 * (Real.log (1 / α)) ^ 2 / (n : ℝ) ^ 2) *
          Real.exp (C_exp * η * (n : ℝ) / Real.log (1 / α)) := hbound
    _ ≤ (n : ℝ) ^ (4 * k + 2 * k) * (n : ℝ) ^ K₀ := by gcongr
    _ = (n : ℝ) ^ K := by rw [← pow_add]; congr 1; omega

/-! ### Search-to-Decision Reduction (`prop:s2d`, `algo.tex:836-852`) -/

/-- Punctured generator matrix `C^{(i)} ∈ 𝔽₂^{m × n}` obtained from `C ∈ 𝔽₂^{m × (n + 1)}` by
deleting the `i`-th column (`algo.tex:844`). -/
def punctureCol {m n : ℕ} (C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2)) (i : Fin (n + 1)) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun r j ↦ C r (i.succAbove j)

lemma punctureCol_def {m n : ℕ} (C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2)) (i : Fin (n + 1)) :
    punctureCol C i = Matrix.of fun r j ↦ C r (i.succAbove j) := by rfl

@[simp]
lemma punctureCol_apply {m n : ℕ} (C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2))
    (i : Fin (n + 1)) (r : Fin m) (j : Fin n) :
    punctureCol C i r j = C r (i.succAbove j) := by rfl

/-- Punctured message vector `x^{(i)} ∈ 𝔽₂^n` obtained from `x ∈ 𝔽₂^{n + 1}` by deleting
entry `i`. -/
def punctureVec {n : ℕ} (x : Fin (n + 1) → ZMod 2) (i : Fin (n + 1)) : Fin n → ZMod 2 :=
  fun j ↦ x (i.succAbove j)

lemma punctureVec_def {n : ℕ} (x : Fin (n + 1) → ZMod 2) (i : Fin (n + 1)) :
    punctureVec x i = fun j ↦ x (i.succAbove j) := by rfl

@[simp]
lemma punctureVec_apply {n : ℕ} (x : Fin (n + 1) → ZMod 2) (i : Fin (n + 1)) (j : Fin n) :
    punctureVec x i j = x (i.succAbove j) := by rfl

private lemma mulVec_eq_puncture_add_col {m n : ℕ}
    (C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2)) (x : Fin (n + 1) → ZMod 2) (i : Fin (n + 1)) :
    C *ᵥ x = (punctureCol C i) *ᵥ (punctureVec x i) + x i • C.col i := by
  ext r; simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply, punctureCol_apply, punctureVec_apply]
  rw [Fin.sum_univ_succAbove _ i]; ring

private lemma punctureCol_mulVec_eq_insertNth {m n : ℕ}
    (C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2)) (i : Fin (n + 1)) (b : ZMod 2)
    (y : Fin n → ZMod 2) :
    (punctureCol C i) *ᵥ y + b • C.col i = C *ᵥ (i.insertNth b y) := by
  have h := mulVec_eq_puncture_add_col C (i.insertNth b y) i
  have hp : punctureVec (i.insertNth b y) i = y := by
    ext j; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ZMod 2) i b y j
  rw [hp, Fin.insertNth_apply_same] at h; exact h.symm

private lemma isFullRank_punctureCol {m n : ℕ}
    {C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2)} (hFR : IsFullRank C) (i : Fin (n + 1)) :
    IsFullRank (punctureCol C i) := by
  rw [isFullRank_iff_ker_eq_bot]; intro y hy
  have hC : C *ᵥ (i.insertNth 0 y) = 0 := by
    rw [← punctureCol_mulVec_eq_insertNth, hy, zero_smul, add_zero]
  have hx0 : i.insertNth (0 : ZMod 2) y = 0 := (isFullRank_iff_ker_eq_bot C).mp hFR _ hC
  ext j; rw [← Fin.insertNth_apply_succAbove (α := fun _ ↦ ZMod 2) i 0 y j, hx0]; rfl

private lemma isBalancedCode_punctureCol {m n : ℕ}
    {C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2)} {β : ℝ}
    (hbal : IsBalancedCode β (codeOfMatrix C)) (i : Fin (n + 1)) :
    IsBalancedCode β (codeOfMatrix (punctureCol C i)) := by
  rw [isBalancedCode_def]; intro v hv hv0
  obtain ⟨y, rfl⟩ := (mem_codeOfMatrix_iff (punctureCol C i) v).mp hv
  have hvC : (punctureCol C i) *ᵥ y ∈ codeOfMatrix C := by
    rw [show (punctureCol C i) *ᵥ y = C *ᵥ (i.insertNth 0 y) by
      simpa using punctureCol_mulVec_eq_insertNth C i 0 y]
    exact (mem_codeOfMatrix_iff C _).mpr ⟨_, rfl⟩
  exact (isBalancedCode_def _ _).mp hbal _ hvC hv0

/-- Search-to-decision reduction algorithm (`prop:s2d`, `algo.tex:836-852`): given a decision
preprocessing algorithm `dec` for dimension `n`, builds a search preprocessing algorithm for
dimension `n + 1` by running `dec` on the `n + 1` punctured matrices `C^{(i)}`. -/
def searchToDecisionAlgo {m n : ℕ} {α : Type*} (dec : PreprocessingAlgo m n α Bool) :
    PreprocessingAlgo m (n + 1) (Fin (n + 1) → α) (Fin (n + 1) → ZMod 2) where
  advice C i := dec.advice (punctureCol C i)
  eval a w i := if dec.eval (a i) w then 0 else 1
  adviceBits := (n + 1) * dec.adviceBits
  timeSteps := (n + 1) * dec.timeSteps + (n + 1)

lemma searchToDecisionAlgo_def {m n : ℕ} {α : Type*} (dec : PreprocessingAlgo m n α Bool) :
    searchToDecisionAlgo dec =
      { advice := fun C i ↦ dec.advice (punctureCol C i)
        eval := fun a w i ↦ if dec.eval (a i) w then 0 else 1
        adviceBits := (n + 1) * dec.adviceBits
        timeSteps := (n + 1) * dec.timeSteps + (n + 1) } := by rfl

@[simp] lemma searchToDecisionAlgo_advice {m n : ℕ} {α : Type*}
    (dec : PreprocessingAlgo m n α Bool) (C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2)) :
    (searchToDecisionAlgo dec).advice C = fun i ↦ dec.advice (punctureCol C i) := by rfl

@[simp] lemma searchToDecisionAlgo_eval {m n : ℕ} {α : Type*}
    (dec : PreprocessingAlgo m n α Bool) (a : Fin (n + 1) → α) (w : Fin m → ZMod 2) :
    (searchToDecisionAlgo dec).eval a w = fun i ↦ if dec.eval (a i) w then 0 else 1 := by rfl

@[simp] lemma searchToDecisionAlgo_adviceBits {m n : ℕ} {α : Type*}
    (dec : PreprocessingAlgo m n α Bool) :
    (searchToDecisionAlgo dec).adviceBits = (n + 1) * dec.adviceBits := by rfl

@[simp] lemma searchToDecisionAlgo_timeSteps {m n : ℕ} {α : Type*}
    (dec : PreprocessingAlgo m n α Bool) :
    (searchToDecisionAlgo dec).timeSteps = (n + 1) * dec.timeSteps + (n + 1) := by rfl

/-- `prop:s2d` (`algo.tex:836-852`): any `DBNCP_{β+2η, η}` decision preprocessing algorithm in
dimension `n` yields a `BNCP_{β, η}` search preprocessing algorithm `searchToDecisionAlgo dec` in
dimension `n + 1` with advice size `(n + 1) * dec.adviceBits` and time complexity
`(n + 1) * dec.timeSteps + (n + 1)` (assuming `β + 2η < 1/6`). -/
theorem search_to_decision {m n : ℕ} {α : Type*} {β η : ℝ}
    (hβ2η : β + 2 * η < 1 / 6) (dec : PreprocessingAlgo m n α Bool)
    (hdec : ∀ (C' : Matrix (Fin m) (Fin n) (ZMod 2)) (w' : Fin m → ZMod 2),
      IsDBNCPInstance (β + 2 * η) η C' w' →
      (dec.eval (dec.advice C') w' = true ↔ IsEtaClose η (codeOfMatrix C') w')) :
    let algo := searchToDecisionAlgo dec
    algo.adviceBits = (n + 1) * dec.adviceBits ∧
    algo.timeSteps = (n + 1) * dec.timeSteps + (n + 1) ∧
    ∀ {C : Matrix (Fin m) (Fin (n + 1)) (ZMod 2)} {w : Fin m → ZMod 2},
      IsBNCPInstance β η C w →
      ∀ x : Fin (n + 1) → ZMod 2, (hammingNorm (C *ᵥ x + w) : ℝ) ≤ η * (m : ℝ) →
        algo.eval (algo.advice C) w = x := by
  refine ⟨rfl, rfl, fun {C w} hbncp x hx ↦ ?_⟩
  have hm : 0 < m := Nat.zero_lt_of_lt hbncp.mn_lt
  have hFR : IsFullRank C := hbncp.fullRank
  have hbal : IsBalancedCode β (codeOfMatrix C) := hbncp.balanced
  let e : Fin m → ZMod 2 := C *ᵥ x + w
  have hw_eq : w = C *ᵥ x + e := by
    ext r; simp only [e, Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  ext i; simp only [searchToDecisionAlgo_eval, searchToDecisionAlgo_advice]
  have hFR_i := isFullRank_punctureCol hFR i
  have hbal_i := isBalancedCode_mono (by linarith [hbncp.eta_pos] : β ≤ β + 2 * η)
    (isBalancedCode_punctureCol hbal i)
  have hβ2η_pos : 0 < β + 2 * η := by linarith [hbncp.beta_pos, hbncp.eta_pos]
  rcases zMod2_eq_zero_or_one_alg (x i) with hxi | hxi
  · have hclose_i : IsEtaClose η (codeOfMatrix (punctureCol C i)) w := by
      rw [isEtaClose_iff_exists]
      refine ⟨(punctureCol C i) *ᵥ (punctureVec x i),
        (mem_codeOfMatrix_iff (punctureCol C i) _).mpr ⟨_, rfl⟩, ?_⟩
      have hCx : C *ᵥ x = (punctureCol C i) *ᵥ (punctureVec x i) := by
        rw [mulVec_eq_puncture_add_col C x i, hxi, zero_smul, add_zero]
      simpa [e, ← hCx] using hx
    have hdbncp : IsDBNCPInstance (β + 2 * η) η (punctureCol C i) w :=
      ⟨by have := hbncp.mn_lt; omega, hβ2η_pos, hβ2η, hbncp.eta_pos, hbncp.eta_lt,
        hFR_i, hbal_i, Or.inl hclose_i⟩
    simp [(hdec (punctureCol C i) w hdbncp).mpr hclose_i, hxi]
  · have hsep_i : IsBetaSeparated (β + 2 * η) (codeOfMatrix (punctureCol C i)) w := by
      rw [isBetaSeparated_def]; intro v' hv'
      obtain ⟨y, rfl⟩ := (mem_codeOfMatrix_iff (punctureCol C i) v').mp hv'
      let x' : Fin (n + 1) → ZMod 2 := i.insertNth 1 (punctureVec x i + y)
      have hx'_ne : x' ≠ 0 := fun h0 ↦
        absurd (by simpa [x'] using congrFun h0 i : (1 : ZMod 2) = 0) (by decide)
      have hu_ne : C *ᵥ x' ≠ 0 := fun h0 ↦ hx'_ne ((isFullRank_def C).mp hFR (by simpa using h0))
      have hu_bal := (isBalancedVec_def β (C *ᵥ x')).mp
        ((isBalancedCode_def _ _).mp hbal _ ((mem_codeOfMatrix_iff C _).mpr ⟨x', rfl⟩) hu_ne)
      have hsum_eq : w + (punctureCol C i) *ᵥ y = C *ᵥ x' + e := by
        have hCx : C *ᵥ x = (punctureCol C i) *ᵥ (punctureVec x i) + C.col i := by
          rw [mulVec_eq_puncture_add_col C x i, hxi, one_smul]
        have hu_eq : C *ᵥ x' = (punctureCol C i) *ᵥ (punctureVec x i + y) + C.col i := by
          dsimp [x']; rw [← punctureCol_mulVec_eq_insertNth, one_smul]
        rw [hw_eq, hCx, hu_eq, mulVec_add]; ext r; simp only [Pi.add_apply]; ring
      rw [hsum_eq]
      have h1r : (hammingNorm (C *ᵥ x' + e) : ℝ) ≤
          (hammingNorm (C *ᵥ x') : ℝ) + (hammingNorm e : ℝ) := by
        exact_mod_cast TauCeti.hammingNorm_add_le (C *ᵥ x') e
      have h2r : (hammingNorm (C *ᵥ x') : ℝ) ≤
          (hammingNorm (C *ᵥ x' + e) : ℝ) + (hammingNorm e : ℝ) := by
        have hee : e + e = 0 := by ext r; exact CharTwo.add_self_eq_zero (e r)
        have h := TauCeti.hammingNorm_add_le (C *ᵥ x' + e) e
        rw [add_assoc, hee, add_zero] at h; exact_mod_cast h
      rw [isBalancedVec_def]; constructor <;> linarith
    have hdbncp : IsDBNCPInstance (β + 2 * η) η (punctureCol C i) w :=
      ⟨by have := hbncp.mn_lt; omega, hβ2η_pos, hβ2η, hbncp.eta_pos, hbncp.eta_lt,
        hFR_i, hbal_i, Or.inr hsep_i⟩
    have hnot_close : ¬ IsEtaClose η (codeOfMatrix (punctureCol C i)) w := fun hcl ↦
      not_isBetaSeparated_of_isEtaClose hm hβ2η hbncp.eta_lt hcl hsep_i
    have hfalse : dec.eval (dec.advice (punctureCol C i)) w = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hnot_close ((hdec (punctureCol C i) w hdbncp).mp ht)
    rw [hfalse]; simp [hxi]

/-- Non-vacuity witness showing the hypotheses of `sea_alg` (`0 < n`, `0 < m`,
`1/m ≤ β, η < 1/8`, `IsBNCPInstance β η C w`) hold jointly on a concrete balanced code
(`m = 16, n = 1, β = 1/9, η = 1/12`, nonzero message `[1]` corrupted in 1 coordinate). -/
theorem exists_nontrivial_bncp_search_witness :
    ∃ (C : Matrix (Fin 16) (Fin 1) (ZMod 2)) (w : Fin 16 → ZMod 2) (x : Fin 1 → ZMod 2),
      (1 : ℝ) / 16 ≤ (1 / 9 : ℝ) ∧ (1 / 9 : ℝ) < 1 / 8 ∧
      (1 : ℝ) / 16 ≤ (1 / 12 : ℝ) ∧ (1 / 12 : ℝ) < 1 / 8 ∧
      IsBNCPInstance (1 / 9) (1 / 12) C w ∧
      x ≠ 0 ∧ (hammingNorm (C *ᵥ x + w) : ℝ) ≤ (1 / 12 : ℝ) * 16 := by
  let C : Matrix (Fin 16) (Fin 1) (ZMod 2) := Matrix.of fun i _ ↦ if i.val < 8 then 1 else 0
  let x : Fin 1 → ZMod 2 := ![1]
  let e : Fin 16 → ZMod 2 := fun i ↦ if i.val = 0 then 1 else 0
  let w : Fin 16 → ZMod 2 := C *ᵥ x + e
  have hwt_Cx : hammingNorm (C *ᵥ x) = 8 := by decide
  have hFR : IsFullRank C := by
    rw [isFullRank_iff_ker_eq_bot]; intro y hy
    rcases zMod2_eq_zero_or_one_alg (y 0) with hy0 | hy0
    · ext j; fin_cases j; exact hy0
    · have hyx : y = x := by ext j; fin_cases j; exact hy0
      rw [hyx] at hy
      have := congrArg hammingNorm hy
      rw [hwt_Cx, hammingNorm_zero] at this; omega
  have hbal : IsBalancedCode (1 / 9) (codeOfMatrix C) := by
    rw [isBalancedCode_def]; intro v hv hv0
    obtain ⟨y, rfl⟩ := (mem_codeOfMatrix_iff C v).mp hv
    rcases zMod2_eq_zero_or_one_alg (y 0) with hy0 | hy0
    · have hy_zero : y = 0 := by ext j; fin_cases j; exact hy0
      rw [hy_zero, mulVec_zero] at hv0; exact absurd rfl hv0
    · have hyx : y = x := by ext j; fin_cases j; exact hy0
      rw [hyx, isBalancedVec_def, hwt_Cx]; norm_num
  have hwt_e : hammingNorm (C *ᵥ x + w) = 1 := by
    have heq : C *ᵥ x + w = e := by
      ext i; simp only [w, Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [heq]; decide
  have hclose : (codeDist (codeOfMatrix C) w : ℝ) < (1 / 12 : ℝ) * 16 := by
    have hmem : C *ᵥ x ∈ codeOfMatrix C := (mem_codeOfMatrix_iff C _).mpr ⟨x, rfl⟩
    have hle : (codeDist (codeOfMatrix C) w : ℝ) ≤ 1 := by
      exact_mod_cast (codeDist_le hmem).trans_eq hwt_e
    linarith
  have hx_ne : x ≠ 0 := fun h0 ↦ absurd (congrFun h0 0) (by decide)
  exact ⟨C, w, x, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, hFR, hbal, hclose⟩,
    hx_ne, by rw [hwt_e]; norm_num⟩

end Papers.arxiv_2510_14347
