module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.Model
public import Papers.arxiv_2508_21128.NoiseAndMissCp
public import Papers.arxiv_2508_21128.CostAndFinalTrend
public import Papers.arxiv_2508_21128.FinalTrendProb

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Final Anomaly Detection, Estimation (`Setting 3`), and Polynomial Trend Bridges

This module formalizes **Setting 3** (`Propositions 5–6`,
`\label{proposition:goodFinalAnomalyDetection}` and `\label{proposition:goodFinalAnomalyEstimate}`)
together with the polynomial `L² → L^∞` interpolation and lag-`D` differencing bridges needed in
the proof of `Theorem 1` of Zhang, Pein, and Eckley (`arXiv:2508.21128v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2508_21128.proposition_goodFinalAnomaly_uniform`: finite-sample uniform
  anomaly localization and `O(σ₀² log n)` estimation bound under `Setting 3`.
- `Papers.arxiv_2508_21128.proposition_goodFinalAnomalyDetection`,
  `Papers.arxiv_2508_21128.proposition_goodFinalAnomalyEstimate`: asymptotic `Propositions 5–6`.
- `Papers.arxiv_2508_21128.polySupOfL2Const`,
  `Papers.arxiv_2508_21128.poly_sup_Icc_le_of_sum_sq_le`: uniform `L^∞([0, 1])` bound from a
  discrete `L²` bound on `Fin m ⊆ Fin n`.
- `Papers.arxiv_2508_21128.poly_coeff_abs_le_of_sup_Icc`: polynomial coefficient bound from
  `L^∞([0, 1])`.
- `Papers.arxiv_2508_21128.diffPolySupConst`,
  `Papers.arxiv_2508_21128.diffPoly_sup_sub_const_le`: Step-1 lag-`D` differenced trend
  recovery bridge bounding `sup_{z ∈ [0, 1]} |P(z) - P(0)|` under `c_D * n ≤ D ≤ n / 2`.
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory Polynomial ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Setting 3: Final Anomaly Localization and Estimation (`Propositions 5–6`) -/

section Setting3Anomaly

private lemma three_mul_kappa_le_of_min_len {n d : ℕ} {A : AnomalyPartition n} {μ : Fin A.K → ℝ}
    {C₁ σ₀ δ deltaTilde : ℝ} (hseg : SegmentLengthTrendAssump A μ σ₀ δ deltaTilde n)
    (hlog1 : 1 ≤ Real.log n) (hlog_tilde : 4 * C₁ ≤ (Real.log n) ^ deltaTilde) (j : Fin A.K)
    (hmin_len : 3 * 4 ^ (d + 1) ≤ A.stop j - A.start j ∧
      3 * 4 ^ (d + 1) ≤ A.gapStop j.1 - A.gapStart j.1 ∧
      3 * 4 ^ (d + 1) ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1)) :
    let κ_j := kappaBoundNat C₁ σ₀ (μ j) δ n d
    3 * κ_j ≤ A.stop j - A.start j ∧
      3 * κ_j ≤ A.gapStop j.1 - A.gapStart j.1 ∧
      3 * κ_j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1) := by
  intro κ_j
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  let S : ℝ := (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde)
  have hx_le : C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ) ≤ S / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hlog_tilde
      (by positivity : 0 ≤ (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ))
    have hS_eq : S = (Real.log n) ^ deltaTilde *
        ((σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ)) := by
      dsimp only [S]; rw [show 1 + δ + deltaTilde = (1 + δ) + deltaTilde by ring,
        Real.rpow_add hlog0]; ring
    linarith only [hmul, hS_eq]
  have hκ_cast : (κ_j : ℝ) = kappaBound C₁ σ₀ (μ j) δ n d := kappaBoundNat_cast_eq _ _ _ _ _ _
  rcases max_choice ((⌈C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ)⌉ : ℤ) : ℝ)
      ((4 ^ (d + 1) : ℕ) : ℝ) with hmax | hmax
  · have hmax_ge : ((4 ^ (d + 1) : ℕ) : ℝ) ≤
        ((⌈C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ)⌉ : ℤ) : ℝ) := by
      rw [← hmax]; exact le_max_right _ _
    have h4_le : (4 : ℝ) ≤ ((4 ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_succ']; exact Nat.le_mul_of_pos_right 4 (by positivity) :
        4 ≤ 4 ^ (d + 1))
    have hlt := Int.ceil_lt_add_one (C₁ * (σ₀ ^ 2 / μ j ^ 2) * (Real.log n) ^ (1 + δ))
    have hS12 : (12 : ℝ) ≤ S := by linarith only [h4_le, hmax_ge, hlt, hx_le]
    have h3κ_le_S : (3 * κ_j : ℝ) ≤ S := by
      rw [hκ_cast, kappaBound_def, hmax]; linarith only [hlt, hx_le, hS12]
    have hb : ∀ N : ℕ, S ≤ (N : ℝ) → 3 * κ_j ≤ N := fun N hN ↦
      (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h3κ_le_S.trans hN)
    exact ⟨hb _ (by rw [Nat.cast_sub (A.lt_of j).le]; exact hseg.hlen j),
      hb _ (by rw [Nat.cast_sub (A.gapStart_le_gapStop j.2.le)]; exact hseg.hgap_left j),
      hb _ (by rw [Nat.cast_sub (A.gapStart_le_gapStop (by omega))]; exact hseg.hgap_right j)⟩
  · have hκ_eq : κ_j = 4 ^ (d + 1) := by
      exact_mod_cast (by rw [hκ_cast, kappaBound_def, hmax] : (κ_j : ℝ) = ((4 ^ (d + 1) : ℕ) : ℝ))
    rw [hκ_eq]
    exact hmin_len

private lemma signal_const_on_seg_of_endpoints {n : ℕ} (A Ahat : AnomalyPartition n)
    (μ : Fin A.K → ℝ) (μhat : Fin Ahat.K → ℝ) {S_pts : Finset ℕ}
    (hA_s : ∀ k, A.start k ∈ S_pts) (hA_e : ∀ k, A.stop k ∈ S_pts)
    (hAh_s : ∀ k, Ahat.start k ∈ S_pts) (hAh_e : ∀ k, Ahat.stop k ∈ S_pts)
    {u v : ℕ} (huv : ∀ p ∈ S_pts, p ≤ u ∨ v ≤ p) :
    ∃ c : ℝ, ∀ l ∈ segSet n u v, A.signal μ l - Ahat.signal μhat l = c := by
  by_cases hne : (segSet n u v).Nonempty
  · obtain ⟨l₀, hl₀⟩ := hne
    refine ⟨A.signal μ l₀ - Ahat.signal μhat l₀, fun l hl ↦ ?_⟩
    rw [mem_segSet] at hl hl₀
    have hpt_A : ∀ (B : AnomalyPartition n) (ν : Fin B.K → ℝ)
        (hs : ∀ k, B.start k ∈ S_pts) (he : ∀ k, B.stop k ∈ S_pts),
        B.signal ν l = B.signal ν l₀ := fun B ν hs he ↦ by
      rw [AnomalyPartition.signal_def, AnomalyPartition.signal_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : B.start k ≤ l.1 ↔ B.start k ≤ l₀.1 := by
        rcases huv _ (hs k) with hle | hge <;> omega
      have h2 : l.1 < B.stop k ↔ l₀.1 < B.stop k := by
        rcases huv _ (he k) with hle | hge <;> omega
      simp [h1, h2]
    rw [hpt_A A μ hA_s hA_e, hpt_A Ahat μhat hAh_s hAh_e]
  · exact ⟨0, fun l hl ↦ absurd ⟨l, hl⟩ hne⟩

private lemma sum_segSet_eq_range_of_mono {n : ℕ} (f : Fin n → ℝ) (N : ℕ) (b : ℕ → ℕ)
    (hb_mono : ∀ r < N, b r ≤ b (r + 1)) :
    ∑ l ∈ segSet n (b 0) (b N), f l =
      ∑ r ∈ Finset.range N, ∑ l ∈ segSet n (b r) (b (r + 1)), f l := by
  induction N with
  | zero => rw [segSet_empty_of_le n le_rfl]; simp
  | succ N ih =>
    have h0N : b 0 ≤ b N := by
      have hsub : ∀ j ≤ N, b 0 ≤ b j := fun j ↦ by
        induction j with
        | zero => intro _; exact le_rfl
        | succ k ihk => intro hk; exact (ihk (by omega)).trans (hb_mono k (by omega))
      exact hsub N le_rfl
    rw [segSet_union_segSet n h0N (hb_mono N (Nat.lt_succ_self N)),
      Finset.sum_union (disjoint_segSet n (b 0) (b N) (b (N + 1))),
      ih (fun r hr ↦ hb_mono r (by omega)), Finset.sum_range_succ]

/-- Uniform finite-sample guarantee for **Setting 3** (`Propositions 5–6`): on a single measurable
event `E_ok` of probability at least `1 - n⁻¹`, **every** polynomial `R` of degree `≤ d_max` with
`∑ R^2 ≤ C₁₉ σ₀^2 log n`, **every** `W` with `∑ W^2 ≤ C₆ σ₀^2 log n`, and **every**
`sigmaHat ∈ [C₄ σ₀, C₅ σ₀]` satisfy both `anoms.1 ∈ goodAnomalySet A κ` and
`∑ i, (Ahat i - A.signal μ i)^2 ≤ (48 * A.K * C₁₃ + 12 * C₁₉ + 12 * C₆) * σ₀^2 * log n`. -/
theorem proposition_goodFinalAnomaly_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn3 : 3 ≤ n) (model : STADNoiseModel P n)
    (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (d_max : ℕ)
    {C₁ C₄ C₅ C₁₉ C₆ lamColl δ deltaTilde : ℝ}
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₁₉ : 0 ≤ C₁₉) (hC₆ : 0 ≤ C₆)
    (hlam : 0 < lamColl) (hδ : 0 < δ) (_hdeltaTilde : 0 < deltaTilde)
    (hseg : SegmentLengthTrendAssump A μ model.σ₀ δ deltaTilde n)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst d_max ≤ C₁)
    (hlog_tilde : 4 * C₁ ≤ (Real.log n) ^ deltaTilde)
    (hmin_len : ∀ j : Fin A.K,
      3 * 4 ^ (d_max + 1) ≤ A.stop j - A.start j ∧
      3 * 4 ^ (d_max + 1) ≤ A.gapStop j.1 - A.gapStart j.1 ∧
      3 * 4 ^ (d_max + 1) ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1))
    (hlogδ : diffCostsLogDeltaThresh A.K 0 (18 * ((d_max : ℝ) + 2)) C₁₉ C₄ C₅ C₆ lamColl model.σ₀ ≤
      (Real.log n) ^ δ) :
    let C₁₃ : ℝ := 18 * ((d_max : ℝ) + 2)
    ∃ E_ok : Set Ω, MeasurableSet E_ok ∧ 1 - (n : ℝ)⁻¹ ≤ P.real E_ok ∧
      ∀ ω ∈ E_ok, ∀ (R W : Fin n → ℝ),
        (∃ γ : Fin (d_max + 1) → ℝ, ∀ l : Fin n,
          R l = ∑ j : Fin (d_max + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ)) →
        (∑ l : Fin n, R l ^ 2 ≤ C₁₉ * model.σ₀ ^ 2 * Real.log n) →
        (∑ l : Fin n, W l ^ 2 ≤ C₆ * model.σ₀ ^ 2 * Real.log n) →
        ∀ (sigmaHat : ℝ), C₄ * model.σ₀ ≤ sigmaHat → sigmaHat ≤ C₅ * model.σ₀ →
        let Y : Fin n → ℝ := fun l ↦ A.signal μ l + R l + W l + model.ε ω l
        let anoms := capaMinimizer Y lamColl δ sigmaHat n
        anoms.1 ∈ goodAnomalySet A (fun j ↦ kappaBound C₁ model.σ₀ (μ j) δ n d_max) ∧
        ∑ i : Fin n, (estimatedAnomalyVector Y anoms.1 anoms.2 ∅ i - A.signal μ i) ^ 2 ≤
          (48 * (A.K : ℝ) * C₁₃ + 12 * C₁₉ + 12 * C₆) * model.σ₀ ^ 2 * Real.log n := by
  intro C₁₃
  have hn0 : 0 < n := by omega
  have hlog1 : 1 ≤ Real.log n := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    simpa [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])).le
  have hlog0 : 0 < Real.log n := by linarith only [hlog1]
  have hC₁₃ : 0 ≤ C₁₃ := by dsimp [C₁₃]; positivity
  have hσ₀ := model.hσ₀
  let X_max := trendDesignMatrix n d_max
  let E_ok : Set Ω := ⋂ a : Fin (n + 1), ⋂ b : Fin (n + 1),
    {ω | noiseProjQuad X_max (segSet n a.1 b.1) (model.ε ω) ≤ C₁₃ * model.σ₀ ^ 2 * Real.log n}
  have hE_meas : MeasurableSet E_ok := MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ by
    simp_rw [noiseProjQuad_def]
    exact measurableSet_le (((continuous_norm.comp
      (colSpan X_max (segSet n a.1 b.1)).starProjection.continuous).pow 2).measurable.comp
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun l ↦ model.hmeas l.1))) measurable_const
  have hE_eq : E_ok = {ω | ∀ S : Finset (Fin n), (∃ a b, S = segSet n a b) →
      noiseProjQuad X_max S (model.ε ω) ≤ C₁₃ * model.σ₀ ^ 2 * Real.log n} := by
    ext ω; constructor
    · rintro hω S ⟨a, b, rfl⟩
      have hseg_eq : segSet n a b = segSet n (min a n) (min b n) := by
        ext l; simp only [mem_segSet]; omega
      rw [hseg_eq]
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hω ⟨min a n, by omega⟩) ⟨min b n, by omega⟩
    · intro hω
      refine Set.mem_iInter.mpr fun a ↦ Set.mem_iInter.mpr fun b ↦ hω _ ⟨a.1, b.1, rfl⟩
  have hE_prob : 1 - (n : ℝ)⁻¹ ≤ P.real E_ok := by
    have hnl := lemma_noiseLin_bound_direct hn3 model X_max
    have hC₁₃_eq : 18 * ((Fintype.card (Fin (d_max + 1)) : ℝ) + 1) = C₁₃ := by
      simp [Fintype.card_fin, C₁₃]; ring
    rwa [hC₁₃_eq, ← hE_eq] at hnl
  refine ⟨E_ok, hE_meas, hE_prob, fun ω hω R W hR_poly hR_sum hW_sum sigmaHat hσ_lo hσ_hi ↦ ?_⟩
  rw [hE_eq] at hω
  let Y : Fin n → ℝ := fun l ↦ A.signal μ l + R l + W l + model.ε ω l
  let anoms := capaMinimizer Y lamColl δ sigmaHat n
  have hκ_gaps : ∀ j : Fin A.K,
      let κ_j := kappaBoundNat C₁ model.σ₀ (μ j) δ n d_max
      3 * κ_j ≤ A.stop j - A.start j ∧
        3 * κ_j ≤ A.gapStop j.1 - A.gapStart j.1 ∧
        3 * κ_j ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1) :=
    fun j ↦ three_mul_kappa_le_of_min_len hseg hlog1 hlog_tilde j (hmin_len j)
  have hgood : anoms.1 ∈ goodAnomalySet A (fun j ↦ kappaBound C₁ model.σ₀ (μ j) δ n d_max) := by
    by_contra hnotB
    have hTtilde_err : ∑ l : Fin n, ((0 : Fin n → ℝ) l - R l) ^ 2 ≤
        C₁₉ * model.σ₀ ^ 2 * Real.log n := by
      simpa using hR_sum
    have hdiff := lemma_differenceCosts hn0 X_max (const_mem_colSpan_trend n d_max)
      (poly_mem_colSpan_trend n d_max) (trendDesignMatrix_mulVec_exists_poly_le le_rfl)
      (T_hat := (0 : Fin n → ℝ)) (T_tilde := (0 : Fin n → ℝ))
      hσ₀ hC₄_pos hC₅_ge hσ_lo hσ_hi hC₁₃ hC₁₉ hC₆ hlam hδ hC₁ hlog1 hlogδ
      (fun _ ↦ rfl) hR_poly ⟨0, fun _ ↦ by simp⟩ ⟨0, fun _ ↦ by simp⟩
      hTtilde_err hW_sum hω hseg.hμ_ne hκ_gaps anoms.2 hnotB
    have hmin := capaMinimizer_le Y lamColl δ sigmaHat n A μ
    simp only [sub_zero, Nat.cast_zero, zero_mul] at hdiff
    linarith only [hdiff, hmin]
  refine ⟨hgood, ?_⟩
  rw [estimatedAnomalyVector_empty_point]
  obtain ⟨hK_eq, _⟩ := (mem_goodAnomalySet_iff A _ anoms.1).mp hgood
  have hSL : 0 ≤ model.σ₀ ^ 2 * Real.log n := mul_nonneg (sq_nonneg _) hlog0.le
  rcases Nat.eq_zero_or_pos A.K with hK0 | hK_pos
  · have hK0' : anoms.1.K = 0 := hK_eq.trans hK0
    have hzero : ∀ i : Fin n, anoms.1.signal anoms.2 i - A.signal μ i = 0 := fun i ↦ by
      have ha1 : ¬ anoms.1.mem i := fun hm ↦ by
        obtain ⟨k, _⟩ := (anoms.1.mem_def i).mp hm; exact Fin.elim0 (hK0' ▸ k)
      have ha2 : ¬ A.mem i := fun hm ↦ by
        obtain ⟨k, _⟩ := (A.mem_def i).mp hm; exact Fin.elim0 (hK0 ▸ k)
      rw [anoms.1.signal_of_not_mem _ ha1, A.signal_of_not_mem _ ha2, sub_self]
    have hsum0 : ∑ i : Fin n, (anoms.1.signal anoms.2 i - A.signal μ i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hzero i]; ring
    rw [hsum0]
    positivity
  · let Δ : Fin n → ℝ := fun i ↦ A.signal μ i - anoms.1.signal anoms.2 i
    let S_norm2 : ℝ := ∑ i : Fin n, Δ i ^ 2
    have hS_nn : 0 ≤ S_norm2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (Δ i)
    let S_pts : Finset ℕ :=
      Finset.univ.image (fun k : Fin A.K ↦ A.start k) ∪
      Finset.univ.image (fun k : Fin A.K ↦ A.stop k) ∪
      Finset.univ.image (fun k : Fin anoms.1.K ↦ anoms.1.start k) ∪
      Finset.univ.image (fun k : Fin anoms.1.K ↦ anoms.1.stop k)
    have hS_pts_le : S_pts.card ≤ 4 * A.K := by
      have hc1 : (Finset.univ.image (fun k : Fin A.K ↦ A.start k)).card ≤ A.K :=
        (Finset.card_image_le).trans (by simp)
      have hc2 : (Finset.univ.image (fun k : Fin A.K ↦ A.stop k)).card ≤ A.K :=
        (Finset.card_image_le).trans (by simp)
      have hc3 : (Finset.univ.image (fun k : Fin anoms.1.K ↦ anoms.1.start k)).card ≤ A.K :=
        (Finset.card_image_le).trans (by simp [hK_eq])
      have hc4 : (Finset.univ.image (fun k : Fin anoms.1.K ↦ anoms.1.stop k)).card ≤ A.K :=
        (Finset.card_image_le).trans (by simp [hK_eq])
      have hu12 := Finset.card_union_le
        (Finset.univ.image (fun k : Fin A.K ↦ A.start k))
        (Finset.univ.image (fun k : Fin A.K ↦ A.stop k))
      have hu34 := Finset.card_union_le
        ((Finset.univ.image (fun k : Fin A.K ↦ A.start k)) ∪
          Finset.univ.image (fun k : Fin A.K ↦ A.stop k))
        (Finset.univ.image (fun k : Fin anoms.1.K ↦ anoms.1.start k))
      have hu14 := Finset.card_union_le
        (((Finset.univ.image (fun k : Fin A.K ↦ A.start k)) ∪
          Finset.univ.image (fun k : Fin A.K ↦ A.stop k)) ∪
          Finset.univ.image (fun k : Fin anoms.1.K ↦ anoms.1.start k))
        (Finset.univ.image (fun k : Fin anoms.1.K ↦ anoms.1.stop k))
      dsimp only [S_pts]; omega
    have hA_s : ∀ k, A.start k ∈ S_pts := fun k ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    have hA_e : ∀ k, A.stop k ∈ S_pts := fun k ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    have hAh_s : ∀ k, anoms.1.start k ∈ S_pts := fun k ↦
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have hAh_e : ∀ k, anoms.1.stop k ∈ S_pts := fun k ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hS_pos : 0 < S_pts.card :=
      Finset.card_pos.mpr ⟨A.start ⟨0, hK_pos⟩, hA_s ⟨0, hK_pos⟩⟩
    let s : Fin S_pts.card ↪o ℕ := S_pts.orderEmbOfFin rfl
    have hs_mem : ∀ r : Fin S_pts.card, s r ∈ S_pts := fun r ↦
      Finset.orderEmbOfFin_mem S_pts rfl r
    have hmem_of_s : ∀ p ∈ S_pts, ∃ r : Fin S_pts.card, s r = p := fun p hp ↦ by
      have : p ∈ Set.range s := by rw [Finset.range_orderEmbOfFin]; exact hp
      exact this
    let a₀ := s ⟨0, hS_pos⟩
    let a_last := s ⟨S_pts.card - 1, Nat.sub_lt hS_pos zero_lt_one⟩
    have ha_le : ∀ p ∈ S_pts, a₀ ≤ p ∧ p ≤ a_last := fun p hp ↦ by
      obtain ⟨r, rfl⟩ := hmem_of_s p hp
      exact ⟨s.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)),
        s.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt r.2))⟩
    have hzero_out : ∀ l : Fin n, l ∉ segSet n a₀ a_last → Δ l = 0 := fun l hl ↦ by
      rw [mem_segSet] at hl
      have hnoA : ¬ A.mem l := fun hm ↦ by
        obtain ⟨k, h1, h2⟩ := (A.mem_def l).mp hm
        have := (ha_le _ (hA_s k)).1; have := (ha_le _ (hA_e k)).2; omega
      have hnoAh : ¬ anoms.1.mem l := fun hm ↦ by
        obtain ⟨k, h1, h2⟩ := (anoms.1.mem_def l).mp hm
        have := (ha_le _ (hAh_s k)).1; have := (ha_le _ (hAh_e k)).2; omega
      dsimp only [Δ]; rw [A.signal_of_not_mem _ hnoA, anoms.1.signal_of_not_mem _ hnoAh, sub_self]
    let s_nat : ℕ → ℕ := fun r ↦ if hr : r < S_pts.card then s ⟨r, hr⟩ else n
    have hs_nat_mono : ∀ r < S_pts.card - 1, s_nat r ≤ s_nat (r + 1) := fun r hr ↦ by
      simp only [s_nat, (by omega : r < S_pts.card), (by omega : r + 1 < S_pts.card), ↓reduceDIte]
      exact s.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))
    have hs_nat_0 : s_nat 0 = a₀ := by
      simp only [s_nat, hS_pos, ↓reduceDIte]; rfl
    have hs_nat_last : s_nat (S_pts.card - 1) = a_last := by
      simp only [s_nat, Nat.sub_lt hS_pos zero_lt_one, ↓reduceDIte]; rfl
    have he_abs : |∑ l : Fin n, model.ε ω l * Δ l| ≤
        Real.sqrt (4 * (A.K : ℝ) * C₁₃ * model.σ₀ ^ 2 * Real.log n) * Real.sqrt S_norm2 := by
      have hsum_seg : ∑ l : Fin n, model.ε ω l * Δ l =
          ∑ r ∈ Finset.range (S_pts.card - 1),
            ∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), model.ε ω l * Δ l := by
        rw [← Finset.sum_subset (Finset.subset_univ (segSet n a₀ a_last)) fun l _ hl ↦ by
          rw [hzero_out l hl, mul_zero], ← hs_nat_0, ← hs_nat_last]
        exact sum_segSet_eq_range_of_mono (fun l ↦ model.ε ω l * Δ l) (S_pts.card - 1) s_nat
          hs_nat_mono
      have hpiece : ∀ r ∈ Finset.range (S_pts.card - 1),
          |∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), model.ε ω l * Δ l| ≤
            Real.sqrt (C₁₃ * model.σ₀ ^ 2 * Real.log n) *
              Real.sqrt (∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), Δ l ^ 2) := by
        intro r hr
        have hr' : r < S_pts.card - 1 := Finset.mem_range.mp hr
        have hr0 : r < S_pts.card := by omega
        have hr1 : r + 1 < S_pts.card := by omega
        have huv : ∀ p ∈ S_pts, p ≤ s ⟨r, hr0⟩ ∨ s ⟨r + 1, hr1⟩ ≤ p := fun p hp ↦ by
          obtain ⟨q, hq⟩ := hmem_of_s p hp; rw [← hq]
          rcases le_or_gt q.1 r with hqr | hqr
          · exact Or.inl (s.monotone (Fin.mk_le_mk.mpr hqr))
          · exact Or.inr (s.monotone (Fin.mk_le_mk.mpr hqr))
        obtain ⟨c, hc⟩ := signal_const_on_seg_of_endpoints A anoms.1 μ anoms.2
          hA_s hA_e hAh_s hAh_e huv
        have hs_eq0 : s_nat r = s ⟨r, hr0⟩ := by simp only [s_nat, hr0, ↓reduceDIte]
        have hs_eq1 : s_nat (r + 1) = s ⟨r + 1, hr1⟩ := by simp only [s_nat, hr1, ↓reduceDIte]
        let I_r := segSet n (s_nat r) (s_nat (r + 1))
        have hmem_col : WithLp.toLp 2 (fun l : I_r ↦ Δ l.1) ∈ colSpan X_max I_r := by
          have hfun : (fun l : I_r ↦ Δ l.1) = (fun _ : I_r ↦ c) := funext fun l ↦
            hc l.1 (hs_eq0 ▸ hs_eq1 ▸ l.2)
          rw [hfun]; exact const_mem_colSpan_trend n d_max I_r c
        have hbs := abs_sum_mul_le_sqrt_noiseProjQuad X_max I_r hmem_col (model.ε ω)
        have hnoise_r : Real.sqrt (noiseProjQuad X_max I_r (model.ε ω)) ≤
            Real.sqrt (C₁₃ * model.σ₀ ^ 2 * Real.log n) :=
          Real.sqrt_le_sqrt (hω I_r ⟨_, _, rfl⟩)
        exact hbs.trans (mul_le_mul_of_nonneg_right hnoise_r (Real.sqrt_nonneg _))
      have htri := (Finset.abs_sum_le_sum_abs _ (Finset.range (S_pts.card - 1))).trans
        (Finset.sum_le_sum hpiece)
      rw [← hsum_seg] at htri
      rw [← Finset.mul_sum] at htri
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (S_pts.card - 1))
        (fun _ ↦ (1 : ℝ)) fun r ↦
          Real.sqrt (∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), Δ l ^ 2)
      have hsum_congr : (∑ r ∈ Finset.range (S_pts.card - 1),
            Real.sqrt (∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), Δ l ^ 2)) ^ 2 ≤
          (4 * (A.K : ℝ)) * S_norm2 := by
        have hrew : ∑ r ∈ Finset.range (S_pts.card - 1),
              Real.sqrt (∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), Δ l ^ 2) =
            ∑ r ∈ Finset.range (S_pts.card - 1), (1 : ℝ) *
              Real.sqrt (∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), Δ l ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm
        rw [hrew]; refine hcs.trans ?_
        have h1 : ∑ _r ∈ Finset.range (S_pts.card - 1), (1 : ℝ) ^ 2 ≤ 4 * (A.K : ℝ) := by
          simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : S_pts.card - 1 ≤ 4 * A.K)
        have h2 : ∑ r ∈ Finset.range (S_pts.card - 1),
              (Real.sqrt (∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), Δ l ^ 2)) ^ 2 ≤
            S_norm2 := by
          have hsum_eq : ∑ r ∈ Finset.range (S_pts.card - 1),
                (Real.sqrt (∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), Δ l ^ 2)) ^ 2 =
              ∑ l ∈ segSet n a₀ a_last, Δ l ^ 2 := by
            have heq := sum_segSet_eq_range_of_mono (fun l ↦ Δ l ^ 2) (S_pts.card - 1) s_nat
              hs_nat_mono
            rw [hs_nat_0, hs_nat_last] at heq
            rw [heq]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            exact Real.sq_sqrt (Finset.sum_nonneg fun l _ ↦ sq_nonneg (Δ l))
          rw [hsum_eq]; exact Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg (Δ l)
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      have hsqrt_le : ∑ r ∈ Finset.range (S_pts.card - 1),
            Real.sqrt (∑ l ∈ segSet n (s_nat r) (s_nat (r + 1)), Δ l ^ 2) ≤
          Real.sqrt (4 * (A.K : ℝ) * S_norm2) :=
        Real.le_sqrt_of_sq_le hsum_congr
      refine htri.trans ((mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      rw [show C₁₃ * model.σ₀ ^ 2 * Real.log n * (4 * (A.K : ℝ) * S_norm2) =
          (4 * (A.K : ℝ) * C₁₃ * model.σ₀ ^ 2 * Real.log n) * S_norm2 by ring,
        Real.sqrt_mul (by positivity)]
    have hR_abs : |∑ l : Fin n, R l * Δ l| ≤
        Real.sqrt (C₁₉ * model.σ₀ ^ 2 * Real.log n) * Real.sqrt S_norm2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) R Δ
      have hsq := hcs.trans (mul_le_mul_of_nonneg_right hR_sum hS_nn)
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul (by positivity) S_norm2)
    have hW_abs : |∑ l : Fin n, W l * Δ l| ≤
        Real.sqrt (C₆ * model.σ₀ ^ 2 * Real.log n) * Real.sqrt S_norm2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) W Δ
      have hsq := hcs.trans (mul_le_mul_of_nonneg_right hW_sum hS_nn)
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul (by positivity) S_norm2)
    have hmin_le := capaMinimizer_le Y lamColl δ sigmaHat n A μ
    have hss_le : ∑ l : Fin n, (Y l - anoms.1.signal anoms.2 l) ^ 2 ≤
        ∑ l : Fin n, (Y l - A.signal μ l) ^ 2 := by
      dsimp only [anoms] at hmin_le ⊢
      rw [capaCost_def, capaCost_def, hK_eq] at hmin_le; linarith only [hmin_le]
    have hexp_lhs : ∑ l : Fin n, (Y l - anoms.1.signal anoms.2 l) ^ 2 =
        (∑ l : Fin n, (Y l - A.signal μ l) ^ 2) + S_norm2 +
          2 * ((∑ l : Fin n, model.ε ω l * Δ l) +
            (∑ l : Fin n, R l * Δ l) + (∑ l : Fin n, W l * Δ l)) := by
      dsimp only [S_norm2]
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [Y, Δ]; ring
    have hquad_le : S_norm2 ≤ 2 * (Real.sqrt (4 * (A.K : ℝ) * C₁₃ * model.σ₀ ^ 2 * Real.log n) +
        Real.sqrt (C₁₉ * model.σ₀ ^ 2 * Real.log n) +
        Real.sqrt (C₆ * model.σ₀ ^ 2 * Real.log n)) * Real.sqrt S_norm2 := by
      have h1 := (abs_le.mp he_abs).1
      have h2 := (abs_le.mp hR_abs).1
      have h3 := (abs_le.mp hW_abs).1
      linarith only [hss_le, hexp_lhs, h1, h2, h3]
    have hsqrt_S_le : Real.sqrt S_norm2 ≤ 2 *
        (Real.sqrt (4 * (A.K : ℝ) * C₁₃ * model.σ₀ ^ 2 * Real.log n) +
        Real.sqrt (C₁₉ * model.σ₀ ^ 2 * Real.log n) +
        Real.sqrt (C₆ * model.σ₀ ^ 2 * Real.log n)) := by
      rcases eq_or_lt_of_le hS_nn with h0 | hpos
      · rw [← h0, Real.sqrt_zero]; positivity
      · have hrt_pos : 0 < Real.sqrt S_norm2 := Real.sqrt_pos.mpr hpos
        conv_lhs at hquad_le => rw [← Real.mul_self_sqrt hS_nn]
        exact le_of_mul_le_mul_right hquad_le hrt_pos
    have hsq3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := fun x y z ↦ by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have hS_final : S_norm2 ≤ (48 * (A.K : ℝ) * C₁₃ + 12 * C₁₉ + 12 * C₆) *
        model.σ₀ ^ 2 * Real.log n := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg S_norm2) hsqrt_S_le 2
      rw [Real.sq_sqrt hS_nn, mul_pow] at hsq
      have h3 := hsq3 (Real.sqrt (4 * (A.K : ℝ) * C₁₃ * model.σ₀ ^ 2 * Real.log n))
        (Real.sqrt (C₁₉ * model.σ₀ ^ 2 * Real.log n))
        (Real.sqrt (C₆ * model.σ₀ ^ 2 * Real.log n))
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)] at h3
      linarith only [hsq, h3]
    have hsym : ∑ i : Fin n, (anoms.1.signal anoms.2 i - A.signal μ i) ^ 2 = S_norm2 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [Δ]; ring
    linarith only [hsym, hS_final]

private lemma eventually_setting3_event {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (K_bound P_per : ℕ) [NeZero P_per]
    (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ) (Q : ℕ) (R W : ∀ n, Fin n → ℝ)
    (sigmaHat : ℕ → ℝ) {C₁ C₄ C₅ C₁₉ C₆ lamColl δ deltaTilde : ℝ}
    (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₁₉ : 0 ≤ C₁₉) (hC₆ : 0 ≤ C₆)
    (hlam : 0 < lamColl) (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst Q ≤ C₁)
    (hseg : ∀ᶠ n in Filter.atTop, SegmentLengthTrendAssump (A n) (μ n) (model n).σ₀ δ deltaTilde n)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A n).K,
      3 * 4 ^ (Q + 1) ≤ (A n).stop j - (A n).start j ∧
      3 * 4 ^ (Q + 1) ≤ (A n).gapStop j.1 - (A n).gapStart j.1 ∧
      3 * 4 ^ (Q + 1) ≤ (A n).gapStop (j.1 + 1) - (A n).gapStart (j.1 + 1))
    (hset : ∀ᶠ n in Filter.atTop,
      AnomalySetting (P := P_per) (Q := Q) (R n) (W n) (model n).σ₀ (sigmaHat n) C₄ C₅ C₁₉ C₆) :
    let C₁₃ : ℝ := 18 * ((Q : ℝ) + 2)
    let C_fin : ℝ := 48 * (K_bound : ℝ) * C₁₃ + 12 * C₁₉ + 12 * C₆ + 1
    0 < C_fin ∧ ∀ᶠ n : ℕ in Filter.atTop,
      1 - (n : ℝ)⁻¹ ≤ (P n).real {ω |
        let Y : Fin n → ℝ := fun l ↦ (A n).signal (μ n) l + R n l + W n l + (model n).ε ω l
        let anoms := capaMinimizer Y lamColl δ (sigmaHat n) n
        anoms.1 ∈ goodAnomalySet (A n) (fun j ↦ kappaBound C₁ (model n).σ₀ (μ n j) δ n Q) ∧
        ∑ i : Fin n, (estimatedAnomalyVector Y anoms.1 anoms.2 ∅ i - (A n).signal (μ n) i) ^ 2 ≤
          C_fin * (model n).σ₀ ^ 2 * Real.log n} := by
  intro C₁₃ C_fin
  have hC₁₃ : 0 ≤ C₁₃ := by dsimp [C₁₃]; positivity
  have hC_fin : 0 < C_fin := by dsimp [C_fin]; positivity
  have hlogδ_thr : ∀ᶠ n : ℕ in Filter.atTop,
      diffCostsLogDeltaThresh K_bound 0 C₁₃ C₁₉ C₄ C₅ C₆ lamColl 1 ≤ (Real.log n) ^ δ :=
    (((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlogt_thr : ∀ᶠ n : ℕ in Filter.atTop, 4 * C₁ ≤ (Real.log n) ^ deltaTilde :=
    (((tendsto_rpow_atTop hdeltaTilde).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨hC_fin, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3, hK, hseg, hmin_len, hset,
    hlogt_thr, hlogδ_thr] with n hn3 hnK hnseg hnmin hnset hnlt hnlδ
  have hlogδ_n : diffCostsLogDeltaThresh (A n).K 0 C₁₃ C₁₉ C₄ C₅ C₆ lamColl (model n).σ₀ ≤
      (Real.log n) ^ δ := by
    have hK_m := diffCostsLogDeltaThresh_mono_K hnK 0 (C₁₃ := C₁₃) (C₁₄ := C₁₉) (C₅ := C₅)
      (C₆ := C₆) (σ₀ := (model n).σ₀) hlam hC₄_pos
    have hσ_m : diffCostsLogDeltaThresh K_bound 0 C₁₃ C₁₉ C₄ C₅ C₆ lamColl (model n).σ₀ ≤
        diffCostsLogDeltaThresh K_bound 0 C₁₃ C₁₉ C₄ C₅ C₆ lamColl 1 := by
      rw [diffCostsLogDeltaThresh_def, diffCostsLogDeltaThresh_def]; simp
    exact hK_m.trans (hσ_m.trans hnlδ)
  obtain ⟨E_ok, _, hE_prob, hE_body⟩ := proposition_goodFinalAnomaly_uniform hn3 (model n)
    (A n) (μ n) Q hC₄_pos hC₅_ge hC₁₉ hC₆ hlam hδ hdeltaTilde hnseg hC₁ hnlt hnmin hlogδ_n
  refine hE_prob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  obtain ⟨β, hR_eq⟩ := hnset.hR_poly
  have hR_poly : ∃ γ : Fin (Q + 1) → ℝ, ∀ l : Fin n,
      R n l = ∑ j : Fin (Q + 1), γ j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
    rw [hR_eq]; exact trendDesignMatrix_mulVec_exists_poly_le le_rfl β
  obtain ⟨hgood, herr⟩ := hE_body ω hω (R n) (W n) hR_poly hnset.hR_sum hnset.hW_sum
    (sigmaHat n) hnset.hσ₀_bounds.1 hnset.hσ₀_bounds.2
  refine ⟨hgood, herr.trans ?_⟩
  have hSL : 0 ≤ (model n).σ₀ ^ 2 * Real.log n := mul_nonneg (sq_nonneg _)
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
  have hC_le : 48 * ((A n).K : ℝ) * C₁₃ + 12 * C₁₉ + 12 * C₆ ≤ C_fin := by
    have hKr : ((A n).K : ℝ) ≤ (K_bound : ℝ) := Nat.cast_le.mpr hnK
    dsimp only [C_fin]; nlinarith
  dsimp only [C₁₃] at hC_le
  rw [mul_assoc _ ((model n).σ₀ ^ 2), mul_assoc C_fin]
  exact mul_le_mul_of_nonneg_right hC_le hSL

/-- Asymptotic **Proposition 5**: under
`Setting 3`, `P_n(Â_n ∈ goodAnomalySet A_n κ) → 1` as `n → ∞`. -/
theorem proposition_goodFinalAnomalyDetection {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (K_bound P_per : ℕ) [NeZero P_per]
    (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ) (Q : ℕ) (R W : ∀ n, Fin n → ℝ)
    (sigmaHat : ℕ → ℝ) {C₁ C₄ C₅ C₁₉ C₆ lamColl δ deltaTilde : ℝ}
    (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₁₉ : 0 ≤ C₁₉) (hC₆ : 0 ≤ C₆)
    (hlam : 0 < lamColl) (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst Q ≤ C₁)
    (hseg : ∀ᶠ n in Filter.atTop, SegmentLengthTrendAssump (A n) (μ n) (model n).σ₀ δ deltaTilde n)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A n).K,
      3 * 4 ^ (Q + 1) ≤ (A n).stop j - (A n).start j ∧
      3 * 4 ^ (Q + 1) ≤ (A n).gapStop j.1 - (A n).gapStart j.1 ∧
      3 * 4 ^ (Q + 1) ≤ (A n).gapStop (j.1 + 1) - (A n).gapStart (j.1 + 1))
    (hset : ∀ᶠ n in Filter.atTop,
      AnomalySetting (P := P_per) (Q := Q) (R n) (W n) (model n).σ₀ (sigmaHat n) C₄ C₅ C₁₉ C₆) :
    Filter.Tendsto (fun n ↦ (P n).real {ω |
      let Y : Fin n → ℝ := fun l ↦ (A n).signal (μ n) l + R n l + W n l + (model n).ε ω l
      (capaMinimizer Y lamColl δ (sigmaHat n) n).1 ∈
        goodAnomalySet (A n) (fun j ↦ kappaBound C₁ (model n).σ₀ (μ n j) δ n Q)})
      Filter.atTop (𝓝 1) := by
  obtain ⟨_, h_ev⟩ := eventually_setting3_event P model K_bound P_per A μ Q R W
    sigmaHat hK hC₄_pos hC₅_ge hC₁₉ hC₆ hlam hδ hdeltaTilde hC₁ hseg
    hmin_len hset
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [h_ev] with n hn
  exact hn.trans (measureReal_mono (fun ω hω ↦ hω.1) (measure_ne_top _ _))

/-- Asymptotic **Proposition 6**: under
`Setting 3`, there exists `C_fin > 0` such that `P_n(‖Â_n - A_n‖₂² ≤ C_fin σ₀² log n) → 1`
as `n → ∞`. -/
theorem proposition_goodFinalAnomalyEstimate {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (K_bound P_per : ℕ) [NeZero P_per]
    (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ) (Q : ℕ) (R W : ∀ n, Fin n → ℝ)
    (sigmaHat : ℕ → ℝ) {C₁ C₄ C₅ C₁₉ C₆ lamColl δ deltaTilde : ℝ}
    (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound)
    (hC₄_pos : 0 < C₄) (hC₅_ge : C₄ ≤ C₅) (hC₁₉ : 0 ≤ C₁₉) (hC₆ : 0 ≤ C₆)
    (hlam : 0 < lamColl) (hδ : 0 < δ) (hdeltaTilde : 0 < deltaTilde)
    (hC₁ : (lamColl * C₅ ^ 2 + 2) / missCpConst Q ≤ C₁)
    (hseg : ∀ᶠ n in Filter.atTop, SegmentLengthTrendAssump (A n) (μ n) (model n).σ₀ δ deltaTilde n)
    (hmin_len : ∀ᶠ n in Filter.atTop, ∀ j : Fin (A n).K,
      3 * 4 ^ (Q + 1) ≤ (A n).stop j - (A n).start j ∧
      3 * 4 ^ (Q + 1) ≤ (A n).gapStop j.1 - (A n).gapStart j.1 ∧
      3 * 4 ^ (Q + 1) ≤ (A n).gapStop (j.1 + 1) - (A n).gapStart (j.1 + 1))
    (hset : ∀ᶠ n in Filter.atTop,
      AnomalySetting (P := P_per) (Q := Q) (R n) (W n) (model n).σ₀ (sigmaHat n) C₄ C₅ C₁₉ C₆) :
    ∃ C_fin : ℝ, 0 < C_fin ∧ Filter.Tendsto (fun n ↦ (P n).real {ω |
      let Y : Fin n → ℝ := fun l ↦ (A n).signal (μ n) l + R n l + W n l + (model n).ε ω l
      let anoms := capaMinimizer Y lamColl δ (sigmaHat n) n
      ∑ i : Fin n, (estimatedAnomalyVector Y anoms.1 anoms.2 ∅ i - (A n).signal (μ n) i) ^ 2 ≤
        C_fin * (model n).σ₀ ^ 2 * Real.log n})
      Filter.atTop (𝓝 1) := by
  obtain ⟨hC_fin, h_ev⟩ := eventually_setting3_event P model K_bound P_per A μ Q R W
    sigmaHat hK hC₄_pos hC₅_ge hC₁₉ hC₆ hlam hδ hdeltaTilde hC₁ hseg
    hmin_len hset
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine ⟨_, hC_fin, tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩
  filter_upwards [h_ev] with n hn
  exact hn.trans (measureReal_mono (fun ω hω ↦ hω.2) (measure_ne_top _ _))

end Setting3Anomaly

/-! ### Polynomial `L² → L^∞`, Coefficient, and Lag-`D` Trend Recovery Bridges -/

section PolynomialBridges

private lemma eval_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℝ) (z : ℝ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma finset_sum_coeff' {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℝ) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

/-- Explicit Lagrange basis polynomial at node `k : Fin (d + 1)` with respect to `x`. -/
noncomputable def polyLagrangeBasis {d : ℕ} (x : Fin (d + 1) → ℝ) (k : Fin (d + 1)) :
    Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase k,
    Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))

private lemma natDegree_polyLagrangeBasis_le {d : ℕ} (x : Fin (d + 1) → ℝ) (k : Fin (d + 1)) :
    (polyLagrangeBasis x k).natDegree ≤ d := by
  unfold polyLagrangeBasis
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.univ.erase k,
      (Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).natDegree ≤ 1 := by
    intro j _
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X])
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    simp)

private lemma eval_polyLagrangeBasis_self {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : Function.Injective x) (k : Fin (d + 1)) :
    (polyLagrangeBasis x k).eval (x k) = 1 := by
  unfold polyLagrangeBasis
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_one fun j hj ↦ by
    have hne : x k - x j ≠ 0 := sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hj).symm)
    simp [hne]

private lemma eval_polyLagrangeBasis_of_ne {d : ℕ} (x : Fin (d + 1) → ℝ)
    {k i : Fin (d + 1)} (hik : i ≠ k) :
    (polyLagrangeBasis x k).eval (x i) = 0 := by
  unfold polyLagrangeBasis
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) (by simp)

private lemma poly_eq_sum_lagrangeBasis {d : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ d)
    {x : Fin (d + 1) → ℝ} (hx : Function.Injective x) :
    p = ∑ k : Fin (d + 1), Polynomial.C (p.eval (x k)) * polyLagrangeBasis x k := by
  let q : Polynomial ℝ := ∑ k : Fin (d + 1), Polynomial.C (p.eval (x k)) * polyLagrangeBasis x k
  have hq_deg : q.natDegree ≤ d :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
      (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, zero_add]; exact natDegree_polyLagrangeBasis_le x k))
  have hdiff_deg : (p - q).natDegree < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le p q).trans (max_le hp hq_deg))
      (Nat.lt_succ_self d)
  have heval : ∀ i : Fin (d + 1), (p - q).eval (x i) = 0 := fun i ↦ by
    rw [Polynomial.eval_sub, sub_eq_zero]
    dsimp only [q]; rw [eval_finset_sum']
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, eval_polyLagrangeBasis_self hx i, mul_one]
    · intro k _ hki
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_polyLagrangeBasis_of_ne x hki.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact sub_eq_zero.mp
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q) hx heval hdiff_deg)

/-- Multiplicative constant converting discrete `L²` on `Fin m ⊆ Fin n` (`ρ * n ≤ m`) to
`L^∞([0, 1])` for polynomials of degree at most `d`. -/
noncomputable def polySupOfL2Const (d : ℕ) (ρ : ℝ) : ℝ :=
  ((d : ℝ) + 1) * (4 * ((d : ℝ) + 1) / ρ) ^ d * Real.sqrt (4 * ((d : ℝ) + 1) / ρ)

lemma polySupOfL2Const_pos (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < polySupOfL2Const d ρ := by
  dsimp only [polySupOfL2Const]; positivity

/-- Polynomial `L² → L^∞([0, 1])` interpolation bridge on `Fin m ⊆ Fin n` (`2 * (d + 1) ≤ m`,
`ρ * n ≤ m`). -/
theorem poly_sup_Icc_le_of_sum_sq_le {d m n : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ d)
    {ρ B_sq : ℝ} (hρ : 0 < ρ) (hm : 2 * (d + 1) ≤ m) (hmn : m ≤ n)
    (hρm : ρ * (n : ℝ) ≤ (m : ℝ)) (hB_nn : 0 ≤ B_sq)
    (hsum : ∑ i : Fin m, (p.eval (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 ≤ B_sq) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |p.eval z| ≤ polySupOfL2Const d ρ * Real.sqrt (B_sq / (n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let L' : ℕ := m / (2 * (d + 1))
  have hL'_pos : 0 < L' := Nat.div_pos hm (by positivity)
  have hm_lt : m < 2 * (d + 1) * (L' + 1) :=
    Nat.lt_mul_div_succ m (by positivity : 0 < 2 * (d + 1))
  have hm_le_4L : m ≤ 4 * (d + 1) * L' := by
    have : L' + 1 ≤ 2 * L' := by omega
    nlinarith
  have hL'_lb : (ρ / (4 * ((d : ℝ) + 1))) * (n : ℝ) ≤ (L' : ℝ) := by
    have hmr : (m : ℝ) ≤ 4 * ((d : ℝ) + 1) * (L' : ℝ) := by exact_mod_cast hm_le_4L
    have h4pos : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h4pos]
    nlinarith
  let f : Fin m → ℝ := fun i ↦ (p.eval (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2
  let blk : Fin (d + 1) → Finset (Fin m) := fun k ↦
    Finset.univ.filter fun i : Fin m ↦ 2 * k.1 * L' ≤ i.1 ∧ i.1 < (2 * k.1 + 1) * L'
  have hblk_bound : ∀ k : Fin (d + 1), (2 * k.1 + 1) * L' ≤ m := fun k ↦ by
    have hk : 2 * k.1 + 1 ≤ 2 * (d + 1) := by omega
    exact (Nat.mul_le_mul_right L' hk).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m _)
  have hblk_card : ∀ k : Fin (d + 1), (blk k).card = L' := fun k ↦ by
    have hbij : (blk k).card = (Finset.Ico (2 * k.1 * L') ((2 * k.1 + 1) * L')).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
      · rw [Finset.mem_Ico]; exact (Finset.mem_filter.mp hi).2
      · rw [Finset.mem_Ico] at hj
        exact ⟨⟨j, hj.2.trans_le (hblk_bound k)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    have hadd : (2 * k.1 + 1) * L' = 2 * k.1 * L' + L' := by ring
    rw [hbij, Nat.card_Ico, hadd, Nat.add_sub_cancel_left]
  have hpick : ∀ k : Fin (d + 1), ∃ ik ∈ blk k, ∀ i ∈ blk k, f ik ≤ f i := fun k ↦
    Finset.exists_min_image (blk k) f
      (Finset.card_pos.mp (by rw [hblk_card k]; exact hL'_pos))
  choose idx hidx_mem hidx_min using hpick
  let x : Fin (d + 1) → ℝ := fun k ↦ (((idx k).1 + 1 : ℕ) : ℝ) / (n : ℝ)
  have hgap : ∀ k j : Fin (d + 1), k ≠ j → ρ / (4 * ((d : ℝ) + 1)) ≤ |x k - x j| := fun k j hne ↦ by
    have hk_b := (Finset.mem_filter.mp (hidx_mem k)).2
    have hj_b := (Finset.mem_filter.mp (hidx_mem j)).2
    have hnat : L' ≤ (idx k).1 - (idx j).1 ∨ L' ≤ (idx j).1 - (idx k).1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · refine Or.inr ?_; have hle : 2 * k.1 + 2 ≤ 2 * j.1 := by omega
        have : (2 * k.1 + 1) * L' + L' ≤ 2 * j.1 * L' := by nlinarith
        omega
      · refine Or.inl ?_; have hle : 2 * j.1 + 2 ≤ 2 * k.1 := by omega
        have : (2 * j.1 + 1) * L' + L' ≤ 2 * k.1 * L' := by nlinarith
        omega
    have hdiff : (L' : ℝ) / (n : ℝ) ≤ |x k - x j| := by
      rcases hnat with h | h
      · refine le_trans ?_ (le_abs_self (x k - x j))
        have hr : (L' : ℝ) ≤ ((idx k).1 : ℝ) - ((idx j).1 : ℝ) := by
          have : (idx j).1 + L' ≤ (idx k).1 := by omega
          have hcast : (((idx j).1 + L' : ℕ) : ℝ) ≤ ((idx k).1 : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        dsimp only [x]; rw [← sub_div]; push_cast
        exact div_le_div_of_nonneg_right (by linarith) hn_pos_r.le
      · refine le_trans ?_ (neg_le_abs (x k - x j))
        have hr : (L' : ℝ) ≤ ((idx j).1 : ℝ) - ((idx k).1 : ℝ) := by
          have : (idx k).1 + L' ≤ (idx j).1 := by omega
          have hcast : (((idx k).1 + L' : ℕ) : ℝ) ≤ ((idx j).1 : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        dsimp only [x]; rw [neg_sub, ← sub_div]; push_cast
        exact div_le_div_of_nonneg_right (by linarith) hn_pos_r.le
    exact (le_div_iff₀ hn_pos_r).mpr hL'_lb |>.trans hdiff
  have hx_inj : Function.Injective x := fun k j heq ↦ by
    by_contra hne
    have hg := hgap k j hne; rw [heq, sub_self, abs_zero] at hg
    have : 0 < ρ / (4 * ((d : ℝ) + 1)) := by positivity
    linarith
  have hx_Icc : ∀ k : Fin (d + 1), x k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    dsimp only [x]; refine ⟨by positivity, (div_le_one hn_pos_r).mpr ?_⟩
    exact_mod_cast (by have := (idx k).2; omega : (idx k).1 + 1 ≤ n)
  have hval_bound : ∀ k : Fin (d + 1),
      |p.eval (x k)| ≤ Real.sqrt (4 * ((d : ℝ) + 1) / ρ) * Real.sqrt (B_sq / (n : ℝ)) := fun k ↦ by
    have hL_sum : (L' : ℝ) * (p.eval (x k)) ^ 2 ≤ B_sq := by
      have h1 : ∑ _i ∈ blk k, f (idx k) ≤ ∑ i ∈ blk k, f i :=
        Finset.sum_le_sum fun i hi ↦ hidx_min k i hi
      rw [Finset.sum_const, hblk_card k, nsmul_eq_mul] at h1
      exact h1.trans ((Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _).trans hsum)
    have hL'_pos_r : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'_pos
    have hsq_le : (p.eval (x k)) ^ 2 ≤ (4 * ((d : ℝ) + 1) / ρ) * (B_sq / (n : ℝ)) := by
      have hdiv1 : (p.eval (x k)) ^ 2 ≤ B_sq / (L' : ℝ) := (le_div_iff₀' hL'_pos_r).mpr hL_sum
      have h4pos : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
      have hL_inv : (1 : ℝ) / (L' : ℝ) ≤ 4 * ((d : ℝ) + 1) / (ρ * (n : ℝ)) := by
        have : ρ * (n : ℝ) ≤ 4 * ((d : ℝ) + 1) * (L' : ℝ) := by
          have h_mul := mul_le_mul_of_nonneg_left hL'_lb h4pos.le
          have h_eq : 4 * ((d : ℝ) + 1) * ((ρ / (4 * ((d : ℝ) + 1))) * (n : ℝ)) = ρ * (n : ℝ) := by
            field_simp
          linarith
        rw [div_le_div_iff₀ hL'_pos_r (by positivity)]
        linarith
      refine hdiv1.trans ?_
      rw [div_eq_mul_one_div]
      refine (mul_le_mul_of_nonneg_left hL_inv hB_nn).trans_eq ?_
      ring
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsq_le
  intro z hz
  have hlag := congrArg (fun q : Polynomial ℝ ↦ q.eval z) (poly_eq_sum_lagrangeBasis hp hx_inj)
  rw [eval_finset_sum'] at hlag
  rw [hlag]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ k : Fin (d + 1),
      |(Polynomial.C (p.eval (x k)) * polyLagrangeBasis x k).eval z| ≤
        (4 * ((d : ℝ) + 1) / ρ) ^ d *
          Real.sqrt (4 * ((d : ℝ) + 1) / ρ) * Real.sqrt (B_sq / (n : ℝ)) := fun k ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, polyLagrangeBasis, Polynomial.eval_prod,
      Finset.abs_prod]
    have hprod_le : ∏ j ∈ Finset.univ.erase k,
          |(Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).eval z| ≤
        (4 * ((d : ℝ) + 1) / ρ) ^ d := by
      have hfac : ∀ j ∈ Finset.univ.erase k,
          |(Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))).eval z| ≤
            4 * ((d : ℝ) + 1) / ρ := fun j hj ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, abs_mul, abs_inv]
        have hnum : |z - x j| ≤ 1 := abs_sub_le_iff.mpr
          ⟨by linarith [hz.2, (hx_Icc j).1], by linarith [(hx_Icc j).2, hz.1]⟩
        have hden : ρ / (4 * ((d : ℝ) + 1)) ≤ |x k - x j| :=
          hgap k j (Finset.ne_of_mem_erase hj).symm
        have hinv : |x k - x j|⁻¹ ≤ 4 * ((d : ℝ) + 1) / ρ := by
          rw [inv_eq_one_div, show 4 * ((d : ℝ) + 1) / ρ = 1 / (ρ / (4 * ((d : ℝ) + 1))) by
            rw [one_div_div]]
          exact one_div_le_one_div_of_le (by positivity) hden
        exact (mul_le_mul hinv hnum (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hfac).trans_eq (by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
          Nat.add_sub_cancel])
    have hmul_le := mul_le_mul (hval_bound k) hprod_le
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    exact hmul_le.trans_eq (by ring)
  exact (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq (by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, polySupOfL2Const]; push_cast; ring)

private def polyCoeffL1 (N : ℕ) (q : Polynomial ℝ) : ℝ :=
  ∑ r ∈ Finset.range N, |q.coeff r|

private lemma polyCoeffL1_mul_X_sub_C {N : ℕ} {q : Polynomial ℝ} (hq : q.natDegree < N) (a : ℝ) :
    polyCoeffL1 (N + 1) (q * (Polynomial.X - Polynomial.C a)) ≤ (1 + |a|) * polyCoeffL1 N q := by
  have hzero : q.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hq
  have h1 : polyCoeffL1 (N + 1) (q * (Polynomial.X - Polynomial.C a)) ≤
      (∑ r ∈ Finset.range (N + 1), if r = 0 then 0 else |q.coeff (r - 1)|) +
      ∑ r ∈ Finset.range (N + 1), |a| * |q.coeff r| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    rcases r with _ | k
    · simp only [Polynomial.coeff_mul_X_zero, zero_sub, abs_neg, mul_comm _ a, abs_mul,
        ↓reduceIte, zero_add, le_rfl]
    · simp only [Polynomial.coeff_mul_X, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact (abs_sub _ _).trans (by rw [mul_comm _ a, abs_mul])
  have hs1 : (∑ r ∈ Finset.range (N + 1), if r = 0 then 0 else |q.coeff (r - 1)|) =
      polyCoeffL1 N q := by
    rw [Finset.sum_range_succ']
    simp [polyCoeffL1]
  have hs2 : (∑ r ∈ Finset.range (N + 1), |a| * |q.coeff r|) = |a| * polyCoeffL1 N q := by
    rw [← Finset.mul_sum, Finset.sum_range_succ, hzero, abs_zero, add_zero, polyCoeffL1]
  linarith [h1, hs1, hs2]

/-- Polynomial `L^∞([0, 1]) → coeff` bound via uniform Lagrange interpolation on `[0, 1]`. -/
theorem poly_coeff_abs_le_of_sup_Icc {d : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ d) {M : ℝ}
    (hM : 0 ≤ M) (hsup : ∀ z ∈ Set.Icc (0 : ℝ) 1, |p.eval z| ≤ M) :
    ∀ r : ℕ, |p.coeff r| ≤ ((d : ℝ) + 1) * (2 * (max 1 d : ℝ)) ^ d * M := by
  let x : Fin (d + 1) → ℝ := fun k ↦ if d = 0 then 0 else (k.1 : ℝ) / (d : ℝ)
  have hx_inj : Function.Injective x := fun k j heq ↦ by
    dsimp only [x] at heq
    split_ifs at heq with hd
    · exact Fin.ext (by omega)
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hcast : (k.1 : ℝ) = (j.1 : ℝ) := (div_left_inj₀ hd_pos.ne').mp heq
      exact Fin.ext (by exact_mod_cast hcast)
  have hx_Icc : ∀ k : Fin (d + 1), x k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    dsimp only [x]; split_ifs with hd
    · simp
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      exact ⟨by positivity, (div_le_one hd_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩
  have hx_inv : ∀ k j : Fin (d + 1), k ≠ j → |(x k - x j)⁻¹| ≤ (max 1 d : ℝ) := fun k j hne ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · exact absurd (Fin.ext (by omega)) hne
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hkj : (1 : ℝ) / (d : ℝ) ≤ |x k - x j| := by
        dsimp only [x]; simp only [hd, ↓reduceIte]
        rw [← sub_div, abs_div, abs_of_pos hd_pos]
        refine div_le_div_of_nonneg_right ?_ hd_pos.le
        have hval : k.1 ≠ j.1 := Fin.val_ne_of_ne hne
        rcases lt_or_gt_of_ne hval with hlt | hlt
        · have h1 : (1 : ℝ) ≤ (j.1 : ℝ) - (k.1 : ℝ) := by
            have : (1 : ℝ) ≤ ((j.1 - k.1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ j.1 - k.1)
            rwa [Nat.cast_sub hlt.le] at this
          rw [abs_sub_comm]; exact h1.trans (le_abs_self _)
        · have h1 : (1 : ℝ) ≤ (k.1 : ℝ) - (j.1 : ℝ) := by
            have : (1 : ℝ) ≤ ((k.1 - j.1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ k.1 - j.1)
            rwa [Nat.cast_sub hlt.le] at this
          exact h1.trans (le_abs_self _)
      rw [abs_inv, inv_eq_one_div]
      have hinv := one_div_le_one_div_of_le (by positivity) hkj
      rw [one_div_div, div_one] at hinv
      have hmax : (d : ℝ) = (max 1 d : ℝ) := by
        exact_mod_cast (max_eq_right (Nat.pos_of_ne_zero hd)).symm
      rwa [hmax] at hinv
  have hL1_prod : ∀ (k : Fin (d + 1)) (s : Finset (Fin (d + 1))), k ∉ s →
      let q := ∏ j ∈ s, Polynomial.C ((x k - x j)⁻¹) * (Polynomial.X - Polynomial.C (x j))
      q.natDegree < s.card + 1 ∧ polyCoeffL1 (s.card + 1) q ≤ (2 * (max 1 d : ℝ)) ^ s.card := by
    intro k s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp [polyCoeffL1]
    | @insert j s hj ih =>
      intro hk_ni
      have hks : k ∉ s := fun hm ↦ hk_ni (Finset.mem_insert_of_mem hm)
      have hkj : k ≠ j := fun heq ↦ hk_ni (heq ▸ Finset.mem_insert_self j s)
      obtain ⟨ih_deg, ih_l1⟩ := ih hks
      set q0 := ∏ i ∈ s, Polynomial.C ((x k - x i)⁻¹) * (Polynomial.X - Polynomial.C (x i))
      have hmul_eq : (∏ i ∈ insert j s, Polynomial.C ((x k - x i)⁻¹) *
            (Polynomial.X - Polynomial.C (x i))) =
          Polynomial.C ((x k - x j)⁻¹) * (q0 * (Polynomial.X - Polynomial.C (x j))) := by
        rw [Finset.prod_insert hj]; ring
      rw [hmul_eq, Finset.card_insert_of_notMem hj]
      have hdeg_q : (Polynomial.C ((x k - x j)⁻¹) *
          (q0 * (Polynomial.X - Polynomial.C (x j)))).natDegree < s.card + 1 + 1 := by
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        have hdeg_lin : (Polynomial.X - Polynomial.C (x j)).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X])
        omega
      refine ⟨hdeg_q, ?_⟩
      have hC_l1 : polyCoeffL1 (s.card + 1 + 1)
            (Polynomial.C ((x k - x j)⁻¹) * (q0 * (Polynomial.X - Polynomial.C (x j)))) =
          |(x k - x j)⁻¹| *
            polyCoeffL1 (s.card + 1 + 1) (q0 * (Polynomial.X - Polynomial.C (x j))) := by
        simp only [polyCoeffL1, Polynomial.coeff_C_mul, abs_mul, Finset.mul_sum]
      rw [hC_l1]
      have h1a : 1 + |x j| ≤ 2 := by
        rw [abs_of_nonneg (hx_Icc j).1]; linarith [(hx_Icc j).2]
      have hstep := mul_le_mul (hx_inv k j hkj) (polyCoeffL1_mul_X_sub_C ih_deg (x j))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      have hbound : (max 1 d : ℝ) * ((1 + |x j|) * polyCoeffL1 (s.card + 1) q0) ≤
          (2 * (max 1 d : ℝ)) * (2 * (max 1 d : ℝ)) ^ s.card := by
        have hpow_le :
            (1 + |x j|) * polyCoeffL1 (s.card + 1) q0 ≤ 2 * (2 * (max 1 d : ℝ)) ^ s.card :=
          mul_le_mul h1a ih_l1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two
        refine (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by ring)
      exact hstep.trans (hbound.trans_eq (pow_succ' _ _).symm)
  have hlag := poly_eq_sum_lagrangeBasis hp hx_inj
  intro r
  by_cases hr : r < d + 1
  · rw [hlag, finset_sum_coeff']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k : Fin (d + 1),
        |(Polynomial.C (p.eval (x k)) * polyLagrangeBasis x k).coeff r| ≤
          (2 * (max 1 d : ℝ)) ^ d * M := fun k ↦ by
      rw [Polynomial.coeff_C_mul, abs_mul]
      have hl1 := (hL1_prod k (Finset.univ.erase k) (Finset.notMem_erase k _)).2
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at hl1
      have hcoeff : |(polyLagrangeBasis x k).coeff r| ≤
          polyCoeffL1 (d + 1) (polyLagrangeBasis x k) := by
        simpa [polyCoeffL1] using Finset.single_le_sum
          (fun m _ ↦ abs_nonneg ((polyLagrangeBasis x k).coeff m))
          (Finset.mem_range.mpr hr)
      exact (mul_le_mul (hsup (x k) (hx_Icc k)) (hcoeff.trans hl1) (abs_nonneg _) hM).trans_eq
        (mul_comm _ _)
    exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring)
  · have : p.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [this, abs_zero]; positivity

private lemma coeff_X_add_C_pow (h : ℝ) (m r : ℕ) :
    ((Polynomial.X + Polynomial.C h) ^ m).coeff r =
      if r ≤ m then (m.choose r : ℝ) * h ^ (m - r) else 0 := by
  rw [add_pow]
  simp_rw [finset_sum_coeff', mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
    ← Polynomial.C_mul, mul_comm (Polynomial.X ^ _), Polynomial.coeff_C_mul_X_pow]
  by_cases hrm : r ≤ m
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hrm hnot,
      Finset.sum_eq_single r (fun k _ hkr ↦ by simp [hkr.symm]) (fun hr_ni ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)) hr_ni)]
    simp [mul_comm]
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hrm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : r ≠ k := by have := Finset.mem_range.mp hk; omega
    simp [hkr]

private lemma diff_comp_coeff_eq {d_max : ℕ} {P_poly : Polynomial ℝ} (hP : P_poly.natDegree ≤ d_max)
    (h : ℝ) (r : ℕ) :
    (P_poly.comp (Polynomial.X + Polynomial.C h) - P_poly).coeff r =
      ∑ m ∈ Finset.Ico (r + 1) (d_max + 1),
        P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r) := by
  rw [Polynomial.coeff_sub, Polynomial.comp_eq_sum_left]
  rw [Polynomial.sum_over_range' P_poly _ (d_max + 1) (Nat.lt_succ_of_le hP)]
  swap
  · intro _; simp
  rw [finset_sum_coeff']
  have hr_split : ∑ m ∈ Finset.range (d_max + 1),
        (Polynomial.C (P_poly.coeff m) * (Polynomial.X + Polynomial.C h) ^ m).coeff r =
      ∑ m ∈ Finset.range (d_max + 1),
        if r = m then P_poly.coeff r
        else if r + 1 ≤ m then P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r) else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coeff_C_mul, coeff_X_add_C_pow]
    by_cases hrm : r = m
    · subst hrm; simp
    · by_cases hle : r ≤ m
      · have h1 : r + 1 ≤ m := by omega
        simp only [hle, ↓reduceIte, hrm, h1]; ring
      · have h1 : ¬ (r + 1 ≤ m) := by omega
        simp [hle, hrm, h1]
  rw [hr_split]
  by_cases hrd : r < d_max + 1
  · have heq_sum : (∑ m ∈ Finset.range (d_max + 1),
          if r = m then P_poly.coeff r
          else if r + 1 ≤ m then P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r) else 0) =
        P_poly.coeff r + ∑ m ∈ Finset.Ico (r + 1) (d_max + 1),
          P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hrd)]
      simp only [↓reduceIte, add_right_inj]
      have hclean : ∀ m ∈ (Finset.range (d_max + 1)).erase r,
          (if r = m then P_poly.coeff r
            else if r + 1 ≤ m then P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r) else 0) =
          if m ∈ Finset.Ico (r + 1) (d_max + 1) then
            P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r) else 0 := fun m hm ↦ by
        rw [Finset.mem_erase, Finset.mem_range] at hm
        simp only [hm.1.symm, ↓reduceIte]
        by_cases h1 : r + 1 ≤ m
        · simp [h1, Finset.mem_Ico, hm.2]
        · have hnot : m ∉ Finset.Ico (r + 1) (d_max + 1) := by simp [Finset.mem_Ico]; omega
          simp [h1, hnot]
      rw [Finset.sum_congr rfl hclean, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr fun m hm ↦ by
          have hm' := Finset.mem_Ico.mp hm
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hm'.2⟩]
    rw [heq_sum, add_sub_cancel_left]
  · have hzero : P_poly.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hemp : Finset.Ico (r + 1) (d_max + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hzero, sub_zero, hemp, Finset.sum_empty]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hm_lt : m < d_max + 1 := Finset.mem_range.mp hm
      have hne : r ≠ m := by omega
      have hnot : ¬ r + 1 ≤ m := by omega
      simp [hne, hnot]

/-- Recursive coefficient multiplier for recovering `|P.coeff (r + 1)|` from lag-`D` differenced
polynomial coefficients on `Fin (n - D)` when `c_D * n ≤ D`. -/
noncomputable def diffBridgeCoeffBound (d_max : ℕ) (c_D : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let r := d_max - (k + 1)
    if k + 1 ≤ d_max then
      c_D⁻¹ * (1 + ∑ j : Fin k,
        (((d_max - j.1).choose r : ℕ) : ℝ) * diffBridgeCoeffBound d_max c_D (j.1 + 1))
    else 0
termination_by k => k
decreasing_by exact Nat.succ_lt_succ j.2

private lemma diffBridgeCoeffBound_nonneg (d_max : ℕ) {c_D : ℝ} (hc : 0 < c_D) (k : ℕ) :
    0 ≤ diffBridgeCoeffBound d_max c_D k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [diffBridgeCoeffBound]
    · rw [diffBridgeCoeffBound]
      split_ifs
      · refine mul_nonneg (inv_nonneg.mpr hc.le) (add_nonneg zero_le_one (Finset.sum_nonneg
          fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (ih (j.1 + 1) (Nat.succ_lt_succ j.2))))
      · exact le_rfl

/-- Constant bounding `sup_{z ∈ [0, 1]} |P(z) - P(0)|` in terms of `√(B_sq / n)` for the Step-1
lag-`D` differenced polynomial bridge (`c_D * n ≤ D ≤ n / 2`). -/
noncomputable def diffPolySupConst (d_max : ℕ) (c_D : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 d_max, diffBridgeCoeffBound d_max c_D k) *
    (((d_max : ℝ) + 1) * (2 * (max 1 d_max : ℝ)) ^ d_max * polySupOfL2Const d_max (1 / 2))

lemma diffPolySupConst_nonneg (d_max : ℕ) {c_D : ℝ} (hc : 0 < c_D) :
    0 ≤ diffPolySupConst d_max c_D := by
  dsimp only [diffPolySupConst]
  refine mul_nonneg (Finset.sum_nonneg fun k _ ↦ diffBridgeCoeffBound_nonneg d_max hc k) ?_
  have := polySupOfL2Const_pos d_max (by norm_num : (0 : ℝ) < 1 / 2)
  positivity

/-- Step-1 lag-`D` polynomial trend bridge: if `P` has degree `≤ d_max`, `0 < D`, `2 * D ≤ n`,
`c_D * n ≤ D`, `4 * (d_max + 1) ≤ n`, and `∑_{i : Fin (n - D)} (P((i + D + 1)/n) - P((i+1)/n))^2 ≤
B_sq`, then `∀ z ∈ [0, 1]`, `|P(z) - P(0)| ≤ diffPolySupConst d_max c_D * √(B_sq / n)`. -/
theorem diffPoly_sup_sub_const_le {d_max D n : ℕ} {P_poly : Polynomial ℝ}
    (hP : P_poly.natDegree ≤ d_max) (hD_pos : 0 < D) (h2D : 2 * D ≤ n)
    (hn_min : 4 * (d_max + 1) ≤ n) {c_D B_sq : ℝ} (hcD : 0 < c_D) (hcD_n : c_D * (n : ℝ) ≤ (D : ℝ))
    (hB_nn : 0 ≤ B_sq)
    (hsum : ∑ i : Fin (n - D),
      (P_poly.eval (((i.1 + D + 1 : ℕ) : ℝ) / (n : ℝ)) -
        P_poly.eval (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 ≤ B_sq) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |P_poly.eval z - P_poly.eval 0| ≤
        diffPolySupConst d_max c_D * Real.sqrt (B_sq / (n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let h : ℝ := (D : ℝ) / (n : ℝ)
  have hh_lo : c_D ≤ h := (le_div_iff₀ hn_pos_r).mpr hcD_n
  have hh_pos : 0 < h := lt_of_lt_of_le hcD hh_lo
  have hh_le_one : h ≤ 1 := (div_le_one hn_pos_r).mpr (by exact_mod_cast (by omega : D ≤ n))
  let Q_diff : Polynomial ℝ := P_poly.comp (Polynomial.X + Polynomial.C h) - P_poly
  have hQ_deg : Q_diff.natDegree ≤ d_max :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_comp_le).trans (by
        have : (Polynomial.X + Polynomial.C h).natDegree = 1 := Polynomial.natDegree_X_add_C h
        rw [this, mul_one]; exact hP)) hP)
  have hm_ge : 2 * (d_max + 1) ≤ n - D := by omega
  have hρm : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - D : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * (n - D) := by omega
    have h2 : (n : ℝ) ≤ 2 * ((n - D : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hQ_sum : ∑ i : Fin (n - D), (Q_diff.eval (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 ≤ B_sq := by
    refine le_trans ?_ hsum
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [Q_diff]
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, show (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) + h =
        (((i.1 + D + 1 : ℕ) : ℝ) / (n : ℝ)) by dsimp only [h]; push_cast; ring]
  let M_sup : ℝ := polySupOfL2Const d_max (1 / 2) * Real.sqrt (B_sq / (n : ℝ))
  have hM_sup_nn : 0 ≤ M_sup :=
    mul_nonneg (polySupOfL2Const_pos d_max (by norm_num)).le (Real.sqrt_nonneg _)
  let M_coeff : ℝ := ((d_max : ℝ) + 1) * (2 * (max 1 d_max : ℝ)) ^ d_max * M_sup
  have hM_coeff_nn : 0 ≤ M_coeff := by dsimp [M_coeff]; positivity
  have hQ_coeff : ∀ r : ℕ, |Q_diff.coeff r| ≤ M_coeff := poly_coeff_abs_le_of_sup_Icc hQ_deg
    hM_sup_nn (poly_sup_Icc_le_of_sum_sq_le hQ_deg (by norm_num) hm_ge (Nat.sub_le n D)
      hρm hB_nn hQ_sum)
  have hP_coeff : ∀ k : ℕ, k ∈ Finset.Icc 1 d_max →
      |P_poly.coeff (d_max - k + 1)| ≤ diffBridgeCoeffBound d_max c_D k * M_coeff := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
      rcases k with _ | k'
      · omega
      · let r := d_max - (k' + 1)
        have hsucc : d_max - (k' + 1) + 1 = r + 1 := rfl
        have hdiff_eq := diff_comp_coeff_eq hP h r
        change (Q_diff).coeff r = _ at hdiff_eq
        have hr_lt : r + 1 < d_max + 1 := by dsimp [r]; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hr_lt⟩)] at hdiff_eq
        have hchoose : ((r + 1).choose r : ℝ) * h ^ (r + 1 - r) = ((r + 1 : ℕ) : ℝ) * h := by
          rw [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
        have hiso : ((r + 1 : ℕ) : ℝ) * h * P_poly.coeff (r + 1) = Q_diff.coeff r -
            ∑ m ∈ (Finset.Ico (r + 1) (d_max + 1)).erase (r + 1),
              P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r) := by
          have h1 : P_poly.coeff (r + 1) * ((r + 1).choose r : ℝ) * h ^ (r + 1 - r) =
              ((r + 1 : ℕ) : ℝ) * h * P_poly.coeff (r + 1) := by
            rw [mul_assoc, hchoose, mul_comm]
          linarith only [hdiff_eq, h1]
        have hden_pos : c_D ≤ ((r + 1 : ℕ) : ℝ) * h := by
          have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
          nlinarith
        let Bsum : ℝ := ∑ j : Fin k',
          (((d_max - j.1).choose r : ℕ) : ℝ) * diffBridgeCoeffBound d_max c_D (j.1 + 1)
        have hsum_le : |∑ m ∈ (Finset.Ico (r + 1) (d_max + 1)).erase (r + 1),
              P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r)| ≤ Bsum * M_coeff := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have heq : (Finset.Ico (r + 1) (d_max + 1)).erase (r + 1) =
              Finset.Ico (r + 2) (d_max + 1) := by
            ext m; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
          have hpt : ∀ m ∈ Finset.Ico (r + 2) (d_max + 1),
              |P_poly.coeff m * (m.choose r : ℝ) * h ^ (m - r)| ≤
                (m.choose r : ℝ) *
                  (diffBridgeCoeffBound d_max c_D (d_max - m + 1) * M_coeff) := by
            intro m hm
            have hm_ico := Finset.mem_Ico.mp hm
            have hm_eq : d_max - (d_max - m + 1) + 1 = m := by omega
            have hih := ih (d_max - m + 1) (by dsimp [r] at hm_ico; omega)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rw [hm_eq] at hih
            rw [abs_mul, abs_mul, abs_of_nonneg (a := ((m.choose r : ℕ) : ℝ)) (Nat.cast_nonneg _),
              abs_pow, abs_of_pos (a := h) hh_pos]
            have hpow : h ^ (m - r) ≤ 1 := pow_le_one₀ hh_pos.le hh_le_one
            have h1 := mul_le_mul hih (le_rfl : (m.choose r : ℝ) ≤ (m.choose r : ℝ))
              (Nat.cast_nonneg _) (mul_nonneg (diffBridgeCoeffBound_nonneg d_max hcD _) hM_coeff_nn)
            have h2 := mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (abs_nonneg (P_poly.coeff m)) (Nat.cast_nonneg (m.choose r)))
            exact h2.trans ((mul_one _).trans_le (h1.trans_eq (by ring)))
          have hbij : ∑ m ∈ Finset.Ico (r + 2) (d_max + 1),
                (m.choose r : ℝ) * (diffBridgeCoeffBound d_max c_D (d_max - m + 1) * M_coeff) =
              Bsum * M_coeff := by
            dsimp only [Bsum]; rw [Finset.sum_mul]
            refine Finset.sum_bij (fun m hm ↦ ⟨d_max - m, by
                have := Finset.mem_Ico.mp hm; dsimp [r] at this; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun m₁ hm₁ m₂ hm₂ hmeq ↦ by
                have h1 := Finset.mem_Ico.mp hm₁; have h2 := Finset.mem_Ico.mp hm₂
                have hv := congrArg Fin.val hmeq; dsimp only at hv; omega)
              (fun j _ ↦ ⟨d_max - j.1, Finset.mem_Ico.mpr (by have := j.2; dsimp [r]; omega),
                Fin.ext (by dsimp only; omega)⟩)
              (fun m hm ↦ by
                have := Finset.mem_Ico.mp hm
                rw [show d_max - (d_max - m) = m by omega]; ring)
          rw [heq]; exact (Finset.sum_le_sum hpt).trans_eq hbij
        have habs_iso : ((r + 1 : ℕ) : ℝ) * h * |P_poly.coeff (r + 1)| ≤ (1 + Bsum) * M_coeff := by
          have hmul : |((r + 1 : ℕ) : ℝ) * h * P_poly.coeff (r + 1)| =
              ((r + 1 : ℕ) : ℝ) * h * |P_poly.coeff (r + 1)| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          rw [← hmul, hiso]
          exact (abs_sub _ _).trans (by
            linarith only [hQ_coeff r, hsum_le, add_mul (1 : ℝ) Bsum M_coeff, one_mul M_coeff])
        have hc_div : |P_poly.coeff (r + 1)| ≤ c_D⁻¹ * ((1 + Bsum) * M_coeff) := by
          have h1 : c_D * |P_poly.coeff (r + 1)| ≤ ((r + 1 : ℕ) : ℝ) * h * |P_poly.coeff (r + 1)| :=
            mul_le_mul_of_nonneg_right hden_pos (abs_nonneg _)
          exact (le_inv_mul_iff₀ hcD).mpr (h1.trans habs_iso)
        have hdef_b : diffBridgeCoeffBound d_max c_D (k' + 1) = c_D⁻¹ * (1 + Bsum) := by
          rw [diffBridgeCoeffBound]; simp only [hkd, ↓reduceIte]; rfl
        rw [hsucc, hdef_b, mul_assoc]; exact hc_div
  intro z hz
  have heval0 : P_poly.eval 0 = P_poly.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range_succ']
    simp
  have hevalz : P_poly.eval z =
      P_poly.coeff 0 + ∑ k ∈ Finset.Icc 1 d_max,
        P_poly.coeff (d_max - k + 1) * z ^ (d_max - k + 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.add_comm _ 1, add_comm _ (P_poly.coeff 0)]
    rw [add_right_inj]
    refine Finset.sum_bij (fun m _ ↦ d_max - m)
      (fun m hm ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hm; omega))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        rw [Finset.mem_range] at hm₁ hm₂; omega)
      (fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        exact ⟨d_max - k, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun m hm ↦ by
        rw [Finset.mem_range] at hm
        rw [show d_max - (d_max - m) = m by omega])
  rw [heval0, hevalz, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Icc 1 d_max,
      |P_poly.coeff (d_max - k + 1) * z ^ (d_max - k + 1)| ≤
        diffBridgeCoeffBound d_max c_D k * M_coeff := fun k hk ↦ by
    rw [abs_mul, abs_pow, abs_of_nonneg hz.1]
    have hz1 : z ^ (d_max - k + 1) ≤ 1 := pow_le_one₀ hz.1 hz.2
    exact (mul_le_mul (hP_coeff k hk) hz1 (pow_nonneg hz.1 _)
      (mul_nonneg (diffBridgeCoeffBound_nonneg d_max hcD k) hM_coeff_nn)).trans_eq (mul_one _)
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [← Finset.sum_mul, diffPolySupConst]; dsimp only [M_coeff, M_sup]; ring)

end PolynomialBridges

end Papers.arxiv_2508_21128
