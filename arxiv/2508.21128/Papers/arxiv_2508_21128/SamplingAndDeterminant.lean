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

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2508_21128.Model
import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Positivity

/-!
# Structured Subsampling Guarantees and Algebraic Determinant Identities

Formalization of deterministic and probabilistic subsampling guarantees (Lemmas 2–3),
Gaussian-reduction expansion (Lemma 5), perturbation bounds for recursive minor terms (Lemma 6),
Desnanot–Jacobi determinant formulas, and polynomial-trend minor lower bounds (Lemma 7) for the
STAD trend estimator (`arXiv:2508.21128v1`, Sections 8.2–8.3).

## Main declarations

- `Papers.arxiv_2508_21128.subsegmentAnomCount`, `Papers.arxiv_2508_21128.subsegment_card_ge`,
  `Papers.arxiv_2508_21128.subsegment_nonempty`,
  `Papers.arxiv_2508_21128.subsegment_pairwiseDisjoint`,
  `Papers.arxiv_2508_21128.subsegment_endpoint_gap_strict`,
  `Papers.arxiv_2508_21128.subsegment_endpoint_gap`,
  `Papers.arxiv_2508_21128.lemma_intersectionAnomaly`,
  `Papers.arxiv_2508_21128.lemma_intersectionAnomaly_of_gridBandQ`: sub-segment geometry and
  Lemma 2.
- `Papers.arxiv_2508_21128.card_nonanomalous_samplingParams_ge`,
  `Papers.arxiv_2508_21128.prob_good_sample_single`,
  `Papers.arxiv_2508_21128.prob_exists_good_sample`: Lemma 3.
- `Papers.arxiv_2508_21128.PairPow`, `Papers.arxiv_2508_21128.gaussStepM`,
  `Papers.arxiv_2508_21128.gaussPivot`, `Papers.arxiv_2508_21128.det_eq_prod_gaussStepM`,
  `Papers.arxiv_2508_21128.mTermRing`, `Papers.arxiv_2508_21128.mTerm`,
  `Papers.arxiv_2508_21128.fSettingA`, `Papers.arxiv_2508_21128.fSettingB`,
  `Papers.arxiv_2508_21128.lemma_simplifyM`, `Papers.arxiv_2508_21128.lemma_simplifyM_settingA`,
  `Papers.arxiv_2508_21128.lemma_simplifyM_settingB`,
  `Papers.arxiv_2508_21128.lemma_differencemterms_settingA`,
  `Papers.arxiv_2508_21128.lemma_differencemterms_settingB`,
  `Papers.arxiv_2508_21128.mkTree`, `Papers.arxiv_2508_21128.desnanot_jacobi`,
  `Papers.arxiv_2508_21128.minorMat`, `Papers.arxiv_2508_21128.mTermRing_mkTree_eq_det`,
  `Papers.arxiv_2508_21128.pSettingA`, `Papers.arxiv_2508_21128.sSettingA`,
  `Papers.arxiv_2508_21128.mTerm_fSettingA_mkTree_eq`,
  `Papers.arxiv_2508_21128.lemma_calculatemterms_settingA`,
  `Papers.arxiv_2508_21128.lemma_calculatemterms_settingB`: Lemmas 5–7
  (`\label{lemma:simplifyM}`,
  repaired to `i = s` and `|mTerm ...|`).
-/
public section
namespace Papers.arxiv_2508_21128
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal

instance instDecidablePredIsAnomalousSet {m : ℕ} (A : AnomalyPartition m) :
    DecidablePred (IsAnomalousSet A) :=
  fun U ↦ decidable_of_iff (U ∩ A.memSet).Nonempty (isAnomalousSet_def A U).symm

/-! ### Subsegment Geometry and Anomaly Count Bound (Lemma 2) -/

section SubsegmentGeometry
/-- Number of anomalous sub-segments among `subsegment m B rQ k` for
`k : Fin (B * 2 * (rQ + 1))`. -/
noncomputable def subsegmentAnomCount (m B rQ : ℕ) (A : AnomalyPartition m) : ℕ :=
  (Finset.univ.filter fun k : Fin (B * 2 * (rQ + 1)) ↦
    IsAnomalousSet A (subsegment m B rQ k)).card
lemma subsegmentAnomCount_def (m B rQ : ℕ) (A : AnomalyPartition m) :
    subsegmentAnomCount m B rQ A = (Finset.univ.filter fun k : Fin (B * 2 * (rQ + 1)) ↦
      IsAnomalousSet A (subsegment m B rQ k)).card := by rfl
private lemma roundNat_cast_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (roundNat x : ℝ) = (round x : ℝ) := by
  have hgt : (-1 : ℤ) < round x := by
    rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [sub_half_lt_round x]
  rw [roundNat_def]; exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ round x)
private lemma roundNat_le_of_le_nat {x : ℝ} {m : ℕ} (hx0 : 0 ≤ x) (hxm : x ≤ (m : ℝ)) :
    roundNat x ≤ m := by
  have hlt : round x < (m : ℤ) + 1 := by
    rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [round_le_add_half x]
  have hzi : (roundNat x : ℤ) = round x := by exact_mod_cast roundNat_cast_of_nonneg hx0
  omega
private lemma roundNat_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    roundNat x ≤ roundNat y := by
  have hfl : round x ≤ round y := by rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)
  have hx' : (roundNat x : ℤ) = round x := by exact_mod_cast roundNat_cast_of_nonneg hx0
  have hy' : (roundNat y : ℤ) = round y := by
    exact_mod_cast roundNat_cast_of_nonneg (hx0.trans hxy)
  omega
private lemma roundNat_endpoint_le {m V k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    roundNat (((k₁ + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ)) ≤
      roundNat ((k₂ : ℝ) * (m : ℝ) / (V : ℝ)) :=
  roundNat_mono (by positivity)
    (by have : ((k₁ + 1 : ℕ) : ℝ) ≤ k₂ := Nat.cast_le.mpr hk; gcongr)
private lemma subsegment_card_eq (m B rQ : ℕ) (hB : 0 < B) (k : Fin (B * 2 * (rQ + 1))) :
    let V : ℕ := B * 2 * (rQ + 1)
    (subsegment m B rQ k).card =
      roundNat (((k.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ)) -
        roundNat ((k.1 : ℝ) * (m : ℝ) / (V : ℝ)) := by
  intro V; have hV : 0 < V := by positivity
  have hle : ((k.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ) ≤ (m : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hV)]
    have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr k.2
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hb_le := roundNat_le_of_le_nat (by positivity) hle
  rw [← Nat.card_Ico (roundNat ((k.1 : ℝ) * (m : ℝ) / (V : ℝ)))
    (roundNat (((k.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ)))]
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ by
      rw [mem_subsegment] at hi; exact Finset.mem_Ico.mpr ⟨Nat.lt_succ_iff.mp hi.1, hi.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦
      ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hb_le⟩, by
        rw [mem_subsegment]
        exact ⟨Nat.lt_succ_iff.mpr (Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2⟩, rfl⟩

/-- Lower bound `(subsegment m B rQ k).card ≥ γ * m / V > 0` when `m ≥ V / (1 - γ)`. -/
lemma subsegment_card_ge {m B rQ : ℕ} {γ : ℝ} (hB : 0 < B) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hm : ((B * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - γ) ≤ (m : ℝ)) (k : Fin (B * 2 * (rQ + 1))) :
    let V : ℕ := B * 2 * (rQ + 1)
    0 < γ * (m : ℝ) / (V : ℝ) ∧ γ * (m : ℝ) / (V : ℝ) ≤ ((subsegment m B rQ k).card : ℝ) := by
  intro V; have hVpos : (0 : ℝ) < (V : ℝ) := by positivity
  have hmV : (V : ℝ) ≤ (1 - γ) * (m : ℝ) := by
    have := (div_le_iff₀ (sub_pos.mpr hγ₁)).mp hm; dsimp only [V] at *; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  refine ⟨by positivity, ?_⟩
  let x₀ : ℝ := (k.1 : ℝ) * (m : ℝ) / (V : ℝ)
  let x₁ : ℝ := ((k.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ)
  have hle : roundNat x₀ ≤ roundNat x₁ := roundNat_mono (by positivity) (by
    have : (k.1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k.1)
    dsimp [x₀, x₁]; gcongr)
  rw [subsegment_card_eq m B rQ hB k, Nat.cast_sub hle,
    roundNat_cast_of_nonneg (by positivity), roundNat_cast_of_nonneg (by positivity)]
  have hdiff : x₁ - x₀ = (m : ℝ) / (V : ℝ) := by dsimp [x₁, x₀]; push_cast; ring
  have h1 : (1 : ℝ) ≤ (1 - γ) * (m : ℝ) / (V : ℝ) := by rwa [le_div_iff₀ hVpos, one_mul]
  linarith [sub_half_lt_round x₁, round_le_add_half x₀,
    show γ * (m : ℝ) / (V : ℝ) = (m : ℝ) / (V : ℝ) - (1 - γ) * (m : ℝ) / (V : ℝ) by ring]

/-- Every sub-segment is nonempty when `m ≥ V / (1 - γ)`. -/
lemma subsegment_nonempty {m B rQ : ℕ} {γ : ℝ} (hB : 0 < B) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hm : ((B * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - γ) ≤ (m : ℝ)) (k : Fin (B * 2 * (rQ + 1))) :
    (subsegment m B rQ k).Nonempty := by
  obtain ⟨hpos, hge⟩ := subsegment_card_ge hB hγ₀ hγ₁ hm k
  rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]; exact hpos.trans_le hge

/-- Distinct sub-segments `subsegment m B rQ k₁` and `subsegment m B rQ k₂` are disjoint. -/
lemma subsegment_pairwiseDisjoint (m B rQ : ℕ) :
    Pairwise fun k₁ k₂ ↦ Disjoint (subsegment m B rQ k₁) (subsegment m B rQ k₂) := by
  intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro i hi₁ hi₂; rw [mem_subsegment] at hi₁ hi₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := roundNat_endpoint_le (m := m) (V := B * 2 * (rQ + 1)) hlt; omega
  · have := roundNat_endpoint_le (m := m) (V := B * 2 * (rQ + 1)) hlt; omega

/-- Separation between indices chosen from segments `k₁ < k₂` in `samplingUnion`:
`i₂.1 - i₁.1 > m / (2 * (rQ + 1))`. -/
lemma subsegment_endpoint_gap_strict {m B rQ : ℕ} (hB : 0 < B) (l : Bool)
    {k₁ k₂ : Fin (rQ + 1)} (hk : k₁ < k₂) (m₁ m₂ : Fin B) {idx₁ idx₂ : Fin (B * 2 * (rQ + 1))}
    (hidx₁ : idx₁.1 = (2 * k₁.1 + if l then 1 else 0) * B + m₁.1)
    (hidx₂ : idx₂.1 = (2 * k₂.1 + if l then 1 else 0) * B + m₂.1)
    {i₁ i₂ : Fin m} (hi₁ : i₁ ∈ subsegment m B rQ idx₁) (hi₂ : i₂ ∈ subsegment m B rQ idx₂) :
    (m : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ) < (i₂.1 : ℝ) - (i₁.1 : ℝ) := by
  let V : ℕ := B * 2 * (rQ + 1)
  have hVpos : (0 : ℝ) < (V : ℝ) := by positivity
  rw [mem_subsegment] at hi₁ hi₂
  have hi₁_le : (i₁.1 : ℝ) + 1 ≤ ((idx₁.1 : ℝ) + 1) * (m : ℝ) / (V : ℝ) + 1 / 2 := by
    have h1 : ((i₁.1 + 1 : ℕ) : ℝ) ≤
        (roundNat (((idx₁.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ)) : ℝ) := Nat.cast_le.mpr hi₁.2
    have h2 := round_le_add_half (((idx₁.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ))
    rw [roundNat_cast_of_nonneg (by positivity)] at h1; push_cast at h1 h2; linarith
  have hi₂_gt : (idx₂.1 : ℝ) * (m : ℝ) / (V : ℝ) - 1 / 2 < (i₂.1 : ℝ) := by
    have h1 : (roundNat ((idx₂.1 : ℝ) * (m : ℝ) / (V : ℝ)) : ℝ) ≤ (i₂.1 : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi₂.1)
    rw [roundNat_cast_of_nonneg (by positivity)] at h1
    linarith [sub_half_lt_round ((idx₂.1 : ℝ) * (m : ℝ) / (V : ℝ))]
  have hidx_gap : idx₁.1 + 1 + B ≤ idx₂.1 := by
    have hm₁ := m₁.2
    have hmul := Nat.mul_le_mul_right B (show 2 * (k₁.1 + 1) + (if l then 1 else 0) ≤
      2 * k₂.1 + (if l then 1 else 0) by omega)
    have h2 : (2 * k₁.1 + if l then 1 else 0) * B + 2 * B =
        (2 * (k₁.1 + 1) + if l then 1 else 0) * B := by ring
    omega
  have hidx_gapR : (B : ℝ) ≤ (idx₂.1 : ℝ) - ((idx₁.1 : ℝ) + 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hidx_gap; push_cast at h; linarith
  have hdiv_gap : (B : ℝ) * (m : ℝ) / (V : ℝ) ≤
      ((idx₂.1 : ℝ) - ((idx₁.1 : ℝ) + 1)) * (m : ℝ) / (V : ℝ) := by gcongr
  have hBV : (B : ℝ) * (m : ℝ) / (V : ℝ) = (m : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ) := by
    dsimp [V]; have hB0 : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'; push_cast; field_simp [hB0]
  linarith [show ((idx₂.1 : ℝ) - ((idx₁.1 : ℝ) + 1)) * (m : ℝ) / (V : ℝ) =
    (idx₂.1 : ℝ) * (m : ℝ) / (V : ℝ) - ((idx₁.1 : ℝ) + 1) * (m : ℝ) / (V : ℝ) by ring]

/-- Separation between indices chosen from segments `k₁ < k₂` in `samplingUnion`. -/
lemma subsegment_endpoint_gap {m B rQ : ℕ} (hB : 0 < B) (l : Bool)
    {k₁ k₂ : Fin (rQ + 1)} (hk : k₁ < k₂) (m₁ m₂ : Fin B) {idx₁ idx₂ : Fin (B * 2 * (rQ + 1))}
    (hidx₁ : idx₁.1 = (2 * k₁.1 + if l then 1 else 0) * B + m₁.1)
    (hidx₂ : idx₂.1 = (2 * k₂.1 + if l then 1 else 0) * B + m₂.1)
    {i₁ i₂ : Fin m} (hi₁ : i₁ ∈ subsegment m B rQ idx₁) (hi₂ : i₂ ∈ subsegment m B rQ idx₂) :
    (m : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ) - 2 ≤ (i₂.1 : ℝ) - (i₁.1 : ℝ) := by
  linarith [subsegment_endpoint_gap_strict hB l hk m₁ m₂ hidx₁ hidx₂ hi₁ hi₂]

/-- Lemma 2: under Assumption 3 (`GridBandQAssump`) and
large enough `m`, at most `B = V / (2 * (rQ + 1))` sub-segments are anomalous. -/
theorem lemma_intersectionAnomaly {m B rQ : ℕ} (A : AnomalyPartition m) {γ : ℝ}
    (hB : 0 < B) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hm : ((B * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - γ) ≤ (m : ℝ))
    (hden_pos : 0 < 1 / ((2 * (rQ + 1) : ℕ) : ℝ) - (A.totalLength : ℝ) / (γ * (m : ℝ)))
    (hcond16 : (2 * (A.K : ℝ)) /
        (1 / ((2 * (rQ + 1) : ℕ) : ℝ) - (A.totalLength : ℝ) / (γ * (m : ℝ))) ≤
      ((B * 2 * (rQ + 1) : ℕ) : ℝ)) :
    subsegmentAnomCount m B rQ A ≤ B := by
  let V : ℕ := B * 2 * (rQ + 1)
  have hVpos : (0 : ℝ) < (V : ℝ) := by positivity
  let allAnom : Finset (Fin V) :=
    Finset.univ.filter fun k ↦ IsAnomalousSet A (subsegment m B rQ k)
  let Sfull : Finset (Fin V) := allAnom.filter fun k ↦ subsegment m B rQ k ⊆ A.memSet
  let Sbdry : Finset (Fin V) := allAnom.filter fun k ↦ ¬ (subsegment m B rQ k ⊆ A.memSet)
  have hall_card : subsegmentAnomCount m B rQ A ≤ Sfull.card + Sbdry.card := by
    rw [subsegmentAnomCount_def]
    refine (Finset.card_le_card fun k hk ↦ Finset.mem_union.mpr ?_).trans
      (Finset.card_union_le Sfull Sbdry)
    by_cases hsub : subsegment m B rQ k ⊆ A.memSet
    · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hsub⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hk, hsub⟩)
  have hsum_card : ∑ k ∈ Sfull, (subsegment m B rQ k).card ≤ A.totalLength := by
    rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ subsegment_pairwiseDisjoint m B rQ hne),
      ← A.card_memSet_eq_totalLength]
    exact Finset.card_le_card fun i hi ↦
      let ⟨k, hk, hki⟩ := Finset.mem_biUnion.mp hi; (Finset.mem_filter.mp hk).2 hki
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hm' := (div_le_iff₀ (sub_pos.mpr hγ₁)).mp hm; dsimp only [V] at *; nlinarith
  have hSfull_bound : (Sfull.card : ℝ) ≤ (A.totalLength : ℝ) / (γ * (m : ℝ)) * (V : ℝ) := by
    have hsumR : (Sfull.card : ℝ) * (γ * (m : ℝ) / (V : ℝ)) ≤
        ∑ k ∈ Sfull, ((subsegment m B rQ k).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k _ ↦ (subsegment_card_ge hB hγ₀ hγ₁ hm k).2
    have htotR : ∑ k ∈ Sfull, ((subsegment m B rQ k).card : ℝ) ≤ (A.totalLength : ℝ) := by
      exact_mod_cast hsum_card
    have hγm_pos : 0 < γ * (m : ℝ) := mul_pos hγ₀ hm_pos
    have hle := (le_div_iff₀ (div_pos hγm_pos hVpos)).mpr (hsumR.trans htotR)
    rwa [show (A.totalLength : ℝ) / (γ * (m : ℝ) / (V : ℝ)) =
      (A.totalLength : ℝ) / (γ * (m : ℝ)) * (V : ℝ) by field_simp [hγm_pos.ne', hVpos.ne']] at hle
  have hSbdry_bound : Sbdry.card ≤ 2 * A.K := by
    let a (k : Fin V) : ℕ := roundNat ((k.1 : ℝ) * (m : ℝ) / (V : ℝ))
    let b (k : Fin V) : ℕ := roundNat (((k.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (V : ℝ))
    have hIco_disj : Pairwise fun k₁ k₂ : Fin V ↦
        Disjoint (Finset.Ico (a k₁) (b k₁)) (Finset.Ico (a k₂) (b k₂)) := by
      intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rw [Finset.mem_Ico] at hx₁ hx₂; dsimp [a, b] at hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := roundNat_endpoint_le (m := m) (V := V) hlt; omega
      · have := roundNat_endpoint_le (m := m) (V := V) hlt; omega
    have hbdry_ep : ∀ k : Sbdry, ∃ p : Fin A.K ⊕ Fin A.K,
        (Sum.elim A.start A.stop p) ∈ Finset.Ico (a k.1) (b k.1) := by
      rintro ⟨k, hk⟩; obtain ⟨hk_anom, hk_nsub⟩ := Finset.mem_filter.mp hk
      obtain ⟨i, hi, hiA⟩ := (isAnomalousSet_iff A _).mp (Finset.mem_filter.mp hk_anom).2
      obtain ⟨i', hi', hi'A⟩ := Finset.not_subset.mp hk_nsub
      rw [A.mem_memSet, A.mem_def] at hi'A
      obtain ⟨j, hj_lo, hj_hi⟩ := (A.mem_def i).mp hiA; rw [mem_subsegment] at hi hi'
      have hnotj : ¬ (A.start j ≤ i'.1 ∧ i'.1 < A.stop j) := fun h ↦ hi'A ⟨j, h⟩
      rcases lt_or_ge i'.1 (A.start j) with hlt | hge
      · exact ⟨Sum.inl j, Finset.mem_Ico.mpr
          ⟨by simp only [Sum.elim_inl, a, V]; omega, by simp only [Sum.elim_inl, b, V]; omega⟩⟩
      · exact ⟨Sum.inr j, Finset.mem_Ico.mpr
          ⟨by simp only [Sum.elim_inr, a, V]; omega, by simp only [Sum.elim_inr, b, V]; omega⟩⟩
    classical
    choose f hf using hbdry_ep
    simpa [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, two_mul] using
      Fintype.card_le_of_injective f fun k₁ k₂ heq ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (hIco_disj fun h ↦ hne (Subtype.ext h)) (hf k₁) (heq ▸ hf k₂)
  have hbdryR : (Sbdry.card : ℝ) ≤ 2 * (A.K : ℝ) := by exact_mod_cast hSbdry_bound
  have h2K : 2 * (A.K : ℝ) ≤
      (1 / ((2 * (rQ + 1) : ℕ) : ℝ) - (A.totalLength : ℝ) / (γ * (m : ℝ))) * (V : ℝ) := by
    dsimp only [V]; rw [mul_comm _ ((B * 2 * (rQ + 1) : ℕ) : ℝ)]
    exact (div_le_iff₀ hden_pos).mp hcond16
  have hallR : (subsegmentAnomCount m B rQ A : ℝ) ≤ (Sfull.card : ℝ) + (Sbdry.card : ℝ) := by
    exact_mod_cast hall_card
  have hBV : (1 / ((2 * (rQ + 1) : ℕ) : ℝ)) * (V : ℝ) = (B : ℝ) := by
    dsimp only [V]; have hq0 : ((2 * (rQ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hq0]
  exact_mod_cast (show (subsegmentAnomCount m B rQ A : ℝ) ≤ (B : ℝ) by linarith)

/-- Corollary of Lemma 2 directly from `GridBandQAssump`. -/
theorem lemma_intersectionAnomaly_of_gridBandQ {m rQ : ℕ} (A : AnomalyPartition m)
    {B_grid Q_grid : Finset ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hgrid : GridBandQAssump A rQ B_grid Q_grid γ)
    (hm_large : ∀ B ∈ B_grid, ((B * 2 * (rQ + 1) : ℕ) : ℝ) / (1 - γ) ≤ (m : ℝ)) :
    ∃ B ∈ B_grid, 0 < B ∧ subsegmentAnomCount m B rQ A ≤ B := by
  obtain ⟨B, hBmem, hBpos, hden, hcond⟩ := hgrid.hB_exists
  exact ⟨B, hBmem, hBpos, lemma_intersectionAnomaly A hBpos hγ₀ hγ₁ (hm_large B hBmem) hden hcond⟩
end SubsegmentGeometry
/-! ### Combinatorial and Probabilistic Good-Sample Guarantees (Lemma 3) -/

section GoodSampleProbability
private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx' := ha x (Finset.mem_insert_self x s)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ (ha i (Finset.mem_insert_of_mem hi)).1
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    nlinarith [mul_le_mul_of_nonneg_left (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (sub_nonneg.mpr hx'.2), mul_nonneg hx'.1 hsum0]

/-- Explicit bijection between `Bool × Fin (rQ + 1) × Fin B` and `Fin (B * 2 * (rQ + 1))`. -/
private def samplingIndexEquiv (B rQ : ℕ) (hB : 0 < B) :
    Bool × Fin (rQ + 1) × Fin B ≃ Fin (B * 2 * (rQ + 1)) where
  toFun p :=
    ⟨(2 * p.2.1.1 + if p.1 then 1 else 0) * B + p.2.2.1, by
      have hk := p.2.1.2; have hm := p.2.2.2
      have h1 : 2 * p.2.1.1 + (if p.1 then 1 else 0) + 1 ≤ 2 * (rQ + 1) := by
        cases p.1 <;> simp <;> omega
      have h2 := Nat.mul_le_mul_right B h1
      have h3 : (2 * p.2.1.1 + if p.1 then 1 else 0) * B + p.2.2.1 <
          (2 * p.2.1.1 + (if p.1 then 1 else 0) + 1) * B := by nlinarith
      have h4 : 2 * (rQ + 1) * B = B * 2 * (rQ + 1) := by ring
      omega⟩
  invFun i :=
    (decide (i.1 / B % 2 = 1),
     ⟨i.1 / B / 2, by
       have hi0 := i.2
       have hmul : B * 2 * (rQ + 1) = B * (2 * (rQ + 1)) := Nat.mul_assoc B 2 (rQ + 1)
       have := Nat.div_lt_of_lt_mul (show i.1 < B * (2 * (rQ + 1)) by omega); omega⟩,
     ⟨i.1 % B, Nat.mod_lt i.1 hB⟩)
  left_inv := fun ⟨l, k, mk⟩ ↦ by
    have hdiv : ((2 * k.1 + if l then 1 else 0) * B + mk.1) / B =
        2 * k.1 + if l then 1 else 0 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt mk.2, Nat.zero_add]
    ext
    · simp only [hdiv]; cases l <;> simp
    · simp only [hdiv]; cases l
      · simp
      · simp; omega
    · simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt mk.2]
  right_inv i := by
    ext; simp only
    have hqmod : 2 * (i.1 / B / 2) + (if decide (i.1 / B % 2 = 1) then 1 else 0) = i.1 / B := by
      rcases Nat.mod_two_eq_zero_or_one (i.1 / B) with h | h <;> simp [h] <;> omega
    rw [hqmod, Nat.div_add_mod' i.1 B]

/-- Deterministic counting form of Lemma 3: if at most `B` sub-segments are anomalous, at least
half (`B ^ (rQ + 1)`) of the `2 * B ^ (rQ + 1)` sampling choices `(l, mk)` are non-anomalous. -/
theorem card_nonanomalous_samplingParams_ge {m B rQ : ℕ} {A : AnomalyPartition m}
    (hB : 0 < B) (hN : subsegmentAnomCount m B rQ A ≤ B) :
    B ^ (rQ + 1) ≤
      (Finset.univ.filter fun p : Bool × (Fin (rQ + 1) → Fin B) ↦
        ¬ IsAnomalousSet A (samplingUnion m B rQ p.1 p.2)).card := by
  let e := samplingIndexEquiv B rQ hB
  let N (l : Bool) (k : Fin (rQ + 1)) : ℕ :=
    (Finset.univ.filter fun x : Fin B ↦ IsAnomalousSet A (subsegment m B rQ (e (l, k, x)))).card
  have hN_le : ∀ l k, N l k ≤ B := fun l k ↦ by
    simpa [Fintype.card_fin] using Finset.card_le_univ
      (Finset.univ.filter fun x : Fin B ↦ IsAnomalousSet A (subsegment m B rQ (e (l, k, x))))
  have hN_sum : ∑ l : Bool, ∑ k : Fin (rQ + 1), N l k = subsegmentAnomCount m B rQ A := by
    rw [subsegmentAnomCount_def, show (∑ l : Bool, ∑ k : Fin (rQ + 1), N l k) =
        (Finset.univ.filter fun p : Bool × Fin (rQ + 1) × Fin B ↦
          IsAnomalousSet A (subsegment m B rQ (e p))).card by
      simp only [N, Finset.card_filter, Fintype.sum_prod_type]]
    exact Finset.card_bij (fun p _ ↦ e p) (fun _ hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ e.injective h) fun idx hidx ↦ ⟨e.symm idx, by simpa using hidx, by simp⟩
  have hmem_sampling : ∀ l (mk : Fin (rQ + 1) → Fin B),
      ¬ IsAnomalousSet A (samplingUnion m B rQ l mk) ↔
        ∀ k : Fin (rQ + 1), ¬ IsAnomalousSet A (subsegment m B rQ (e (l, k, mk k))) := by
    intro l mk; rw [isAnomalousSet_iff]; constructor
    · intro h k hk; obtain ⟨i, hi, hiA⟩ := (isAnomalousSet_iff A _).mp hk
      exact h ⟨i, (mem_samplingUnion _ _ _ _ _ _).mpr ⟨k, (e (l, k, mk k)).2,
        by convert hi using 2; exact Fin.ext rfl⟩, hiA⟩
    · rintro h ⟨i, hi, hiA⟩; obtain ⟨k, _, hsub⟩ := (mem_samplingUnion _ _ _ _ _ _).mp hi
      exact h k ((isAnomalousSet_iff A _).mpr ⟨i, by convert hsub using 2; exact Fin.ext rfl, hiA⟩)
  have hcard_slice : ∀ l : Bool,
      (Finset.univ.filter fun mk : Fin (rQ + 1) → Fin B ↦
          ¬ IsAnomalousSet A (samplingUnion m B rQ l mk)).card =
        ∏ k : Fin (rQ + 1), (B - N l k) := by
    intro l
    let good (k : Fin (rQ + 1)) : Finset (Fin B) :=
      Finset.univ.filter fun x ↦ ¬ IsAnomalousSet A (subsegment m B rQ (e (l, k, x)))
    rw [show (Finset.univ.filter fun mk : Fin (rQ + 1) → Fin B ↦
          ¬ IsAnomalousSet A (samplingUnion m B rQ l mk)) = Fintype.piFinset good by
        ext mk; simp [good, hmem_sampling], Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hpart : (good k).card + N l k = B := by
      simpa [good, N, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B)))
          (p := fun x ↦ ¬ IsAnomalousSet A (subsegment m B rQ (e (l, k, x))))
    omega
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hslice_real : ∀ l : Bool,
      (B : ℝ) ^ (rQ + 1) * (1 - (∑ k : Fin (rQ + 1), (N l k : ℝ)) / (B : ℝ)) ≤
        ((∏ k : Fin (rQ + 1), (B - N l k) : ℕ) : ℝ) := fun l ↦ by
    rw [Nat.cast_prod, show ∏ k : Fin (rQ + 1), ((B - N l k : ℕ) : ℝ) =
        ∏ k : Fin (rQ + 1), ((B : ℝ) - (N l k : ℝ)) from
      Finset.prod_congr rfl fun k _ ↦ Nat.cast_sub (hN_le l k)]
    simp_rw [show ∀ k : Fin (rQ + 1), (B : ℝ) - (N l k : ℝ) =
        (B : ℝ) * (1 - (N l k : ℝ) / (B : ℝ)) from fun k ↦ by field_simp [hBpos.ne'],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbern := prod_one_sub_ge_one_sub_sum Finset.univ (fun k ↦ (N l k : ℝ) / (B : ℝ))
      (fun k _ ↦ ⟨by positivity, (div_le_one hBpos).mpr (Nat.cast_le.mpr (hN_le l k))⟩)
    rwa [← Finset.sum_div] at hbern
  have hsumR : (∑ k : Fin (rQ + 1), (N false k : ℝ)) +
      (∑ k : Fin (rQ + 1), (N true k : ℝ)) ≤ (B : ℝ) := by
    have hsum_le : ∑ l : Bool, ∑ k : Fin (rQ + 1), N l k ≤ B := hN_sum ▸ hN
    rw [Fintype.sum_bool, add_comm] at hsum_le; exact_mod_cast hsum_le
  have hdiv_le : ((∑ k : Fin (rQ + 1), (N false k : ℝ)) +
      (∑ k : Fin (rQ + 1), (N true k : ℝ))) / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr hsumR
  have hadd := add_le_add (hslice_real false) (hslice_real true)
  rw [show (B : ℝ) ^ (rQ + 1) * (1 - (∑ k, (N false k : ℝ)) / (B : ℝ)) +
      (B : ℝ) ^ (rQ + 1) * (1 - (∑ k, (N true k : ℝ)) / (B : ℝ)) =
    (B : ℝ) ^ (rQ + 1) * (2 - ((∑ k, (N false k : ℝ)) +
      (∑ k, (N true k : ℝ))) / (B : ℝ)) by ring] at hadd
  have hfinalR : ((B ^ (rQ + 1) : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun p : Bool × (Fin (rQ + 1) → Fin B) ↦
        ¬ IsAnomalousSet A (samplingUnion m B rQ p.1 p.2)).card : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [← Finset.card_filter, hcard_slice, Nat.cast_add]
    have hpow : ((B ^ (rQ + 1) : ℕ) : ℝ) = (B : ℝ) ^ (rQ + 1) := by push_cast; rfl
    nlinarith [pow_pos hBpos (rQ + 1)]
  exact_mod_cast hfinalR

/-- Lemma 3 (single-trial probability bound): when `l` is uniform on `Bool`, `mk` has
coordinatewise uniform laws on `Fin B`, and `l` and all `mk k` are mutually independent,
a single random subsample `samplingUnion m B rQ (l ω) (mk ω)` is non-anomalous with
probability at least `1 / 2`. -/
theorem prob_good_sample_single {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m B rQ : ℕ} {A : AnomalyPartition m}
    (hB : 0 < B) (hN : subsegmentAnomCount m B rQ A ≤ B)
    (l : Ω → Bool) (mk : Ω → Fin (rQ + 1) → Fin B)
    (hl : HasLaw l (Measure.uniformOfFinset (Finset.univ : Finset Bool)) P)
    (hmk : ∀ k : Fin (rQ + 1),
      HasLaw (fun ω ↦ mk ω k) (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) P)
    (hl_indep : l ⟂ᵢ[P] mk) (hmk_indep : iIndepFun (fun k ω ↦ mk ω k) P) :
    (1 / 2 : ℝ) ≤ P.real {ω | ¬ IsAnomalousSet A (samplingUnion m B rQ (l ω) (mk ω))} := by
  let μl : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  let μk : Measure (Fin B) := Measure.uniformOfFinset (Finset.univ : Finset (Fin B))
  let μprod : Measure (Bool × (Fin (rQ + 1) → Fin B)) := μl.prod (Measure.pi fun _ ↦ μk)
  have hlaw_pair : HasLaw (fun ω ↦ (l ω, mk ω)) μprod P :=
    (indepFun_iff_hasLaw_prodMk_prod hl (hmk_indep.hasLaw_pi hmk)).mp hl_indep
  let goodSet : Finset (Bool × (Fin (rQ + 1) → Fin B)) :=
    Finset.univ.filter fun p ↦ ¬ IsAnomalousSet A (samplingUnion m B rQ p.1 p.2)
  rw [show {ω | ¬ IsAnomalousSet A (samplingUnion m B rQ (l ω) (mk ω))} =
      {ω | (l ω, mk ω) ∈ goodSet} by ext ω; simp [goodSet],
    hlaw_pair.measureReal_eq (p := fun p ↦ p ∈ goodSet) MeasurableSet.of_discrete]
  have hfin_k : IsFiniteMeasure μk := ⟨by
    rw [Measure.uniformOfFinset_apply]
    exact ENNReal.div_lt_top (by simp) (by simp [Fintype.card_fin, hB.ne'])⟩
  have hsig : ∀ _ : Fin (rQ + 1), SigmaFinite μk := fun _ ↦ inferInstance
  have hpt : ∀ p : Bool × (Fin (rQ + 1) → Fin B),
      μprod {p} = (((2 * B ^ (rQ + 1) : ℕ) : ENNReal))⁻¹ := fun p ↦ by
    rw [show ({p} : Set (Bool × (Fin (rQ + 1) → Fin B))) =
        ({p.1} : Set Bool) ×ˢ (Set.univ.pi fun k ↦ {p.2 k}) by
          ext q; simp [Prod.ext_iff, funext_iff], Measure.prod_prod, Measure.pi_pi]
    simp_rw [show μl {p.1} = (2 : ENNReal)⁻¹ by simp [μl],
      show ∀ k : Fin (rQ + 1), μk {p.2 k} = (B : ENNReal)⁻¹ from fun k ↦ by
        simp [μk, Fintype.card_fin],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow,
      ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp))]
    congr 1; push_cast; ring
  have hmeas_sum : μprod ↑goodSet =
      (goodSet.card : ENNReal) * (((2 * B ^ (rQ + 1) : ℕ) : ENNReal))⁻¹ := by
    rw [← sum_measure_singleton]; simp_rw [hpt, Finset.sum_const, nsmul_eq_mul]
  change (1 / 2 : ℝ) ≤ μprod.real (↑goodSet : Set (Bool × (Fin (rQ + 1) → Fin B)))
  rw [measureReal_def, hmeas_sum, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hcardR : (B ^ (rQ + 1) : ℝ) ≤ (goodSet.card : ℝ) := by
    exact_mod_cast card_nonanomalous_samplingParams_ge (A := A) hB hN
  push_cast; linarith

/-- Lemma 3 (multi-trial probability bound): across `J` independent trials each succeeding with
probability at least `1 / 2`, at least one trial yields a non-anomalous subsample with
probability at least `1 - (1 / 2) ^ J`. -/
theorem prob_exists_good_sample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m B rQ J : ℕ} {A : AnomalyPartition m}
    (l : Fin J → Ω → Bool) (mk : Fin J → Ω → Fin (rQ + 1) → Fin B)
    (hmeas : ∀ j : Fin J, AEMeasurable (fun ω ↦ (l j ω, mk j ω)) P)
    (hindep : iIndepFun (fun j ω ↦ (l j ω, mk j ω)) P)
    (hprob : ∀ j : Fin J,
      (1 / 2 : ℝ) ≤ P.real {ω | ¬ IsAnomalousSet A (samplingUnion m B rQ (l j ω) (mk j ω))}) :
    1 - (1 / 2 : ℝ) ^ J ≤
      P.real {ω | ∃ j : Fin J, ¬ IsAnomalousSet A (samplingUnion m B rQ (l j ω) (mk j ω))} := by
  let badSet : Set (Bool × (Fin (rQ + 1) → Fin B)) :=
    {p | IsAnomalousSet A (samplingUnion m B rQ p.1 p.2)}
  have hbad_meas : MeasurableSet badSet := MeasurableSet.of_discrete
  let E : Fin J → Set Ω := fun j ↦ (fun ω ↦ (l j ω, mk j ω)) ⁻¹' badSet
  have hInter_null : NullMeasurableSet (⋂ j : Fin J, E j) P :=
    NullMeasurableSet.iInter fun j ↦ (hmeas j).nullMeasurableSet_preimage hbad_meas
  have huniv1 : P.real Set.univ = 1 := by simp [measureReal_def]
  have hE_le : ∀ j : Fin J, P.real (E j) ≤ (1 / 2 : ℝ) := fun j ↦ by
    have hgood_null : NullMeasurableSet
        {ω | ¬ IsAnomalousSet A (samplingUnion m B rQ (l j ω) (mk j ω))} P :=
      (hmeas j).nullMeasurableSet_preimage (MeasurableSet.of_discrete
        (s := {p : Bool × (Fin (rQ + 1) → Fin B) |
          ¬ IsAnomalousSet A (samplingUnion m B rQ p.1 p.2)}))
    rw [show E j = {ω | ¬ IsAnomalousSet A (samplingUnion m B rQ (l j ω) (mk j ω))}ᶜ by
      ext ω; simp [E, badSet], measureReal_compl₀ hgood_null, huniv1]; linarith [hprob j]
  have hInter_real : P.real (⋂ j : Fin J, E j) = ∏ j : Fin J, P.real (E j) := by
    rw [measureReal_def, show P (⋂ j : Fin J, E j) = ∏ j : Fin J, P (E j) by
      simpa [E] using hindep.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ ↦ badSet)
        (fun _ _ ↦ hbad_meas), ENNReal.toReal_prod]; rfl
  have hprod_le : ∏ j : Fin J, P.real (E j) ≤ (1 / 2 : ℝ) ^ J :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j _ ↦ hE_le j).trans (by simp)
  rw [show {ω | ∃ j : Fin J, ¬ IsAnomalousSet A (samplingUnion m B rQ (l j ω) (mk j ω))} =
      (⋂ j : Fin J, E j)ᶜ by ext ω; simp [E, badSet],
    measureReal_compl₀ hInter_null, huniv1, hInter_real]
  linarith
end GoodSampleProbability
/-! ### Gaussian Elimination, Difference Bounds, and Determinants (Lemmas 5–7) -/

section GaussianAndDeterminant
/-- Binary-tree tuple type `α^{2^s}` used to index iterated Gaussian reduction terms. -/
@[expose, reducible]
def PairPow (α : Type*) : ℕ → Type _
  | 0 => α
  | s + 1 => PairPow α s × PairPow α s
namespace PairPow
/-- Apply a map to every leaf of a `PairPow α s` tree. -/
def map {α β : Type*} (g : α → β) : ∀ {s : ℕ}, PairPow α s → PairPow β s
  | 0, x => g x
  | _ + 1, (x₀, x₁) => (map g x₀, map g x₁)
@[simp] lemma map_zero {α β : Type*} (g : α → β) (x : α) : map g (s := 0) x = g x := by rfl
@[simp] lemma map_succ {α β : Type*} (g : α → β) {s : ℕ} (x₀ x₁ : PairPow α s) :
    map g (s := s + 1) (x₀, x₁) = (map g x₀, map g x₁) := by rfl

/-- Entrywise binary operation on two `PairPow` trees of the same depth. -/
def zipWith {α β γ : Type*} (op : α → β → γ) :
    ∀ {s : ℕ}, PairPow α s → PairPow β s → PairPow γ s
  | 0, x, y => op x y
  | _ + 1, (x₀, x₁), (y₀, y₁) => (zipWith op x₀ y₀, zipWith op x₁ y₁)

/-- Universal predicate over all leaves of a `PairPow α s` tree. -/
def all {α : Type*} (P : α → Prop) : ∀ {s : ℕ}, PairPow α s → Prop
  | 0, x => P x
  | _ + 1, (x₀, x₁) => all P x₀ ∧ all P x₁
@[simp] lemma all_zero {α : Type*} (P : α → Prop) (x : α) : all P (s := 0) x ↔ P x := by rfl
@[simp] lemma all_succ {α : Type*} (P : α → Prop) {s : ℕ} (x₀ x₁ : PairPow α s) :
    all P (s := s + 1) (x₀, x₁) ↔ all P x₀ ∧ all P x₁ := by rfl
end PairPow
instance instFintypePairPow {α : Type*} [Fintype α] : ∀ s : ℕ, Fintype (PairPow α s)
  | 0 => inferInstanceAs (Fintype α)
  | s + 1 => @instFintypeProd _ _ (instFintypePairPow s) (instFintypePairPow s)

instance instDecidableEqPairPow {α : Type*} [DecidableEq α] :
    ∀ s : ℕ, DecidableEq (PairPow α s)
  | 0 => inferInstanceAs (DecidableEq α)
  | s + 1 => @instDecidableEqProd _ _ (instDecidableEqPairPow s) (instDecidableEqPairPow s)

instance instAddPairPow {α : Type*} [Add α] (s : ℕ) : Add (PairPow α s) where
  add := PairPow.zipWith (· + ·)
@[simp] lemma pairPow_add_succ {α : Type*} [Add α] {s : ℕ} (x₀ x₁ y₀ y₁ : PairPow α s) :
    ((x₀, x₁) : PairPow α (s + 1)) + (y₀, y₁) =
      ((x₀ + y₀, x₁ + y₁) : PairPow α (s + 1)) := by rfl
private lemma sum_pairPow_succ {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (s : ℕ) (F : PairPow α (s + 1) → M) :
    ∑ u : PairPow α (s + 1), F u = ∑ u₀ : PairPow α s, ∑ u₁ : PairPow α s, F (u₀, u₁) :=
  Fintype.sum_prod_type F

/-- Recursive Gaussian reduction matrix `M^{(s)}` after `s` elimination steps (0-based). -/
noncomputable def gaussStepM {d : ℕ} (M₀ : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => M₀
  | s + 1 =>
    if hs : s < d then
      let M := gaussStepM M₀ s; let sFin : Fin d := ⟨s, hs⟩
      Matrix.of fun i j ↦
        if s + 1 ≤ i.1 ∧ s + 1 ≤ j.1 then
          (M i j * M sFin sFin - M i sFin * M sFin j) / M sFin sFin
        else if s + 1 ≤ i.1 ∧ j.1 ≤ s then 0
        else M i j
    else gaussStepM M₀ s
lemma gaussStepM_zero {d : ℕ} (M₀ : Matrix (Fin d) (Fin d) ℝ) : gaussStepM M₀ 0 = M₀ := by rfl
lemma gaussStepM_succ_of_lt {d : ℕ} (M₀ : Matrix (Fin d) (Fin d) ℝ) {s : ℕ} (hs : s < d) :
    let M := gaussStepM M₀ s; let sFin : Fin d := ⟨s, hs⟩
    gaussStepM M₀ (s + 1) = Matrix.of fun i j ↦
      if s + 1 ≤ i.1 ∧ s + 1 ≤ j.1 then
        (M i j * M sFin sFin - M i sFin * M sFin j) / M sFin sFin
      else if s + 1 ≤ i.1 ∧ j.1 ≤ s then 0
      else M i j := by simp [gaussStepM, hs]

/-- Diagonal pivot `M^{(t)}_{t, t}` at step `t` (totalized to `0` if `d ≤ t`). -/
noncomputable def gaussPivot {d : ℕ} (M₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) : ℝ :=
  if ht : t < d then gaussStepM M₀ t ⟨t, ht⟩ ⟨t, ht⟩ else 0
lemma gaussPivot_of_lt {d : ℕ} (M₀ : Matrix (Fin d) (Fin d) ℝ) {t : ℕ} (ht : t < d) :
    gaussPivot M₀ t = gaussStepM M₀ t ⟨t, ht⟩ ⟨t, ht⟩ := by simp [gaussPivot, ht]

/-- Determinant preservation across Gaussian elimination steps: `det M₀ = ∏ t, M^{(t)}_{t, t}`
whenever every pivot `M^{(t)}_{t, t}` is nonzero. -/
theorem det_eq_prod_gaussStepM {d : ℕ} (M₀ : Matrix (Fin d) (Fin d) ℝ)
    (hpiv : ∀ t : Fin d, gaussStepM M₀ t.1 t t ≠ 0) :
    M₀.det = ∏ t : Fin d, gaussStepM M₀ t.1 t t := by
  have hinv : ∀ s : ℕ, s ≤ d → (gaussStepM M₀ s).det = M₀.det ∧
      (∀ i j : Fin d, j.1 < s → j.1 < i.1 → gaussStepM M₀ s i j = 0) := by
    intro s hs; induction s with
    | zero => exact ⟨rfl, fun _ _ h _ ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ s ih =>
      obtain ⟨ih_det, ih_zero⟩ := ih (Nat.le_of_succ_le hs)
      have hsd : s < d := hs; let sFin : Fin d := ⟨s, hsd⟩
      have hpiv_s : gaussStepM M₀ s sFin sFin ≠ 0 := hpiv sFin
      let L : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (if i = j then 1 else 0) +
        if sFin < i ∧ j = sFin then -(gaussStepM M₀ s i sFin / gaussStepM M₀ s sFin sFin)
        else 0
      have hL_lower : L.IsLowerTriangular := fun i j hij ↦ by
        have hij' : i < j := hij
        have hnot : ¬ (sFin < i ∧ j = sFin) := fun h ↦ (h.1.trans hij').ne h.2.symm
        simp [L, hij'.ne, hnot]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_lower]
        exact Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = sFin <;> simp [L, hi]
      have hLM : gaussStepM M₀ (s + 1) = L * gaussStepM M₀ s := by
        ext i j; rw [gaussStepM_succ_of_lt M₀ hsd, Matrix.of_apply, Matrix.mul_apply]
        have hsum : (∑ k : Fin d, L i k * gaussStepM M₀ s k j) = gaussStepM M₀ s i j +
            (if sFin < i then -(gaussStepM M₀ s i sFin / gaussStepM M₀ s sFin sFin) *
              gaussStepM M₀ s sFin j else 0) := by
          simp only [L, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
            Finset.sum_add_distrib]
          congr 1; · simp
          · by_cases his : sFin < i <;> simp [his]
        rw [hsum]
        by_cases hi : s + 1 ≤ i.1
        · have his : sFin < i := hi; simp only [his, ↓reduceIte]
          by_cases hj : s + 1 ≤ j.1
          · simp only [hi, hj, and_self, ↓reduceIte]
            dsimp only [sFin] at hpiv_s ⊢; field_simp [hpiv_s]; ring
          · have hjs : j.1 ≤ s := by omega
            simp only [hi, hj, and_false, ↓reduceIte, hjs, and_self]
            rcases eq_or_lt_of_le hjs with hjeq | hjlt
            · rw [show j = sFin from Fin.ext hjeq]
              dsimp only [sFin] at hpiv_s ⊢; field_simp [hpiv_s]; ring
            · simp [ih_zero sFin j hjlt hjlt, ih_zero i j hjlt (hjlt.trans his)]
        · have his : ¬ sFin < i := by change ¬ s < i.1; omega
          simp only [show ¬ (s + 1 ≤ i.1 ∧ s + 1 ≤ j.1) by omega, ↓reduceIte,
            show ¬ (s + 1 ≤ i.1 ∧ j.1 ≤ s) by omega, his]; ring
      refine ⟨by rw [hLM, Matrix.det_mul, hL_det, one_mul, ih_det], fun i j hjs hji ↦ ?_⟩
      rw [gaussStepM_succ_of_lt M₀ hsd, Matrix.of_apply]
      by_cases hi : s + 1 ≤ i.1
      · simp [hi, (Nat.le_of_lt_succ hjs), show ¬ s + 1 ≤ j.1 by omega]
      · simp only [show ¬ (s + 1 ≤ i.1 ∧ s + 1 ≤ j.1) by omega, ↓reduceIte,
          show ¬ (s + 1 ≤ i.1 ∧ j.1 ≤ s) by omega]
        exact ih_zero i j (by omega) hji
  obtain ⟨hdet, hzero⟩ := hinv d le_rfl
  have hdiag : ∀ t : Fin d, gaussStepM M₀ d t t = gaussStepM M₀ t.1 t t := fun t ↦ by
    have hstep : ∀ s : ℕ, t.1 ≤ s → s ≤ d → gaussStepM M₀ s t t = gaussStepM M₀ t.1 t t := by
      intro s hts hsd; induction s with
      | zero => simp [Nat.le_zero.mp hts]
      | succ s ih =>
        rcases eq_or_lt_of_le hts with heq | hlt
        · rw [← heq]
        · rw [gaussStepM_succ_of_lt M₀ hsd, Matrix.of_apply]
          simp only [show ¬ (s + 1 ≤ t.1 ∧ s + 1 ≤ t.1) by omega, ↓reduceIte,
            show ¬ (s + 1 ≤ t.1 ∧ t.1 ≤ s) by omega]
          exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hsd)
    exact hstep d (Nat.le_of_lt t.2) le_rfl
  rw [← hdet, Matrix.det_of_isUpperTriangular fun i j hij ↦ hzero i j j.2 hij]
  exact Finset.prod_congr rfl fun t _ ↦ hdiag t

/-- Recursive minor term `m^{(s)}_i(u)` over an arbitrary ring `R` (0-based `s, i`). -/
def mTermRing {R : Type*} [Ring R] (f : ℕ → ℕ → R) : (s : ℕ) → ℕ → PairPow ℕ s → R
  | 0, i, u => f i u
  | s + 1, i, (u₀, u₁) =>
    mTermRing f s i u₀ * mTermRing f s s u₁ - mTermRing f s s u₀ * mTermRing f s i u₁
@[simp] lemma mTermRing_zero {R : Type*} [Ring R] (f : ℕ → ℕ → R) (i u : ℕ) :
    mTermRing f 0 i u = f i u := by rfl
@[simp] lemma mTermRing_succ {R : Type*} [Ring R] (f : ℕ → ℕ → R) (s i : ℕ)
    (u₀ u₁ : PairPow ℕ s) : mTermRing f (s + 1) i (u₀, u₁) =
    mTermRing f s i u₀ * mTermRing f s s u₁ - mTermRing f s s u₀ * mTermRing f s i u₁ := by rfl

/-- Real-valued recursive minor term `m^{(s)}_i(u)` (0-based `s, i`). -/
noncomputable def mTerm (f : ℕ → ℕ → ℝ) (s i : ℕ) (u : PairPow ℕ s) : ℝ := mTermRing f s i u
lemma mTerm_def (f : ℕ → ℕ → ℝ) (s i : ℕ) (u : PairPow ℕ s) :
    mTerm f s i u = mTermRing f s i u := by rfl
@[simp] lemma mTerm_zero (f : ℕ → ℕ → ℝ) (i u : ℕ) : mTerm f 0 i u = f i u := by rfl
@[simp] lemma mTerm_succ (f : ℕ → ℕ → ℝ) (s i : ℕ) (u₀ u₁ : PairPow ℕ s) :
    mTerm f (s + 1) i (u₀, u₁) =
      mTerm f s i u₀ * mTerm f s s u₁ - mTerm f s s u₀ * mTerm f s i u₁ := by rfl

/-- Base design function `f_a(i, u) = (u / n)^i` for Setting 1(a). -/
noncomputable def fSettingA (n i u : ℕ) : ℝ := ((u : ℝ) / (n : ℝ)) ^ i
lemma fSettingA_def (n i u : ℕ) : fSettingA n i u = ((u : ℝ) / (n : ℝ)) ^ i := by rfl

/-- Base design function `f_b(i, u) = ((u + D)/n)^{i+1} - (u/n)^{i+1}` for Setting 1(b). -/
noncomputable def fSettingB (n D i u : ℕ) : ℝ :=
  ((u + D : ℝ) / (n : ℝ)) ^ (i + 1) - ((u : ℝ) / (n : ℝ)) ^ (i + 1)
lemma fSettingB_def (n D i u : ℕ) : fSettingB n D i u =
    ((u + D : ℝ) / (n : ℝ)) ^ (i + 1) - ((u : ℝ) / (n : ℝ)) ^ (i + 1) := by rfl

/-- Lemma 5: closed-form expansion of `gaussStepM M₀ s i j` for
`M₀ = X_Uᵀ X_U` when the design matrix entries match `f k.1 (u.1.1 + 1)`. -/
theorem lemma_simplifyM {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) (U : Finset (Fin m))
    (f : ℕ → ℕ → ℝ) (hX : ∀ (u : U) (k : Fin d), X u.1 k = f k.1 (u.1.1 + 1)) :
    let M₀ := (restrictedDesign X U)ᵀ * restrictedDesign X U
    ∀ (s : ℕ) (i j : Fin d), s ≤ i.1 → s ≤ j.1 →
      (∀ t : Fin s, gaussPivot M₀ t.1 ≠ 0) →
      gaussStepM M₀ s i j =
        (∑ u : PairPow U s,
            mTerm f s i.1 (PairPow.map (fun u : U ↦ u.1.1 + 1) u) *
              mTerm f s j.1 (PairPow.map (fun u : U ↦ u.1.1 + 1) u)) /
          ∏ t : Fin s, (2 * gaussPivot M₀ t.1) ^ (2 ^ (s - 1 - t.1)) := by
  intro M₀ s
  let D (t : ℕ) : ℝ := ∏ r : Fin t, (2 * gaussPivot M₀ r.1) ^ (2 ^ (t - 1 - r.1))
  let S (t a b : ℕ) : ℝ :=
    ∑ u : PairPow U t, mTerm f t a (PairPow.map (fun u : U ↦ u.1.1 + 1) u) *
      mTerm f t b (PairPow.map (fun u : U ↦ u.1.1 + 1) u)
  have hD_succ : ∀ t : ℕ, D (t + 1) = (D t) ^ 2 * (2 * gaussPivot M₀ t) := fun t ↦ by
    dsimp only [D]; rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_last, add_tsub_cancel_right, tsub_self, pow_zero, pow_one,
      Fin.val_castSucc]
    congr 1; rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr := r.2; rw [show t - r.1 = (t - 1 - r.1) + 1 by omega, pow_succ, pow_mul]
  have hS_succ : ∀ t a b : ℕ, S (t + 1) a b =
      2 * (S t a b * S t t t - S t a t * S t t b) := fun t a b ↦ by
    dsimp only [S]; rw [sum_pairPow_succ]; simp only [PairPow.map_succ, mTerm_succ]
    let g (c : ℕ) (u : PairPow U t) : ℝ := mTerm f t c (PairPow.map (fun u : U ↦ u.1.1 + 1) u)
    have hsplit : ∀ u₀ u₁ : PairPow U t,
        (g a u₀ * g t u₁ - g t u₀ * g a u₁) * (g b u₀ * g t u₁ - g t u₀ * g b u₁) =
          (g a u₀ * g b u₀) * (g t u₁ * g t u₁) + (g t u₀ * g t u₀) * (g a u₁ * g b u₁) -
            (g a u₀ * g t u₀) * (g t u₁ * g b u₁) - (g t u₀ * g b u₀) * (g a u₁ * g t u₁) :=
      fun _ _ ↦ by ring
    change ∑ u₀, ∑ u₁, (g a u₀ * g t u₁ - g t u₀ * g a u₁) *
        (g b u₀ * g t u₁ - g t u₀ * g b u₁) =
      2 * ((∑ u, g a u * g b u) * (∑ u, g t u * g t u) -
        (∑ u, g a u * g t u) * (∑ u, g t u * g b u))
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]; ring
  induction s with
  | zero =>
    intro i j _ _ _
    simp only [gaussStepM_zero, Fin.prod_univ_zero, div_one]
    change M₀ i j = S 0 i.1 j.1
    simp only [M₀, Matrix.mul_apply, Matrix.transpose_apply, restrictedDesign_apply, hX, S]; rfl
  | succ s ih =>
    intro i j hsi hsj hpiv
    have hsd : s < d := by omega
    let sFin : Fin d := ⟨s, hsd⟩
    have hpiv_lt : ∀ t : Fin s, gaussPivot M₀ t.1 ≠ 0 :=
      fun t ↦ hpiv ⟨t.1, Nat.lt_succ_of_lt t.2⟩
    have hpiv_s : gaussPivot M₀ s ≠ 0 := hpiv ⟨s, Nat.lt_succ_self s⟩
    have hMs_ne : gaussStepM M₀ s sFin sFin ≠ 0 := by rwa [← gaussPivot_of_lt M₀ hsd]
    have hD_ne : D s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (mul_ne_zero two_ne_zero (hpiv_lt r))
    have hD_succ_ne : D (s + 1) ≠ 0 := by
      rw [hD_succ]; exact mul_ne_zero (pow_ne_zero 2 hD_ne) (mul_ne_zero two_ne_zero hpiv_s)
    change gaussStepM M₀ (s + 1) i j = S (s + 1) i.1 j.1 / D (s + 1)
    rw [gaussStepM_succ_of_lt M₀ hsd, Matrix.of_apply]
    simp only [hsi, hsj, and_self, ↓reduceIte]
    rw [eq_div_iff hD_succ_ne, hD_succ, hS_succ, gaussPivot_of_lt M₀ hsd,
      show (gaussStepM M₀ s i j * gaussStepM M₀ s sFin sFin -
          gaussStepM M₀ s i sFin * gaussStepM M₀ s sFin j) /
          gaussStepM M₀ s sFin sFin * ((D s) ^ 2 * (2 * gaussStepM M₀ s sFin sFin)) =
        2 * ((gaussStepM M₀ s i j * D s) * (gaussStepM M₀ s sFin sFin * D s) -
          (gaussStepM M₀ s i sFin * D s) * (gaussStepM M₀ s sFin j * D s)) by
        field_simp [hMs_ne],
      ih i j (Nat.le_of_succ_le hsi) (Nat.le_of_succ_le hsj) hpiv_lt,
      ih sFin sFin le_rfl le_rfl hpiv_lt,
      ih i sFin (Nat.le_of_succ_le hsi) le_rfl hpiv_lt,
      ih sFin j le_rfl (Nat.le_of_succ_le hsj) hpiv_lt]
    change 2 * ((S s i.1 j.1 / D s * D s) * (S s s s / D s * D s) -
        (S s i.1 s / D s * D s) * (S s s j.1 / D s * D s)) =
      2 * (S s i.1 j.1 * S s s s - S s i.1 s * S s s j.1)
    field_simp [hD_ne]

/-- Specialization of Lemma 5 to Setting 1(a) (`trendDesignMatrix`). -/
theorem lemma_simplifyM_settingA (n rQ : ℕ) (U : Finset (Fin n)) :
    let M₀ := (restrictedDesign (trendDesignMatrix n rQ) U)ᵀ *
      restrictedDesign (trendDesignMatrix n rQ) U
    ∀ (s : ℕ) (i j : Fin (rQ + 1)), s ≤ i.1 → s ≤ j.1 →
      (∀ t : Fin s, gaussPivot M₀ t.1 ≠ 0) →
      gaussStepM M₀ s i j =
        (∑ u : PairPow U s,
            mTerm (fSettingA n) s i.1 (PairPow.map (fun u : U ↦ u.1.1 + 1) u) *
              mTerm (fSettingA n) s j.1 (PairPow.map (fun u : U ↦ u.1.1 + 1) u)) /
          ∏ t : Fin s, (2 * gaussPivot M₀ t.1) ^ (2 ^ (s - 1 - t.1)) :=
  lemma_simplifyM (trendDesignMatrix n rQ) U (fSettingA n) fun _ _ ↦ by simp [fSettingA_def]

/-- Specialization of Lemma 5 to Setting 1(b) (`diffDesignMatrix`). -/
theorem lemma_simplifyM_settingB (n D rQ : ℕ) (U : Finset (Fin (n - D))) :
    let M₀ := (restrictedDesign (diffDesignMatrix n D rQ) U)ᵀ *
      restrictedDesign (diffDesignMatrix n D rQ) U
    ∀ (s : ℕ) (i j : Fin rQ), s ≤ i.1 → s ≤ j.1 →
      (∀ t : Fin s, gaussPivot M₀ t.1 ≠ 0) →
      gaussStepM M₀ s i j =
        (∑ u : PairPow U s,
            mTerm (fSettingB n D) s i.1 (PairPow.map (fun u : U ↦ u.1.1 + 1) u) *
              mTerm (fSettingB n D) s j.1 (PairPow.map (fun u : U ↦ u.1.1 + 1) u)) /
          ∏ t : Fin s, (2 * gaussPivot M₀ t.1) ^ (2 ^ (s - 1 - t.1)) :=
  lemma_simplifyM (diffDesignMatrix n D rQ) U (fSettingB n D) fun _ _ ↦ by simp [fSettingB_def]

/-! ### Difference Bounds for `mTerm` (Lemma 6) -/
private lemma pow_sub_pow_abs_le {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    0 ≤ x ^ k - y ^ k ∧ x ^ k - y ^ k ≤ (k : ℝ) * (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx0 : 0 ≤ x := hy0.trans hyx
    rw [show x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) by ring]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hyx) (pow_nonneg hx0 k))
      (mul_nonneg hy0 ih.1), ?_⟩
    have h1 : (x - y) * x ^ k ≤ (x - y) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) (sub_nonneg.mpr hyx)
    have h2 : y * (x ^ k - y ^ k) ≤ 1 * ((k : ℝ) * (x - y)) :=
      mul_le_mul (hyx.trans hx1) ih.2 ih.1 zero_le_one
    push_cast; linarith
private lemma double_diff_pow_abs_le {b h δ : ℝ} (hb0 : 0 ≤ b) (hh0 : 0 ≤ h) (hδ0 : 0 ≤ δ)
    (hle : b + h + δ ≤ 1) (i : ℕ) :
    |((b + h + δ) ^ (i + 1) - (b + h) ^ (i + 1)) - ((b + δ) ^ (i + 1) - b ^ (i + 1))| ≤
      ((i + 1 : ℝ) ^ 2) * δ * h := by
  have haux : ∀ k : ℕ,
      |((b + h + δ) ^ k - (b + h) ^ k) - ((b + δ) ^ k - b ^ k)| ≤ (k * k : ℝ) * δ * h := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((b + h + δ) ^ (k + 1) - (b + h) ^ (k + 1)) - ((b + δ) ^ (k + 1) - b ^ (k + 1)) =
          (b + h + δ) * (((b + h + δ) ^ k - (b + h) ^ k) - ((b + δ) ^ k - b ^ k)) +
            h * ((b + δ) ^ k - b ^ k) + δ * ((b + h) ^ k - b ^ k) by ring]
      have h1 : |(b + h + δ) * (((b + h + δ) ^ k - (b + h) ^ k) - ((b + δ) ^ k - b ^ k))| ≤
          1 * ((k * k : ℝ) * δ * h) := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul hle ih (abs_nonneg _) zero_le_one
      have h2 := pow_sub_pow_abs_le hb0 (by linarith : b ≤ b + δ) (by linarith) k
      have h3 := pow_sub_pow_abs_le hb0 (by linarith : b ≤ b + h) (by linarith) k
      have habs2 : |h * ((b + δ) ^ k - b ^ k)| ≤ h * ((k : ℝ) * δ) := by
        rw [abs_mul, abs_of_nonneg hh0, abs_of_nonneg h2.1]
        exact mul_le_mul_of_nonneg_left (by simpa [add_sub_cancel_left] using h2.2) hh0
      have habs3 : |δ * ((b + h) ^ k - b ^ k)| ≤ δ * ((k : ℝ) * h) := by
        rw [abs_mul, abs_of_nonneg hδ0, abs_of_nonneg h3.1]
        exact mul_le_mul_of_nonneg_left (by simpa [add_sub_cancel_left] using h3.2) hδ0
      have hfin : 1 * ((k * k : ℝ) * δ * h) + h * ((k : ℝ) * δ) + δ * ((k : ℝ) * h) ≤
          (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * δ * h := by
        push_cast; nlinarith [mul_nonneg hδ0 hh0]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_; linarith
  simpa [sq] using haux (i + 1)
private lemma mTerm_bound_and_sub {f : ℕ → ℕ → ℝ} {P : ℕ → Prop}
    (hP_mono : ∀ u v : ℕ, P (u + v) → P u)
    {L : ℕ} {B C : ℕ → ℕ → ℝ} {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hB_nonneg : ∀ s i, 0 ≤ B s i) (hC_nonneg : ∀ s i, 0 ≤ C s i)
    (hB_step : ∀ s i, B (s + 1) i = 2 * B s i * B s s)
    (hC_step : ∀ s i, C (s + 1) i = 2 * (C s i * B s s + B s i * C s s))
    (hf_bound : ∀ i u, P u → |f i u| ≤ B 0 i * q)
    (hf_diff : ∀ i w l, P (w + l) → 1 ≤ l ∧ l ≤ L → |f i (w + l) - f i w| ≤ C 0 i * q * r) :
    (∀ s i (u : PairPow ℕ s), PairPow.all P u → |mTerm f s i u| ≤ B s i * q ^ (2 ^ s)) ∧
    (∀ s i (w l : PairPow ℕ s), PairPow.all P (w + l) →
      PairPow.all (fun x ↦ 1 ≤ x ∧ x ≤ L) l →
      |mTerm f s i (w + l) - mTerm f s i w| ≤ C s i * q ^ (2 ^ s) * r) := by
  have hall_mono : ∀ s (u v : PairPow ℕ s), PairPow.all P (u + v) → PairPow.all P u := by
    intro s u v huv; induction s with
    | zero => exact hP_mono u v huv
    | succ s ih => exact ⟨ih u.1 v.1 huv.1, ih u.2 v.2 huv.2⟩
  have hmain : ∀ s,
      (∀ i (u : PairPow ℕ s), PairPow.all P u → |mTerm f s i u| ≤ B s i * q ^ (2 ^ s)) ∧
      (∀ i (w l : PairPow ℕ s), PairPow.all P (w + l) →
        PairPow.all (fun x ↦ 1 ≤ x ∧ x ≤ L) l →
        |mTerm f s i (w + l) - mTerm f s i w| ≤ C s i * q ^ (2 ^ s) * r) := by
    intro s; induction s with
    | zero =>
      refine ⟨fun i u hu ↦ by simpa using hf_bound i u hu, fun i w l hwl hl ↦ ?_⟩
      simp only [PairPow.all_zero, mTerm_zero, pow_zero, pow_one] at hwl hl ⊢
      exact hf_diff i w l hwl hl
    | succ s ih =>
      obtain ⟨ih_b, ih_d⟩ := ih
      have hpow : q ^ (2 ^ s) * q ^ (2 ^ s) = q ^ (2 ^ (s + 1)) := by
        rw [← pow_add, show 2 ^ s + 2 ^ s = 2 ^ (s + 1) by ring]
      refine ⟨fun i u hu ↦ ?_, fun i w l hwl hl ↦ ?_⟩
      · obtain ⟨hu₁, hu₂⟩ : PairPow.all P u.1 ∧ PairPow.all P u.2 := hu
        rw [mTerm_succ]
        have htri : |mTerm f s i u.1 * mTerm f s s u.2 - mTerm f s s u.1 * mTerm f s i u.2| ≤
            |mTerm f s i u.1| * |mTerm f s s u.2| + |mTerm f s s u.1| * |mTerm f s i u.2| := by
          simpa [abs_mul] using abs_sub (mTerm f s i u.1 * mTerm f s s u.2)
            (mTerm f s s u.1 * mTerm f s i u.2)
        have h1 := mul_le_mul (ih_b i u.1 hu₁) (ih_b s u.2 hu₂) (abs_nonneg _)
          (mul_nonneg (hB_nonneg s i) (pow_nonneg hq _))
        have h2 := mul_le_mul (ih_b s u.1 hu₁) (ih_b i u.2 hu₂) (abs_nonneg _)
          (mul_nonneg (hB_nonneg s s) (pow_nonneg hq _))
        rw [hB_step, show 2 * B s i * B s s * q ^ (2 ^ (s + 1)) =
          (B s i * q ^ (2 ^ s)) * (B s s * q ^ (2 ^ s)) +
            (B s s * q ^ (2 ^ s)) * (B s i * q ^ (2 ^ s)) by rw [← hpow]; ring]
        linarith
      · obtain ⟨hwl₁, hwl₂⟩ : PairPow.all P (w.1 + l.1) ∧ PairPow.all P (w.2 + l.2) := hwl
        obtain ⟨hl₁, hl₂⟩ : PairPow.all (fun x ↦ 1 ≤ x ∧ x ≤ L) l.1 ∧
          PairPow.all (fun x ↦ 1 ≤ x ∧ x ≤ L) l.2 := hl
        change |(mTerm f s i (w.1 + l.1) * mTerm f s s (w.2 + l.2) -
              mTerm f s s (w.1 + l.1) * mTerm f s i (w.2 + l.2)) -
            (mTerm f s i w.1 * mTerm f s s w.2 - mTerm f s s w.1 * mTerm f s i w.2)| ≤
          C (s + 1) i * q ^ (2 ^ (s + 1)) * r
        rw [show (mTerm f s i (w.1 + l.1) * mTerm f s s (w.2 + l.2) -
              mTerm f s s (w.1 + l.1) * mTerm f s i (w.2 + l.2)) -
            (mTerm f s i w.1 * mTerm f s s w.2 - mTerm f s s w.1 * mTerm f s i w.2) =
            (mTerm f s i (w.1 + l.1) - mTerm f s i w.1) * mTerm f s s (w.2 + l.2) +
              mTerm f s i w.1 * (mTerm f s s (w.2 + l.2) - mTerm f s s w.2) -
              ((mTerm f s s (w.1 + l.1) - mTerm f s s w.1) * mTerm f s i (w.2 + l.2) +
                mTerm f s s w.1 * (mTerm f s i (w.2 + l.2) - mTerm f s i w.2)) by ring]
        refine le_trans ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))) ?_
        simp only [abs_mul]
        have hm1 := mul_le_mul (ih_d i w.1 l.1 hwl₁ hl₁) (ih_b s (w.2 + l.2) hwl₂)
          (abs_nonneg _) (mul_nonneg (mul_nonneg (hC_nonneg s i) (pow_nonneg hq _)) hr)
        have hm2 := mul_le_mul (ih_b i w.1 (hall_mono s w.1 l.1 hwl₁)) (ih_d s w.2 l.2 hwl₂ hl₂)
          (abs_nonneg _) (mul_nonneg (hB_nonneg s i) (pow_nonneg hq _))
        have hm3 := mul_le_mul (ih_d s w.1 l.1 hwl₁ hl₁) (ih_b i (w.2 + l.2) hwl₂)
          (abs_nonneg _) (mul_nonneg (mul_nonneg (hC_nonneg s s) (pow_nonneg hq _)) hr)
        have hm4 := mul_le_mul (ih_b s w.1 (hall_mono s w.1 l.1 hwl₁)) (ih_d i w.2 l.2 hwl₂ hl₂)
          (abs_nonneg _) (mul_nonneg (hB_nonneg s s) (pow_nonneg hq _))
        rw [hC_step, show 2 * (C s i * B s s + B s i * C s s) * q ^ (2 ^ (s + 1)) * r =
          (C s i * q ^ (2 ^ s) * r) * (B s s * q ^ (2 ^ s)) +
            (B s i * q ^ (2 ^ s)) * (C s s * q ^ (2 ^ s) * r) +
            ((C s s * q ^ (2 ^ s) * r) * (B s i * q ^ (2 ^ s)) +
            (B s s * q ^ (2 ^ s)) * (C s i * q ^ (2 ^ s) * r)) by rw [← hpow]; ring]
        linarith
  exact ⟨fun s ↦ (hmain s).1, fun s ↦ (hmain s).2⟩
private noncomputable def multRec (b₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => b₀ i
  | s + 1, i => 2 * multRec b₀ s i * multRec b₀ s s
private noncomputable def diffRec (b₀ c₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => c₀ i
  | s + 1, i => 2 * (diffRec b₀ c₀ s i * multRec b₀ s s + multRec b₀ s i * diffRec b₀ c₀ s s)
private lemma multRec_pos {b₀ : ℕ → ℝ} (hb₀ : ∀ i, 0 < b₀ i) (s i : ℕ) : 0 < multRec b₀ s i := by
  induction s generalizing i with
  | zero => exact hb₀ i
  | succ s ih => dsimp [multRec]; have := ih i; have := ih s; positivity
private lemma diffRec_pos {b₀ c₀ : ℕ → ℝ} (hb₀ : ∀ i, 0 < b₀ i) (hc₀ : ∀ i, 0 < c₀ i) (s i : ℕ) :
    0 < diffRec b₀ c₀ s i := by
  induction s generalizing i with
  | zero => exact hc₀ i
  | succ s ih =>
    dsimp [diffRec]; have := ih i; have := ih s
    have := multRec_pos hb₀ s i; have := multRec_pos hb₀ s s; positivity

/-- Lemma 6 (Setting 1(a)): perturbation bound `|m^{(s)}_i(w + l) - m^{(s)}_i(w)| ≤ C (L/n)`. -/
theorem lemma_differencemterms_settingA (i s : ℕ) :
    ∃ C > 0, ∀ {n L : ℕ} (_hn : 0 < n) (w l : PairPow ℕ s),
      PairPow.all (· ≤ n) (w + l) → PairPow.all (fun x ↦ 1 ≤ x ∧ x ≤ L) l →
      |mTerm (fSettingA n) s i (w + l) - mTerm (fSettingA n) s i w| ≤
        C * ((L : ℝ) / (n : ℝ)) := by
  let b₀ : ℕ → ℝ := fun _ ↦ 1; let c₀ : ℕ → ℝ := fun j ↦ (j + 1 : ℝ)
  have hb₀ : ∀ j, 0 < b₀ j := fun _ ↦ by dsimp [b₀]; positivity
  have hc₀ : ∀ j, 0 < c₀ j := fun _ ↦ by dsimp [c₀]; positivity
  refine ⟨diffRec b₀ c₀ s i, diffRec_pos hb₀ hc₀ s i, fun {n L} hn w l hwl hl ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := (mTerm_bound_and_sub (f := fSettingA n) (P := (· ≤ n)) (L := L)
    (B := multRec b₀) (C := diffRec b₀ c₀) (q := 1) (r := (L : ℝ) / (n : ℝ))
    (fun u v huv ↦ by omega) zero_le_one (by positivity)
    (fun s i ↦ (multRec_pos hb₀ s i).le) (fun s i ↦ (diffRec_pos hb₀ hc₀ s i).le)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_ ?_).2 s i w l hwl hl
  · simpa [one_pow, mul_one] using h
  · intro i u hu
    rw [fSettingA_def, abs_of_nonneg (by positivity), multRec, show b₀ i = 1 from rfl, one_mul]
    exact pow_le_one₀ (by positivity) ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hu))
  · intro i w l hwl hl
    have hpow := pow_sub_pow_abs_le (x := ((w + l : ℕ) : ℝ) / (n : ℝ)) (y := (w : ℝ) / (n : ℝ))
      (by positivity) (by gcongr; exact Nat.cast_le.mpr (Nat.le_add_right w l))
      ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hwl)) i
    have hdiff : ((w + l : ℕ) : ℝ) / (n : ℝ) - (w : ℝ) / (n : ℝ) = (l : ℝ) / (n : ℝ) := by
      push_cast; ring
    rw [fSettingA_def, fSettingA_def, abs_of_nonneg hpow.1, diffRec]
    calc (((w + l : ℕ) : ℝ) / (n : ℝ)) ^ i - ((w : ℝ) / (n : ℝ)) ^ i
        ≤ (i : ℝ) * ((l : ℝ) / (n : ℝ)) := by simpa only [hdiff] using hpow.2
      _ ≤ c₀ i * 1 * ((L : ℝ) / (n : ℝ)) := by
          dsimp [c₀]; rw [mul_one]; gcongr
          · linarith
          · exact hl.2

/-- Lemma 6 (Setting 1(b)): perturbation bound
`|m^{(s)}_i(w + l) - m^{(s)}_i(w)| ≤ C (D/n)^{2^s} (L/n)`. -/
theorem lemma_differencemterms_settingB (i s : ℕ) :
    ∃ C > 0, ∀ {n D L : ℕ} (_hn : 0 < n) (w l : PairPow ℕ s),
      PairPow.all (fun x ↦ x + D ≤ n) (w + l) → PairPow.all (fun x ↦ 1 ≤ x ∧ x ≤ L) l →
      |mTerm (fSettingB n D) s i (w + l) - mTerm (fSettingB n D) s i w| ≤
        C * ((D : ℝ) / (n : ℝ)) ^ (2 ^ s) * ((L : ℝ) / (n : ℝ)) := by
  let b₀ : ℕ → ℝ := fun j ↦ (j + 1 : ℝ); let c₀ : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ) ^ 2)
  have hb₀ : ∀ j, 0 < b₀ j := fun _ ↦ by dsimp [b₀]; positivity
  have hc₀ : ∀ j, 0 < c₀ j := fun _ ↦ by dsimp [c₀]; positivity
  refine ⟨diffRec b₀ c₀ s i, diffRec_pos hb₀ hc₀ s i, fun {n D L} hn w l hwl hl ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (mTerm_bound_and_sub (f := fSettingB n D) (P := fun x ↦ x + D ≤ n) (L := L)
    (B := multRec b₀) (C := diffRec b₀ c₀) (q := (D : ℝ) / (n : ℝ)) (r := (L : ℝ) / (n : ℝ))
    (fun u v huv ↦ by omega) (by positivity) (by positivity)
    (fun s i ↦ (multRec_pos hb₀ s i).le) (fun s i ↦ (diffRec_pos hb₀ hc₀ s i).le)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_ ?_).2 s i w l hwl hl
  · intro i u hu
    have hpow := pow_sub_pow_abs_le (x := (u + D : ℝ) / (n : ℝ)) (y := (u : ℝ) / (n : ℝ))
      (by positivity) (by gcongr; linarith) (by rw [div_le_one hn_pos]; exact_mod_cast hu) (i + 1)
    have hdiff : (u + D : ℝ) / (n : ℝ) - (u : ℝ) / (n : ℝ) = (D : ℝ) / (n : ℝ) := by ring
    rw [fSettingB_def, abs_of_nonneg hpow.1, multRec]
    simpa [b₀, hdiff, Nat.cast_add, Nat.cast_one] using hpow.2
  · intro i w l hwl hl
    have hle : (w : ℝ) / (n : ℝ) + (D : ℝ) / (n : ℝ) + (l : ℝ) / (n : ℝ) ≤ 1 := by
      rw [show (w : ℝ) / (n : ℝ) + (D : ℝ) / (n : ℝ) + (l : ℝ) / (n : ℝ) =
        ((w + l + D : ℕ) : ℝ) / (n : ℝ) by push_cast; ring, div_le_one hn_pos]
      exact_mod_cast hwl
    have hdd := double_diff_pow_abs_le (b := (w : ℝ) / (n : ℝ)) (h := (D : ℝ) / (n : ℝ))
      (δ := (l : ℝ) / (n : ℝ)) (by positivity) (by positivity) (by positivity) hle i
    rw [show fSettingB n D i (w + l) - fSettingB n D i w =
        ((((w : ℝ) / (n : ℝ) + (D : ℝ) / (n : ℝ) + (l : ℝ) / (n : ℝ)) ^ (i + 1) -
          ((w : ℝ) / (n : ℝ) + (D : ℝ) / (n : ℝ)) ^ (i + 1)) -
          (((w : ℝ) / (n : ℝ) + (l : ℝ) / (n : ℝ)) ^ (i + 1) -
            ((w : ℝ) / (n : ℝ)) ^ (i + 1))) by simp only [fSettingB_def]; push_cast; ring_nf,
      diffRec]
    calc _ ≤ c₀ i * ((l : ℝ) / (n : ℝ)) * ((D : ℝ) / (n : ℝ)) := hdd
      _ ≤ c₀ i * ((D : ℝ) / (n : ℝ)) * ((L : ℝ) / (n : ℝ)) := by
          rw [mul_assoc _ ((l : ℝ) / (n : ℝ)) _,
            mul_comm ((l : ℝ) / (n : ℝ)) ((D : ℝ) / (n : ℝ)), ← mul_assoc]
          gcongr; exact hl.2

/-- Binary index tree `v ∈ α^{2^s}` (`eq:definitionv`) built from `w : ℕ → α`. -/
def mkTree {α : Type*} : (s : ℕ) → (ℕ → α) → PairPow α s
  | 0, w => w 0
  | s + 1, w => (mkTree s w, mkTree s fun j ↦ if j = s then w (s + 1) else w j)
@[simp] lemma mkTree_zero {α : Type*} (w : ℕ → α) : mkTree 0 w = w 0 := by rfl
@[simp] lemma mkTree_succ {α : Type*} (s : ℕ) (w : ℕ → α) :
    mkTree (s + 1) w = (mkTree s w, mkTree s fun j ↦ if j = s then w (s + 1) else w j) := by rfl
private lemma desnanot_jacobi_of_field {K : Type*} [Field K] (k : ℕ)
    (M : Matrix (Fin (k + 2)) (Fin (k + 2)) K)
    (hTL : (M.submatrix (fun i : Fin k ↦ ⟨i.1, by omega⟩)
      (fun i : Fin k ↦ ⟨i.1, by omega⟩)).det ≠ 0) :
    let idxTL : Fin k → Fin (k + 2) := fun i ↦ ⟨i.1, by omega⟩
    let idxDL : Fin (k + 1) → Fin (k + 2) := fun i ↦ ⟨i.1, by omega⟩
    let idxDP : Fin (k + 1) → Fin (k + 2) :=
      fun i ↦ ⟨if i.1 < k then i.1 else k + 1, by have _ := i.2; split_ifs <;> omega⟩
    M.det * (M.submatrix idxTL idxTL).det =
      (M.submatrix idxDL idxDL).det * (M.submatrix idxDP idxDP).det -
        (M.submatrix idxDL idxDP).det * (M.submatrix idxDP idxDL).det := by
  intro idxTL idxDL idxDP
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) :=
    { toFun := Sum.elim idxTL (fun y ↦ ⟨k + y.1, by omega⟩)
      invFun := fun i ↦ if hi : i.1 < k then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - k, by omega⟩
      left_inv := fun x ↦ by
        rcases x with x | y
        · simp [idxTL, x.2]
        · simp
      right_inv := fun i ↦ by
        dsimp only; split_ifs with h
        · rfl
        · ext; simp; omega }
  let A := M.submatrix idxTL idxTL
  let B := M.submatrix idxTL (fun y : Fin 2 ↦ ⟨k + y.1, by omega⟩)
  let C := M.submatrix (fun x : Fin 2 ↦ ⟨k + x.1, by omega⟩) idxTL
  let D := M.submatrix (fun x : Fin 2 ↦ ⟨k + x.1, by omega⟩)
    (fun y : Fin 2 ↦ ⟨k + y.1, by omega⟩)
  have he : M.submatrix e e = Matrix.fromBlocks A B C D := by
    ext x y; rcases x with x | x <;> rcases y with y | y <;> rfl
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (IsUnit.mk0 A.det hTL)
  let S : Matrix (Fin 2) (Fin 2) K := D - C * ⅟A * B
  have hdetM : M.det = A.det * S.det := by
    rw [← Matrix.det_submatrix_equiv_self e M, he, Matrix.det_fromBlocks₁₁ A B C D]
  let f1 : Fin k ⊕ Fin 1 ≃ Fin (k + 1) :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, by omega⟩) (fun _ ↦ ⟨k, by omega⟩)
      invFun := fun i ↦ if hi : i.1 < k then Sum.inl ⟨i.1, hi⟩ else Sum.inr 0
      left_inv := fun x ↦ by
        rcases x with x | y
        · simp [x.2]
        · simp [Subsingleton.elim y 0]
      right_inv := fun i ↦ by
        dsimp only; split_ifs
        · rfl
        · ext; simp; omega }
  let rowMap (p : Fin 2) : Fin k ⊕ Fin 1 → Fin (k + 2) :=
    Sum.elim idxTL (fun _ ↦ ⟨k + p.1, by omega⟩)
  have hEpq : ∀ p q : Fin 2, (M.submatrix (rowMap p) (rowMap q)).det = A.det * S p q := by
    intro p q
    let Bp : Matrix (Fin k) (Fin 1) K := Matrix.of fun x _ ↦ B x q
    let Cq : Matrix (Fin 1) (Fin k) K := Matrix.of fun _ y ↦ C p y
    let Dpq : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ D p q
    have hblk : M.submatrix (rowMap p) (rowMap q) = Matrix.fromBlocks A Bp Cq Dpq := by
      ext x y; rcases x with x | x <;> rcases y with y | y <;> rfl
    rw [hblk, Matrix.det_fromBlocks₁₁ A Bp Cq Dpq]; congr 1; rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Dpq, Cq, Bp, Matrix.of_apply, S]
  have hsub0 : rowMap 0 = idxDL ∘ f1 := by
    ext x; rcases x with x | x <;> simp [rowMap, idxDL, idxTL, f1]
  have hsub1 : rowMap 1 = idxDP ∘ f1 := by
    ext x; rcases x with x | x <;> simp [rowMap, idxDP, idxTL, f1, Fin.is_lt]
  have hE (a b : Fin 2) (fa fb : Fin (k + 1) → Fin (k + 2))
      (ha : rowMap a = fa ∘ f1) (hb : rowMap b = fb ∘ f1) :
      (M.submatrix fa fb).det = A.det * S a b := by
    rw [← Matrix.det_submatrix_equiv_self f1 (M.submatrix fa fb),
      Matrix.submatrix_submatrix, ← ha, ← hb]; exact hEpq a b
  rw [hdetM, Matrix.det_fin_two S, hE 0 0 idxDL idxDL hsub0 hsub0,
    hE 1 1 idxDP idxDP hsub1 hsub1, hE 0 1 idxDL idxDP hsub0 hsub1,
    hE 1 0 idxDP idxDL hsub1 hsub0]; ring

/-- Desnanot–Jacobi identity for a `(k + 2) × (k + 2)` matrix over any commutative ring `R`. -/
theorem desnanot_jacobi {R : Type*} [CommRing R] (k : ℕ)
    (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    let idxTL : Fin k → Fin (k + 2) := fun i ↦ ⟨i.1, by omega⟩
    let idxDL : Fin (k + 1) → Fin (k + 2) := fun i ↦ ⟨i.1, by omega⟩
    let idxDP : Fin (k + 1) → Fin (k + 2) :=
      fun i ↦ ⟨if i.1 < k then i.1 else k + 1, by have _ := i.2; split_ifs <;> omega⟩
    M.det * (M.submatrix idxTL idxTL).det =
      (M.submatrix idxDL idxDL).det * (M.submatrix idxDP idxDP).det -
        (M.submatrix idxDL idxDP).det * (M.submatrix idxDP idxDL).det := by
  intro idxTL idxDL idxDP
  let P := MvPolynomial (Fin (k + 2) × Fin (k + 2)) ℤ; let K := FractionRing P
  let G : Matrix (Fin (k + 2)) (Fin (k + 2)) P := Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let GK : Matrix (Fin (k + 2)) (Fin (k + 2)) K := (algebraMap P K).mapMatrix G
  have hsubG : ∀ {n : ℕ} (f g : Fin n → Fin (k + 2)),
      (algebraMap P K).mapMatrix (G.submatrix f g) = GK.submatrix f g := fun _ _ ↦ rfl
  have hTL_ne : (GK.submatrix idxTL idxTL).det ≠ 0 := by
    have hP_ne : (G.submatrix idxTL idxTL).det ≠ 0 := fun h0 ↦ by
      let ev := MvPolynomial.eval (R := ℤ) fun p : Fin (k + 2) × Fin (k + 2) ↦
        if p.1 = p.2 then (1 : ℤ) else 0
      have hev := congrArg ev h0
      rw [RingHom.map_det, map_zero, show ev.mapMatrix (G.submatrix idxTL idxTL) =
          (1 : Matrix (Fin k) (Fin k) ℤ) by ext i j; simp [ev, G, idxTL, Matrix.one_apply,
            Fin.ext_iff], Matrix.det_one] at hev
      exact one_ne_zero hev
    intro h0; apply hP_ne; apply IsFractionRing.injective P K
    rw [RingHom.map_det, map_zero, hsubG]; exact h0
  have hP : G.det * (G.submatrix idxTL idxTL).det =
      (G.submatrix idxDL idxDL).det * (G.submatrix idxDP idxDP).det -
        (G.submatrix idxDL idxDP).det * (G.submatrix idxDP idxDL).det := by
    apply IsFractionRing.injective P K
    simpa only [map_mul, map_sub, RingHom.map_det, hsubG]
      using desnanot_jacobi_of_field k GK hTL_ne
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : Fin (k + 2) × Fin (k + 2) ↦ M p.1 p.2
  have hM : φ.mapMatrix G = M := by ext i j; simp [φ, G]
  have hsub : ∀ {n : ℕ} (f g : Fin n → Fin (k + 2)),
      φ.mapMatrix (G.submatrix f g) = M.submatrix f g := fun _ _ ↦ by ext i j; simp [φ, G]
  simpa only [map_mul, map_sub, RingHom.map_det, hM, hsub] using congrArg φ hP

/-- `(s + 1) × (s + 1)` minor matrix with rows `[0, ..., s - 1, i]` and columns
`[w 0, ..., w s]`. -/
def minorMat {R : Type*} (f : ℕ → ℕ → R) (s i : ℕ) (w : ℕ → ℕ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
  Matrix.of fun r c ↦ f (if r.1 < s then r.1 else i) (w c.1)
lemma minorMat_def {R : Type*} (f : ℕ → ℕ → R) (s i : ℕ) (w : ℕ → ℕ) :
    minorMat f s i w = Matrix.of fun r c ↦ f (if r.1 < s then r.1 else i) (w c.1) := by rfl

/-- Exact determinant formula for `mTermRing f (s + 1) i (mkTree (s + 1) w)` over any
commutative ring `R`. -/
theorem mTermRing_mkTree_eq_det {R : Type*} [CommRing R] (f : ℕ → ℕ → R)
    (s i : ℕ) (w : ℕ → ℕ) :
    mTermRing f (s + 1) i (mkTree (s + 1) w) =
      -(minorMat f (s + 1) i w).det *
        ∏ r : Fin s, (minorMat f r.1 r.1 w).det ^ (2 ^ (s - 1 - r.1)) := by
  induction s generalizing i w with
  | zero =>
    dsimp only [mkTree, mTermRing]; rw [Fin.prod_univ_zero, mul_one, Matrix.det_fin_two]
    simp only [minorMat_def, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      show (0 : ℕ) < 1 by decide, ↓reduceIte, lt_self_iff_false]; ring
  | succ s ih =>
    let w' : ℕ → ℕ := fun j ↦ if j = s + 1 then w (s + 2) else w j
    have hP_eq : ∏ r : Fin s, (minorMat f r.1 r.1 w').det ^ (2 ^ (s - 1 - r.1)) =
        ∏ r : Fin s, (minorMat f r.1 r.1 w).det ^ (2 ^ (s - 1 - r.1)) :=
      Finset.prod_congr rfl fun r _ ↦ by
        congr 2; ext a c; have hc : c.1 ≠ s + 1 := by omega
        simp [minorMat_def, w', hc]
    let P := ∏ r : Fin s, (minorMat f r.1 r.1 w).det ^ (2 ^ (s - 1 - r.1))
    rw [mkTree_succ, mTermRing_succ, ih i w, ih (s + 1) w', ih (s + 1) w, ih i w', hP_eq]
    have hdj := desnanot_jacobi (s + 1) (minorMat f (s + 2) i w); dsimp only at hdj
    let f0 : Fin (s + 1) → Fin (s + 3) := fun a ↦ ⟨a.1, by omega⟩
    let f1 : Fin (s + 2) → Fin (s + 3) := fun a ↦ ⟨a.1, by omega⟩
    let f2 : Fin (s + 2) → Fin (s + 3) :=
      fun a ↦ ⟨if a.1 < s + 1 then a.1 else s + 2, by have _ := a.2; split_ifs <;> omega⟩
    have hsub_eq : ∀ {t : ℕ} (fr fc : Fin (t + 1) → Fin (s + 3)) (i' : ℕ) (w'' : ℕ → ℕ),
        (∀ r : Fin (t + 1), (if (fr r).1 < s + 2 then (fr r).1 else i) =
          if r.1 < t then r.1 else i') →
        (∀ c : Fin (t + 1), w (fc c).1 = w'' c.1) →
        (minorMat f (s + 2) i w).submatrix fr fc = minorMat f t i' w'' := by
      intro t fr fc i' w'' hfr hfc; ext r c
      simp only [Matrix.submatrix_apply, minorMat_def, Matrix.of_apply]; rw [hfr r, hfc c]
    have hr0 : ∀ r : Fin (s + 1), (if (f0 r).1 < s + 2 then (f0 r).1 else i) =
        if r.1 < s then r.1 else s := fun r ↦ by dsimp [f0]; have := r.2; split_ifs <;> omega
    have hr1 : ∀ r : Fin (s + 2), (if (f1 r).1 < s + 2 then (f1 r).1 else i) =
        if r.1 < s + 1 then r.1 else s + 1 := fun r ↦ by
      dsimp [f1]; have := r.2; split_ifs <;> omega
    have hr2 : ∀ r : Fin (s + 2), (if (f2 r).1 < s + 2 then (f2 r).1 else i) =
        if r.1 < s + 1 then r.1 else i := fun r ↦ by dsimp [f2]; have := r.2; split_ifs <;> omega
    have hc2 : ∀ c : Fin (s + 2), w (f2 c).1 = w' c.1 := fun c ↦ by
      dsimp [f2, w']
      have := c.2
      split_ifs <;> first | rfl | omega
    rw [hsub_eq f0 f0 s w hr0 (fun _ ↦ rfl), hsub_eq f1 f1 (s + 1) w hr1 (fun _ ↦ rfl),
      hsub_eq f2 f2 i w' hr2 hc2, hsub_eq f1 f2 (s + 1) w' hr1 hc2,
      hsub_eq f2 f1 i w hr2 (fun _ ↦ rfl)] at hdj
    have hP_step : ∏ r : Fin (s + 1), (minorMat f r.1 r.1 w).det ^ (2 ^ (s - r.1)) =
        P ^ 2 * (minorMat f s s w).det := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_last, tsub_self, pow_zero, pow_one, Fin.val_castSucc]
      congr 1; dsimp only [P]; rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [show s - r.1 = (s - 1 - r.1) + 1 by omega, pow_succ, pow_mul]
    simp only [Nat.add_sub_cancel] at hP_step ⊢
    rw [hP_step, show (-(minorMat f (s + 1) i w).det * P) *
        (-(minorMat f (s + 1) (s + 1) w').det * P) -
        (-(minorMat f (s + 1) (s + 1) w).det * P) * (-(minorMat f (s + 1) i w').det * P) =
      -((minorMat f (s + 1) (s + 1) w).det * (minorMat f (s + 1) i w').det -
        (minorMat f (s + 1) (s + 1) w').det * (minorMat f (s + 1) i w).det) * P ^ 2 by ring,
      ← hdj]; ring

/-- Auxiliary product `P_s(w)` for Lemma 7 under Setting 1(a) (0-based `s`). -/
noncomputable def pSettingA (n s : ℕ) (w : ℕ → ℕ) : ℝ :=
  (∏ b : Fin s, ∏ a : Fin b.1, (((w a.1 : ℝ) - (w b.1 : ℝ)) / (n : ℝ)) ^ (2 ^ (s - 1 - b.1))) *
    ∏ a : Fin s, ((w a.1 : ℝ) - (w s : ℝ)) / (n : ℝ)

/-- Auxiliary sum `S_{i,s}(w)` for Lemma 7 under Setting 1(a) (0-based `s, i`). -/
noncomputable def sSettingA (n : ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℝ
  | 0, i, w => ((w 0 : ℝ) / (n : ℝ)) ^ i
  | s + 1, i, w =>
    ∑ j ∈ Finset.Ico s i, ((w 0 : ℝ) / (n : ℝ)) ^ (i - 1 - j) *
      sSettingA n s j (fun k ↦ w (k + 1))
lemma sSettingA_lt_eq_zero {n s i : ℕ} (h : i < s) (w : ℕ → ℕ) : sSettingA n s i w = 0 := by
  cases s with
  | zero => omega
  | succ s => simp [sSettingA, Finset.Ico_eq_empty_of_le (Nat.lt_succ_iff.mp h)]
lemma sSettingA_self (n s : ℕ) (w : ℕ → ℕ) : sSettingA n s s w = 1 := by
  induction s generalizing w with
  | zero => simp [sSettingA]
  | succ s ih =>
    simp only [sSettingA, Nat.Ico_succ_singleton, Finset.sum_singleton, add_tsub_cancel_right,
      tsub_self, pow_zero, one_mul]; exact ih _
private lemma pow_sub_pow_eq_sum_range (i : ℕ) (a b : ℝ) :
    a ^ i - b ^ i = (a - b) * ∑ j ∈ Finset.range i, a ^ (i - 1 - j) * b ^ j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hmul : a * ∑ j ∈ Finset.range i, a ^ (i - 1 - j) * b ^ j =
        ∑ j ∈ Finset.range i, a ^ (i - j) * b ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < i := Finset.mem_range.mp hj
      rw [← mul_assoc, ← pow_succ', show i - 1 - j + 1 = i - j by omega]
    rw [pow_succ', pow_succ', show a * a ^ i - b * b ^ i = (a - b) * b ^ i + a * (a ^ i - b ^ i)
      by ring, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      mul_add, ← mul_assoc, mul_comm a (a - b), mul_assoc (a - b) a, hmul]; ring
private lemma sSettingA_sub (n s i : ℕ) (w : ℕ → ℕ) :
    sSettingA n s i w - sSettingA n s i (fun j ↦ if j = s then w (s + 1) else w j) =
      (((w s : ℝ) - (w (s + 1) : ℝ)) / (n : ℝ)) * sSettingA n (s + 1) i w := by
  induction s generalizing i w with
  | zero =>
    simp only [sSettingA, ↓reduceIte, Nat.Ico_zero_eq_range]
    simpa [sSettingA, sub_div]
      using pow_sub_pow_eq_sum_range i ((w 0 : ℝ) / (n : ℝ)) ((w 1 : ℝ) / (n : ℝ))
  | succ s ih =>
    simp only [sSettingA, (Nat.succ_ne_zero s).symm, ↓reduceIte]
    have hsub : ∀ j ∈ Finset.Ico s i,
        ((w 0 : ℝ) / (n : ℝ)) ^ (i - 1 - j) * sSettingA n s j (fun k ↦ w (k + 1)) -
          ((w 0 : ℝ) / (n : ℝ)) ^ (i - 1 - j) *
            sSettingA n s j (fun k ↦ if k + 1 = s + 1 then w (s + 2) else w (k + 1)) =
          (((w (s + 1) : ℝ) - (w (s + 2) : ℝ)) / (n : ℝ)) * (((w 0 : ℝ) / (n : ℝ)) ^
            (i - 1 - j) * sSettingA n (s + 1) j (fun k ↦ w (k + 1))) := fun j _ ↦ by
      have hcongr : (fun k ↦ if k + 1 = s + 1 then w (s + 2) else w (k + 1)) =
          (fun k ↦ if k = s then (fun t ↦ w (t + 1)) (s + 1) else (fun t ↦ w (t + 1)) k) := by
        ext k; simp
      rw [hcongr, ← mul_sub, ih j (fun k ↦ w (k + 1))]; ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hsub, ← Finset.mul_sum]; congr 1
    by_cases hsi : s < i
    · rw [Finset.sum_eq_sum_Ico_succ_bot hsi, sSettingA_lt_eq_zero (Nat.lt_succ_self s),
        mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [sSettingA]
    · simp [Finset.Ico_eq_empty_of_le (by omega : i ≤ s),
        Finset.Ico_eq_empty_of_le (by omega : i ≤ s + 1)]
private lemma pSettingA_step (n s : ℕ) (w : ℕ → ℕ) :
    pSettingA n (s + 1) w = pSettingA n s w *
      pSettingA n s (fun j ↦ if j = s then w (s + 1) else w j) *
        (((w s : ℝ) - (w (s + 1) : ℝ)) / (n : ℝ)) := by
  let w' : ℕ → ℕ := fun j ↦ if j = s then w (s + 1) else w j
  have hp1 : ∏ b : Fin (s + 1), ∏ a : Fin b.1,
        (((w a.1 : ℝ) - (w b.1 : ℝ)) / (n : ℝ)) ^ (2 ^ (s - b.1)) =
      (∏ b : Fin s, ∏ a : Fin b.1,
          (((w a.1 : ℝ) - (w b.1 : ℝ)) / (n : ℝ)) ^ (2 ^ (s - 1 - b.1))) ^ 2 *
        ∏ a : Fin s, ((w a.1 : ℝ) - (w s : ℝ)) / (n : ℝ) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_last, tsub_self, pow_zero, pow_one, Fin.val_castSucc]
    congr 1; rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hb := b.2; rw [show s - b.1 = (s - 1 - b.1) + 1 by omega, pow_succ, pow_mul]
  have hp2 : ∏ a : Fin (s + 1), ((w a.1 : ℝ) - (w (s + 1) : ℝ)) / (n : ℝ) =
      (∏ a : Fin s, ((w a.1 : ℝ) - (w (s + 1) : ℝ)) / (n : ℝ)) *
        (((w s : ℝ) - (w (s + 1) : ℝ)) / (n : ℝ)) := by rw [Fin.prod_univ_castSucc]; simp
  have hw'1 : ∏ b : Fin s, ∏ a : Fin b.1,
        (((w' a.1 : ℝ) - (w' b.1 : ℝ)) / (n : ℝ)) ^ (2 ^ (s - 1 - b.1)) =
      ∏ b : Fin s, ∏ a : Fin b.1,
        (((w a.1 : ℝ) - (w b.1 : ℝ)) / (n : ℝ)) ^ (2 ^ (s - 1 - b.1)) :=
    Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun a _ ↦ by
      have ha : a.1 ≠ s := by omega
      have hb : b.1 ≠ s := by omega
      simp [w', ha, hb]
  have hw'2 : ∏ a : Fin s, ((w' a.1 : ℝ) - (w' s : ℝ)) / (n : ℝ) =
      ∏ a : Fin s, ((w a.1 : ℝ) - (w (s + 1) : ℝ)) / (n : ℝ) :=
    Finset.prod_congr rfl fun a _ ↦ by
      have ha : a.1 ≠ s := by omega
      simp [w', ha]
  change pSettingA n (s + 1) w = pSettingA n s w * pSettingA n s w' *
    (((w s : ℝ) - (w (s + 1) : ℝ)) / (n : ℝ))
  simp only [pSettingA, Nat.add_sub_cancel]; rw [hp1, hp2, hw'1, hw'2]; ring

/-- Closed-form Setting 1(a) expansion `m^{(s)}_i(v) = P_s(w) S_{i,s}(w)` (`eq:definitionv`). -/
theorem mTerm_fSettingA_mkTree_eq (n s i : ℕ) (w : ℕ → ℕ) :
    mTerm (fSettingA n) s i (mkTree s w) = pSettingA n s w * sSettingA n s i w := by
  induction s generalizing i w with
  | zero => simp [pSettingA, sSettingA, fSettingA_def]
  | succ s ih =>
    let w' : ℕ → ℕ := fun j ↦ if j = s then w (s + 1) else w j
    rw [mkTree_succ, mTerm_succ, ih i w, ih s w', ih s w, ih i w',
      sSettingA_self, sSettingA_self, pSettingA_step]
    have hdiff := sSettingA_sub n s i w; dsimp only [w'] at *
    rw [show (pSettingA n s w * sSettingA n s i w) * (pSettingA n s w' * 1) -
        (pSettingA n s w * 1) * (pSettingA n s w' * sSettingA n s i w') =
      pSettingA n s w * pSettingA n s w' * (sSettingA n s i w - sSettingA n s i w') by ring,
      hdiff]; ring
private lemma ordered_gap_diff {s : ℕ} {w : ℕ → ℕ} {g : ℝ} (hg : 0 ≤ g)
    (hgap : ∀ k : Fin s, g ≤ (w (k.1 + 1) : ℝ) - (w k.1 : ℝ)) :
    ∀ a b : Fin (s + 1), a < b → g ≤ (w b.1 : ℝ) - (w a.1 : ℝ) := by
  have haux : ∀ d (a b : Fin (s + 1)), b.1 - a.1 = d → a < b → g ≤ (w b.1 : ℝ) - (w a.1 : ℝ) := by
    intro d; induction d with
    | zero => intro a b hd hlt; have : a.1 < b.1 := hlt; omega
    | succ d ih =>
      intro a b hd hlt; have ha : a.1 < s := by have := b.2; have : a.1 < b.1 := hlt; omega
      have hstep := hgap ⟨a.1, ha⟩; dsimp only at hstep
      rcases eq_or_ne d 0 with rfl | hd0
      · simpa [show b.1 = a.1 + 1 by have : a.1 < b.1 := hlt; omega] using hstep
      · have hcb := ih ⟨a.1 + 1, by omega⟩ b (by dsimp; omega)
          (by change a.1 + 1 < b.1; have : a.1 < b.1 := hlt; omega)
        dsimp only at hcb; linarith
  exact fun a b hab ↦ haux (b.1 - a.1) a b rfl hab
private lemma abs_vandermonde_ge {r : ℕ} {v : Fin (r + 1) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hgap : ∀ a b : Fin (r + 1), a < b → c ≤ v b - v a) :
    c ^ (r * (r + 1) / 2) ≤ |(Matrix.vandermonde v).det| := by
  rw [Matrix.det_vandermonde, Finset.abs_prod]
  have hprod : ∏ a : Fin (r + 1), c ^ (Finset.Ioi a).card ≤
      ∏ a : Fin (r + 1), |∏ b ∈ Finset.Ioi a, (v b - v a)| :=
    Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hc _) fun a _ ↦ by
      rw [Finset.abs_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hc) fun b hb ↦ ?_
      have h := hgap a b (Finset.mem_Ioi.mp hb); rwa [abs_of_nonneg (hc.trans h)]
  rw [Finset.prod_pow_eq_pow_sum] at hprod
  have hsum : ∑ a : Fin (r + 1), (Finset.Ioi a).card = r * (r + 1) / 2 := by
    simp_rw [Fin.card_Ioi, Nat.add_sub_cancel]
    calc ∑ a : Fin (r + 1), (r - a.1)
        = ∑ a ∈ Finset.range (r + 1), ((r + 1) - 1 - a) := by
          rw [Fin.sum_univ_eq_sum_range (fun a ↦ r - a) (r + 1)]; rfl
      _ = ∑ a ∈ Finset.range (r + 1), a := Finset.sum_range_reflect (fun a ↦ a) (r + 1)
      _ = r * (r + 1) / 2 := by rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  rwa [hsum] at hprod
private lemma vandermonde_minor_ge {n B L s : ℕ} {w : ℕ → ℕ} (hn : 0 < n)
    (hgap : ∀ k : Fin s, (B : ℝ) * (L : ℝ) ≤ (w (k.1 + 1) : ℝ) - (w k.1 : ℝ))
    {r : ℕ} (hr : r ≤ s) :
    (((B : ℝ) * (L : ℝ)) / (n : ℝ)) ^ (r * (r + 1) / 2) ≤
      |(Matrix.vandermonde fun c : Fin (r + 1) ↦ (w c.1 : ℝ) / (n : ℝ)).det| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgap_all := ordered_gap_diff (by positivity) hgap
  refine abs_vandermonde_ge (by positivity) fun a b hab ↦ ?_
  rw [← sub_div]; exact div_le_div_of_nonneg_right
    (hgap_all ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab) hn_pos.le
private lemma det_minorMat_fSettingA_self (n r : ℕ) (w : ℕ → ℕ) :
    (minorMat (fSettingA n) r r w).det =
      (Matrix.vandermonde fun c : Fin (r + 1) ↦ (w c.1 : ℝ) / (n : ℝ)).det := by
  have heq : minorMat (fSettingA n) r r w =
      (Matrix.vandermonde fun c : Fin (r + 1) ↦ (w c.1 : ℝ) / (n : ℝ))ᵀ := by
    ext j c; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj <;>
      simp [minorMat_def, fSettingA_def, hj]
  rw [heq, Matrix.det_transpose]
private lemma det_minorMat_fSettingB_self (n D r : ℕ) (w : ℕ → ℕ) :
    (minorMat (fSettingB n D) r r w).det =
      ((r + 1).factorial : ℝ) * ((D : ℝ) / (n : ℝ)) ^ (r + 1) *
        (Matrix.vandermonde fun c : Fin (r + 1) ↦ (w c.1 : ℝ) / (n : ℝ)).det := by
  let δ : ℝ := (D : ℝ) / (n : ℝ); let v : Fin (r + 1) → ℝ := fun c ↦ (w c.1 : ℝ) / (n : ℝ)
  let p : Fin (r + 1) → Polynomial ℝ :=
    fun j ↦ (Polynomial.X + Polynomial.C δ) ^ (j.1 + 1) - Polynomial.X ^ (j.1 + 1)
  have hdeg : ∀ j : Fin (r + 1), (p j).natDegree ≤ j.1 := fun j ↦
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_pow]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h | hlt
      · rw [← h]; simp [Nat.choose_self]
      · simp [Nat.choose_eq_zero_of_lt hlt, hlt.ne']
  have heq : minorMat (fSettingB n D) r r w = (Matrix.of fun c j ↦ (p j).eval (v c))ᵀ := by
    ext j c; have hadd : (w c.1 + D : ℝ) / (n : ℝ) = v c + δ := by dsimp [v, δ]; ring
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj <;>
      simp [minorMat_def, fSettingB_def, p, v, δ, hj, hadd]
  rw [heq, Matrix.det_transpose,
    Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v p hdeg,
    Matrix.det_mul]
  let Cmat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i j ↦ (p j).coeff i.1
  have htri : Cmat.IsUpperTriangular := fun i j hij ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j) hij)
  have hCdet : Cmat.det = ((r + 1).factorial : ℝ) * δ ^ (r + 1) := by
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ j : Fin (r + 1), Cmat j j = ((j.1 + 1 : ℕ) : ℝ) * δ := fun j ↦ by
      simp only [Cmat, Matrix.of_apply, p, Polynomial.coeff_sub, Polynomial.coeff_X_add_C_pow,
        Polynomial.coeff_X_pow, show j.1 ≠ j.1 + 1 by omega, ↓reduceIte, sub_zero,
        Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]; ring
    simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Fin.prod_univ_eq_prod_range (fun k ↦ ((k + 1 : ℕ) : ℝ)) (r + 1), ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
  change (Matrix.vandermonde v).det * Cmat.det = _; rw [hCdet]; ring
private lemma sum_fin_pow_sub_mul (s : ℕ) (g : ℕ → ℕ) :
    ∑ r : Fin s, 2 ^ (s - r.1) * g r.1 = 2 * ∑ r : Fin s, 2 ^ (s - 1 - r.1) * g r.1 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show s - r.1 = (s - 1 - r.1) + 1 by omega, pow_succ']; ring
private lemma sum_deg_vandermonde (s : ℕ) :
    (s + 1) * (s + 2) / 2 +
      ∑ r : Fin s, 2 ^ (s - 1 - r.1) * (r.1 * (r.1 + 1) / 2) = 2 ^ (s + 1) - 1 := by
  have hev (a b : ℕ) (hb : b = a + 1) : 2 * (a * b / 2) = a * b := by
    subst hb; obtain ⟨k, hk⟩ := Nat.even_mul_succ_self a; rw [hk]; omega
  have htri (s : ℕ) :
      (s + 2) * (s + 3) / 2 + s * (s + 1) / 2 = 2 * ((s + 1) * (s + 2) / 2) + 1 := by
    have h1 := hev s (s + 1) rfl; have h2 := hev (s + 1) (s + 2) rfl
    have h3 := hev (s + 2) (s + 3) rfl
    have h4 : (s + 2) * (s + 3) + s * (s + 1) = 2 * ((s + 1) * (s + 2) + 1) := by ring
    omega
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.add_sub_cancel, tsub_self, pow_zero, one_mul, Fin.val_castSucc]
    rw [sum_fin_pow_sub_mul s (fun x ↦ x * (x + 1) / 2), add_comm (2 * _),
      show (s + 1 + 1) * (s + 1 + 2) / 2 = (s + 2) * (s + 3) / 2 from rfl, ← add_assoc, htri s,
      show 2 * ((s + 1) * (s + 2) / 2) + 1 +
          2 * ∑ r : Fin s, 2 ^ (s - 1 - r.1) * (r.1 * (r.1 + 1) / 2) =
        2 * ((s + 1) * (s + 2) / 2 +
          ∑ r : Fin s, 2 ^ (s - 1 - r.1) * (r.1 * (r.1 + 1) / 2)) + 1 by ring, ih]
    have hpow : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by decide)
    have hp2 : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by ring
    omega
private lemma sum_deg_delta (s : ℕ) :
    (s + 2) + ∑ r : Fin s, 2 ^ (s - 1 - r.1) * (r.1 + 1) = 2 ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.add_sub_cancel, tsub_self, pow_zero, one_mul, Fin.val_castSucc]
    rw [sum_fin_pow_sub_mul s (fun x ↦ x + 1)]; omega
private lemma minor_prod_ge {f : ℕ → ℕ → ℝ} {s : ℕ} {w : ℕ → ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ r, 0 ≤ a r) (ha : ∀ r : ℕ, r ≤ s + 1 → a r ≤ |(minorMat f r r w).det|) :
    a (s + 1) * ∏ r : Fin s, a r.1 ^ (2 ^ (s - 1 - r.1)) ≤
      |mTerm f (s + 1) (s + 1) (mkTree (s + 1) w)| := by
  rw [mTerm_def, mTermRing_mkTree_eq_det, abs_mul, abs_neg, Finset.abs_prod]
  simp_rw [abs_pow]
  exact mul_le_mul (ha (s + 1) le_rfl)
    (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (ha0 _) _) fun r _ ↦
      pow_le_pow_left₀ (ha0 _) (ha r.1 (by omega)) _)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (ha0 _) _) (abs_nonneg _)

/-- Lemma 7 (`\label{lemma:calculatemterms}`, Setting 1(a), repaired to `i = s` and
absolute value): lower bound `|m^{(s)}_s(mkTree s w)| ≥ (B * L / n)^{2^s}`. -/
theorem lemma_calculatemterms_settingA {n B L : ℕ} (s : ℕ) (w : ℕ → ℕ)
    (hn : 0 < n) (hBL : (B : ℝ) * (L : ℝ) ≤ (n : ℝ))
    (hgap : ∀ k : Fin s, (B : ℝ) * (L : ℝ) ≤ (w (k.1 + 1) : ℝ) - (w k.1 : ℝ)) :
    (((B : ℝ) * (L : ℝ)) / (n : ℝ)) ^ (2 ^ s) ≤ |mTerm (fSettingA n) s s (mkTree s w)| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let c : ℝ := ((B : ℝ) * (L : ℝ)) / (n : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hn_pos).mpr hBL
  cases s with
  | zero => simpa [c, fSettingA_def] using hc1
  | succ s =>
    have hmul := minor_prod_ge (f := fSettingA n) (w := w) (a := fun r ↦ c ^ (r * (r + 1) / 2))
      (fun _ ↦ pow_nonneg hc0 _) fun r hr ↦ by
        rw [det_minorMat_fSettingA_self]; exact vandermonde_minor_ge hn hgap hr
    simp_rw [← pow_mul, mul_comm (_ * _ / 2) (2 ^ _), Finset.prod_pow_eq_pow_sum, ← pow_add,
      sum_deg_vandermonde] at hmul
    exact (pow_le_pow_of_le_one hc0 hc1 (Nat.sub_le _ _)).trans hmul

/-- Lemma 7 (`\label{lemma:calculatemterms}`, Setting 1(b), repaired to `i = s` and
absolute value): lower bound `|m^{(s)}_s(mkTree s w)| ≥ ((D / n) * (B * L / n))^{2^s}`. -/
theorem lemma_calculatemterms_settingB {n D B L : ℕ} (s : ℕ) (w : ℕ → ℕ)
    (hn : 0 < n) (hBL : (B : ℝ) * (L : ℝ) ≤ (n : ℝ))
    (hgap : ∀ k : Fin s, (B : ℝ) * (L : ℝ) ≤ (w (k.1 + 1) : ℝ) - (w k.1 : ℝ)) :
    (((D : ℝ) / (n : ℝ)) * (((B : ℝ) * (L : ℝ)) / (n : ℝ))) ^ (2 ^ s) ≤
      |mTerm (fSettingB n D) s s (mkTree s w)| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let δ : ℝ := (D : ℝ) / (n : ℝ); let c : ℝ := ((B : ℝ) * (L : ℝ)) / (n : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hn_pos).mpr hBL
  cases s with
  | zero =>
    simp only [pow_zero, pow_one, mkTree_zero, mTerm_zero, fSettingB_def]
    rw [show ((w 0 + D : ℝ) / (n : ℝ)) ^ 1 - ((w 0 : ℝ) / (n : ℝ)) ^ 1 = δ by dsimp [δ]; ring,
      abs_of_nonneg hδ0]
    exact mul_le_of_le_one_right hδ0 hc1
  | succ s =>
    have hmul := minor_prod_ge (f := fSettingB n D) (w := w)
      (a := fun r ↦ δ ^ (r + 1) * c ^ (r * (r + 1) / 2)) (fun _ ↦ by positivity) fun r hr ↦ by
        rw [det_minorMat_fSettingB_self, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hδ0 _)]
        have hfac : (1 : ℝ) ≤ ((r + 1).factorial : ℝ) :=
          by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (r + 1))
        have hv := vandermonde_minor_ge hn hgap hr
        calc δ ^ (r + 1) * c ^ (r * (r + 1) / 2)
            = 1 * δ ^ (r + 1) * c ^ (r * (r + 1) / 2) := by ring
          _ ≤ _ := by gcongr
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, mul_comm (_ + 1) (2 ^ _),
      mul_comm (_ * _ / 2) (2 ^ _), Finset.prod_pow_eq_pow_sum] at hmul
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, sum_deg_delta, sum_deg_vandermonde] at hmul
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 (Nat.sub_le _ _))
      (pow_nonneg hδ0 _)).trans hmul
end GaussianAndDeterminant
end Papers.arxiv_2508_21128
