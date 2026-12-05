module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Fanhui Meng, Xiao Ma,
   "Systematic Bernoulli Generator Matrix Codes", arXiv:2504.13731 (v1),
   https://arxiv.org/abs/2504.13731. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13731.BIOSChannel
public import Papers.arxiv_2504_13731.BlockDecoding
public import Papers.arxiv_2504_13731.CodingTheorems
public import Papers.arxiv_2504_13731.PartialErrorExponent
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import PaperLib.InformationTheory.Coding.CoveringRate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Algebra.CharP.Two
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Two-Channel Coding Theorem and Theorem 2 (Systematic BGM Codes)

Formalization of the constructive two-step decoder (LCDA followed by parity-check ML selection),
the general two-channel systematic BGM coding theorem (`twoChannel_SBGMC_coding_theorem`), and
Theorem 2 (`\label{main_theorem}`, Section III-A / IV-D) for Wang, Meng, and Ma,
"Systematic Bernoulli Generator Matrix Codes" (`arXiv:2504.13731v1`).

## Main declarations

- **Two-step decoder (Section IV-D)**: `twoStepPick`, `twoStepPick_mem_of_nonempty`,
  `le_blockDensity_twoStepPick`, `measurable_twoStepPick`, `twoStepDecoder`,
  `measurable_twoStepDecoder`.
- **Two-channel coding theorem & Theorem 2**:
  `twoChannel_SBGMC_coding_theorem`, `main_theorem`, `main_theorem_fromCols`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2504_13731

private lemma sysBlockMeasure_def {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]
    (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) (k m : ℕ) :
    sysBlockMeasure C₁ C₂ k m = (C₁.blockMeasure (Fin k)).prod (C₂.blockMeasure (Fin m)) := rfl

private lemma sysBlockDensity_def {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]
    (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) (vy : (Fin k → V) × (Fin m → Y)) :
    sysBlockDensity C₁ C₂ G u vy = C₁.blockDensity u vy.1 * C₂.blockDensity (u ᵥ* G) vy.2 := rfl

private lemma min_one_le_rpow_two {u γ : ℝ} (hu : 0 ≤ u) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    min (1 : ℝ) u ≤ u ^ γ := by
  by_cases hu1 : u ≤ 1
  · rw [min_eq_right hu1]; rcases eq_or_lt_of_le hu with rfl | hpos
    · exact Real.rpow_nonneg le_rfl γ
    · exact (Real.rpow_one u).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hpos hu1 hγ1)
  · rw [min_eq_left (le_of_not_ge hu1)]; exact Real.one_le_rpow (le_of_not_ge hu1) hγ0

private lemma measurable_comp_blockDensity_le_two {Y α : Type*} [MeasurableSpace Y]
    [MeasurableSpace α] {n : ℕ} (C : BIOSChannel Y) (g : Finset (Fin n → ZMod 2) → α) :
    Measurable fun y ↦
      g (Finset.univ.filter fun u ↦ C.blockDensity 0 y ≤ C.blockDensity u y) := by
  let T : (Fin n → Y) → Finset (Fin n → ZMod 2) := fun y ↦
    Finset.univ.filter fun u ↦ C.blockDensity 0 y ≤ C.blockDensity u y
  have hpt : ∀ R, MeasurableSet (T ⁻¹' {R}) := fun R ↦ by
    rw [show T ⁻¹' {R} = (⋂ u ∈ R, {y | C.blockDensity 0 y ≤ C.blockDensity u y}) ∩
        (⋂ u ∈ Rᶜ, {y | ¬ C.blockDensity 0 y ≤ C.blockDensity u y}) by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_compl, Finset.ext_iff, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun hR ↦ ⟨fun u hu ↦ (hR u).mpr hu, fun u hu ↦ by simpa using (hR u).not.mpr hu⟩,
        fun ⟨h1, h2⟩ u ↦ ⟨fun h ↦ by_contra fun hc ↦ h2 u hc h, fun hu ↦ h1 u hu⟩⟩]
    exact (MeasurableSet.biInter R.countable_toSet fun u _ ↦ measurableSet_le
      (C.measurable_blockDensity 0) (C.measurable_blockDensity u)).inter (MeasurableSet.biInter
      Rᶜ.countable_toSet fun u _ ↦ (measurableSet_le (C.measurable_blockDensity 0)
      (C.measurable_blockDensity u)).compl)
  intro s _; rw [show (fun y ↦ g (T y)) ⁻¹' s = ⋃ R ∈ g ⁻¹' s, T ⁻¹' {R} by ext y; simp]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun R _ ↦ hpt R

private lemma lcdaList_nonempty {k mT : ℕ} {V : Type*} [MeasurableSpace V] (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (v : Fin k → V) : (lcdaList C A v).Nonempty :=
  ⟨lcdaPick C A v 0, (mem_lcdaList_iff C A v _).mpr (by
    have h0 : lcdaPick C A v 0 ∈ cosetOf A 0 :=
      lcdaPick_mem_cosetOf C A v ⟨0, Matrix.zero_vecMul _⟩
    rw [mem_cosetOf_iff] at h0; rw [h0])⟩

/-! ### 1. Constructive Two-Step Decoder (Section IV-D) -/

section TwoStepDecoder

/-- Step 2 of two-step decoding: given a finite candidate list `S`, select the first message
`u ∈ S` in `Fintype.equivFin (Fin k → ZMod 2)` order maximizing `C₂.blockDensity (u ᵥ* G) y`. -/
def twoStepPick {k m : ℕ} {Y : Type*} [MeasurableSpace Y] (C₂ : BIOSChannel Y)
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (S : Finset (Fin k → ZMod 2))
    (y : Fin m → Y) : Fin k → ZMod 2 := by
  classical
  exact if hS : S.Nonempty then
    let e := (Fintype.equivFin (Fin k → ZMod 2)).symm
    e (Fin.find (fun i ↦ e i ∈ S ∧
      ∀ w ∈ S, C₂.blockDensity (w ᵥ* G) y ≤ C₂.blockDensity ((e i) ᵥ* G) y) (by
        obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image S (fun w ↦ C₂.blockDensity (w ᵥ* G) y) hS
        exact ⟨Fintype.equivFin _ w₀, by simpa [e] using hw₀,
          fun w hw ↦ by simpa [e] using hmax w hw⟩))
  else 0

private lemma twoStepPick_spec {k m : ℕ} {Y : Type*} [MeasurableSpace Y] (C₂ : BIOSChannel Y)
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {S : Finset (Fin k → ZMod 2)} (hS : S.Nonempty)
    (y : Fin m → Y) :
    twoStepPick C₂ G S y ∈ S ∧
      ∀ w ∈ S, C₂.blockDensity (w ᵥ* G) y ≤ C₂.blockDensity ((twoStepPick C₂ G S y) ᵥ* G) y := by
  classical
  let e := (Fintype.equivFin (Fin k → ZMod 2)).symm
  have hspec := Fin.find_spec (p := fun i : Fin (Fintype.card (Fin k → ZMod 2)) ↦
    e i ∈ S ∧ ∀ w ∈ S, C₂.blockDensity (w ᵥ* G) y ≤ C₂.blockDensity ((e i) ᵥ* G) y) (by
      obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image S (fun w ↦ C₂.blockDensity (w ᵥ* G) y) hS
      exact ⟨Fintype.equivFin _ w₀, by simpa [e] using hw₀,
        fun w hw ↦ by simpa [e] using hmax w hw⟩)
  simpa [twoStepPick, hS, e] using hspec

/-- For any nonempty candidate list `S`, `twoStepPick C₂ G S y` belongs to `S`. -/
theorem twoStepPick_mem_of_nonempty {k m : ℕ} {Y : Type*} [MeasurableSpace Y]
    (C₂ : BIOSChannel Y) (G : Matrix (Fin k) (Fin m) (ZMod 2)) {S : Finset (Fin k → ZMod 2)}
    (hS : S.Nonempty) (y : Fin m → Y) : twoStepPick C₂ G S y ∈ S :=
  (twoStepPick_spec C₂ G hS y).1

/-- `twoStepPick C₂ G S y` maximizes `C₂.blockDensity (w ᵥ* G) y` over `w ∈ S`. -/
theorem le_blockDensity_twoStepPick {k m : ℕ} {Y : Type*} [MeasurableSpace Y]
    (C₂ : BIOSChannel Y) (G : Matrix (Fin k) (Fin m) (ZMod 2)) {S : Finset (Fin k → ZMod 2)}
    (y : Fin m → Y) {w : Fin k → ZMod 2} (hw : w ∈ S) :
    C₂.blockDensity (w ᵥ* G) y ≤ C₂.blockDensity ((twoStepPick C₂ G S y) ᵥ* G) y :=
  (twoStepPick_spec C₂ G ⟨w, hw⟩ y).2 w hw

/-- Measurability of `twoStepPick C₂ G S` for every candidate list `S`. -/
theorem measurable_twoStepPick {k m : ℕ} {Y : Type*} [MeasurableSpace Y] (C₂ : BIOSChannel Y)
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (S : Finset (Fin k → ZMod 2)) :
    Measurable (twoStepPick C₂ G S) := by
  classical
  by_cases hS : S.Nonempty
  · let e := (Fintype.equivFin (Fin k → ZMod 2)).symm
    intro s _; rw [show twoStepPick C₂ G S ⁻¹' s = ⋃ u ∈ s, twoStepPick C₂ G S ⁻¹' {u} by
      ext y; simp]
    refine MeasurableSet.biUnion (Set.toFinite s).countable fun u _ ↦ ?_
    by_cases hu : u ∈ S
    · let i := Fintype.equivFin (Fin k → ZMod 2) u
      rw [show twoStepPick C₂ G S ⁻¹' {u} =
          (⋂ w ∈ S, {y | C₂.blockDensity (w ᵥ* G) y ≤ C₂.blockDensity (u ᵥ* G) y}) ∩
          (⋂ j, ⋂ (_ : j < i), ⋂ (_ : e j ∈ S),
            (⋂ w ∈ S, {y | C₂.blockDensity (w ᵥ* G) y ≤ C₂.blockDensity ((e j) ᵥ* G) y})ᶜ) from by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, twoStepPick, hS, ↓reduceDIte]
        rw [Equiv.symm_apply_eq, Fin.find_eq_iff]
        simp only [e, i, Equiv.symm_apply_apply, hu, true_and, not_and]]
      exact (MeasurableSet.biInter S.countable_toSet fun w _ ↦ measurableSet_le
        (C₂.measurable_blockDensity (w ᵥ* G)) (C₂.measurable_blockDensity (u ᵥ* G))).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
          (MeasurableSet.biInter S.countable_toSet fun w _ ↦ measurableSet_le
            (C₂.measurable_blockDensity (w ᵥ* G))
            (C₂.measurable_blockDensity ((e j) ᵥ* G))).compl)
    · rw [show twoStepPick C₂ G S ⁻¹' {u} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
        hu (hy ▸ twoStepPick_mem_of_nonempty C₂ G hS y)]
      exact MeasurableSet.empty
  · rw [show twoStepPick C₂ G S = fun _ ↦ 0 from funext fun y ↦ by simp [twoStepPick, hS]]
    exact measurable_const

/-- Constructive two-step decoder for systematic two-channel BGM codes (Section IV-D):
(1) build the LCDA candidate list `lcdaList C₁ A vy.1` from noisy systematic bits `vy.1`,
(2) select the ML parity-check candidate from the list using noisy parity-check bits `vy.2`. -/
def twoStepDecoder {k m mT : ℕ} {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]
    (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (vy : (Fin k → V) × (Fin m → Y)) : Fin k → ZMod 2 :=
  twoStepPick C₂ G (lcdaList C₁ A vy.1) vy.2

lemma twoStepDecoder_def {k m mT : ℕ} {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]
    (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (vy : (Fin k → V) × (Fin m → Y)) :
    twoStepDecoder C₁ C₂ A G vy = twoStepPick C₂ G (lcdaList C₁ A vy.1) vy.2 := rfl

/-- Measurability of `twoStepDecoder C₁ C₂ A G`. -/
theorem measurable_twoStepDecoder {k m mT : ℕ} {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]
    (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Measurable (twoStepDecoder C₁ C₂ A G) := by
  classical
  intro s _
  rw [show twoStepDecoder C₁ C₂ A G ⁻¹' s = ⋃ u ∈ s, twoStepDecoder C₁ C₂ A G ⁻¹' {u} by
    ext vy; simp]
  refine MeasurableSet.biUnion (Set.toFinite s).countable fun u _ ↦ ?_
  rw [show twoStepDecoder C₁ C₂ A G ⁻¹' {u} = ⋃ S : Finset (Fin k → ZMod 2),
      {v : Fin k → V | lcdaList C₁ A v = S} ×ˢ {y : Fin m → Y | twoStepPick C₂ G S y = u} by
    ext vy; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod,
      Set.mem_ofPred_eq, twoStepDecoder_def]
    exact ⟨fun h ↦ ⟨lcdaList C₁ A vy.1, rfl, h⟩, fun ⟨S, hS, hpick⟩ ↦ hS ▸ hpick⟩]
  exact MeasurableSet.iUnion fun S ↦ (measurableSet_lcdaList_eq C₁ A S).prod
    ((measurableSet_singleton u).preimage (measurable_twoStepPick C₂ G S))

end TwoStepDecoder

/-! ### 2. Low-Weight and High-Weight List Error Bounds & Two-Channel Coding Theorem -/

section TwoChannelCodingTheorem

private lemma lowWeight_list_expectation_le {k m ω : ℕ} {Y : Type*} [MeasurableSpace Y]
    (C₂ : BIOSChannel Y) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : Finset (Fin k → ZMod 2)) (hL : ∀ x ∈ L, hammingNorm x = ω) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal *
          ∫ y, (if ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
            then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m) ≤
      (2 : ℝ) ^ (-(m : ℝ) * partialErrorExponent C₂ (paritySuccessProb ρ ω)
        (Real.logb 2 (Nat.choose k ω : ℝ) / m)) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hL_ne
  · simp only [Finset.notMem_empty, false_and, exists_false, ↓reduceIte, integral_zero,
      mul_zero, Finset.sum_const_zero]
    positivity
  let pG := bernoulliMatrixPMF k m ρ hρ0 hρ1
  let _ : MeasurableSpace (Matrix (Fin k) (Fin m) (ZMod 2)) := ⊤
  let _ : MeasurableSingletonClass (Matrix (Fin k) (Fin m) (ZMod 2)) := ⟨fun _ ↦ trivial⟩
  let μ := pG.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure pG
  let eL : Fin L.card ≃ L := (Finset.equivFin L).symm
  let xVec : Fin L.card → Matrix (Fin k) (Fin m) (ZMod 2) → (Fin m → ZMod 2) :=
    fun i G ↦ (eL i).1 ᵥ* G
  have hx_meas : ∀ i, Measurable (xVec i) := fun _ _ _ ↦ trivial
  have hpω0 : 0 ≤ paritySuccessProb ρ ω := paritySuccessProb_nonneg hρ0 hρ1 ω
  have hpω1 : paritySuccessProb ρ ω ≤ 1 := paritySuccessProb_le_one hρ0 hρ1 ω
  have hx_dist : ∀ i, μ.map (xVec i) =
      (bernoulliVectorPMF m (paritySuccessProb ρ ω) hpω0 hpω1).toMeasure := fun i ↦ by
    have hmap := bernoulliMatrixPMF_map_vecMul k m ρ hρ0 hρ1 (eL i).1
    rw [bernoulliVectorPMF_eq_of_eq m _ _ hpω0 hpω1 (congrArg _ (hL _ (eL i).2))] at hmap
    rw [← hmap]; exact PMF.toMeasure_map (xVec i) pG (hx_meas i)
  have hmeas_G : ∀ G : Matrix (Fin k) (Fin m) (ZMod 2),
      MeasurableSet {y : Fin m → Y | ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} :=
    fun G ↦ by
      rw [show {y | ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} =
          ⋃ x ∈ L, {y | C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} by ext y; simp]
      exact MeasurableSet.biUnion L.countable_toSet fun x _ ↦
        measurableSet_le (C₂.measurable_blockDensity 0) (C₂.measurable_blockDensity (x ᵥ* G))
  have hint_G : ∀ G : Matrix (Fin k) (Fin m) (ZMod 2), Integrable (fun y ↦ (pG G).toReal *
      if ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
      then C₂.blockDensity 0 y else 0) (C₂.blockMeasure (Fin m)) := fun G ↦
    (((C₂.integrable_blockDensity 0).indicator (hmeas_G G)).congr
      (ae_of_all _ fun y ↦ by simp [Set.indicator])).const_mul _
  have hsum_eq : ∑ G, (pG G).toReal * ∫ y, (if ∃ x ∈ L,
        C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y then C₂.blockDensity 0 y else 0)
        ∂C₂.blockMeasure (Fin m) =
      ∫ y, μ.real {G | ∃ i : Fin L.card, C₂.blockDensity 0 y ≤ C₂.blockDensity (xVec i G) y} *
        C₂.blockDensity 0 y ∂C₂.blockMeasure (Fin m) := by
    simp_rw [← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_finsetSum _ fun G _ ↦ hint_G G]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    let S : Set (Matrix (Fin k) (Fin m) (ZMod 2)) :=
      {G | ∃ i : Fin L.card, C₂.blockDensity 0 y ≤ C₂.blockDensity (xVec i G) y}
    have hiff : ∀ G, G ∈ S ↔ ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y := fun G ↦ by
      constructor
      · rintro ⟨i, hi⟩; exact ⟨(eL i).1, (eL i).2, hi⟩
      · rintro ⟨x, hx, hxle⟩; obtain ⟨i, hi⟩ := eL.surjective ⟨x, hx⟩
        exact ⟨i, by simpa [xVec, hi] using hxle⟩
    have hprob : μ.real S =
        ∑ G, if ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
          then (pG G).toReal else 0 := by
      rw [Measure.real_def, show μ = pG.toMeasure from rfl, PMF.toMeasure_apply_fintype,
        ENNReal.toReal_sum fun G _ ↦ by
          by_cases hG : G ∈ S
          · rw [Set.indicator_of_mem hG]; exact pG.apply_ne_top G
          · rw [Set.indicator_of_notMem hG]; simp]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      by_cases hG : G ∈ S
      · rw [Set.indicator_of_mem hG, ite_eq_left_iff.mpr fun h ↦ absurd (hiff G |>.mp hG) h]
      · rw [Set.indicator_of_notMem hG, ENNReal.toReal_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd (hiff G |>.mpr h) hG]
    dsimp only; rw [hprob, Finset.sum_mul]
    refine Finset.sum_congr rfl fun G _ ↦ ?_; split_ifs <;> ring
  have hpee := partial_error_exponent C₂ hpω0 hpω1 μ xVec hx_meas hx_dist
  have hcard_le : L.card ≤ Nat.choose k ω := by
    rw [← card_filter_hammingNorm_eq k ω]
    exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL x hx⟩
  have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL_ne.card_pos
  have hR_le : Real.logb 2 (L.card : ℝ) / m ≤ Real.logb 2 (Nat.choose k ω : ℝ) / m :=
    div_le_div_of_nonneg_right
      (Real.logb_le_logb_of_le (by norm_num) hL_pos (by exact_mod_cast hcard_le))
      (Nat.cast_nonneg m)
  have hant := partialErrorExponent_antitone C₂ hpω0 hpω1 hR_le
  have hexp_le : (2 : ℝ) ^ (-(m : ℝ) * partialErrorExponent C₂ (paritySuccessProb ρ ω)
        (Real.logb 2 (L.card : ℝ) / m)) ≤
      (2 : ℝ) ^ (-(m : ℝ) * partialErrorExponent C₂ (paritySuccessProb ρ ω)
        (Real.logb 2 (Nat.choose k ω : ℝ) / m)) := by
    refine (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr ?_
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hant (Nat.cast_nonneg m)
  exact hsum_eq ▸ hpee.trans hexp_le

private lemma highWeight_list_expectation_le {k m T : ℕ} {Y : Type*} [MeasurableSpace Y]
    (C₂ : BIOSChannel Y) {ρ M_L R_extra : ℝ} (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2)
    (hML0 : 0 ≤ M_L) (hML_le : 0 < m → M_L ≤ (2 : ℝ) ^ ((m : ℝ) * R_extra))
    (L : Finset (Fin k → ZMod 2)) (hL_wt : ∀ x ∈ L, T ≤ hammingNorm x)
    (hL_card : (L.card : ℝ) ≤ M_L) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (bernoulliMatrixPMF k m ρ hρ0 (hρ_half.trans (by norm_num)) G).toReal *
          ∫ y, (if ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
            then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m) ≤
      (2 : ℝ) ^ (-(m : ℝ) * partialErrorExponent C₂ (1 / 2)
        (Real.logb 2 (1 + (1 - 2 * ρ) ^ T) + R_extra)) := by
  classical
  let pG := bernoulliMatrixPMF k m ρ hρ0 (hρ_half.trans (by norm_num))
  let p2 := bernoulliVectorPMF m (1 / 2) (by norm_num) (by norm_num)
  let f : (Fin m → Y) → ℝ := fun y ↦
    ∑ G, if ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y then (pG G).toReal else 0
  have hmeas_G : ∀ G, MeasurableSet {y : Fin m → Y | ∃ x ∈ L,
      C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} := fun G ↦ by
    rw [show {y | ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} =
        ⋃ x ∈ L, {y | C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} by ext y; simp]
    exact MeasurableSet.biUnion L.countable_toSet fun x _ ↦
      measurableSet_le (C₂.measurable_blockDensity 0) (C₂.measurable_blockDensity (x ᵥ* G))
  have hsum_eq : ∑ G, (pG G).toReal * ∫ y, (if ∃ x ∈ L,
        C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y then C₂.blockDensity 0 y else 0)
        ∂C₂.blockMeasure (Fin m) =
      ∫ y, f y * C₂.blockDensity 0 y ∂C₂.blockMeasure (Fin m) := by
    have hint_G : ∀ G, Integrable (fun y ↦ (pG G).toReal *
        if ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
        then C₂.blockDensity 0 y else 0) (C₂.blockMeasure (Fin m)) := fun G ↦
      (((C₂.integrable_blockDensity 0).indicator (hmeas_G G)).congr
        (ae_of_all _ fun y ↦ by simp [Set.indicator])).const_mul _
    simp_rw [← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_finsetSum _ fun G _ ↦ hint_G G]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp [f]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun G _ ↦ ?_; split_ifs <;> ring
  let M : ℝ := M_L * (1 + (1 - 2 * ρ) ^ T) ^ m
  have h1ρ_pos : 0 < 1 + (1 - 2 * ρ) ^ T := by
    linarith [pow_nonneg (by linarith : 0 ≤ 1 - 2 * ρ) T]
  have hM0 : 0 ≤ M := mul_nonneg hML0 (pow_nonneg h1ρ_pos.le m)
  have hMR : 0 < m → M ≤ (2 : ℝ) ^ ((m : ℝ) * (Real.logb 2 (1 + (1 - 2 * ρ) ^ T) + R_extra)) :=
    fun hm ↦ by
      have hpow : (1 + (1 - 2 * ρ) ^ T) ^ m =
          (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (1 + (1 - 2 * ρ) ^ T)) := by
        conv_lhs =>
          rw [← Real.rpow_natCast (1 + (1 - 2 * ρ) ^ T) m,
            ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h1ρ_pos,
            ← Real.rpow_mul (by norm_num), mul_comm (Real.logb 2 _) (m : ℝ)]
      dsimp [M]
      rw [hpow, mul_add, Real.rpow_add (by norm_num),
        mul_comm ((2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (1 + (1 - 2 * ρ) ^ T))) _]
      exact mul_le_mul_of_nonneg_right (hML_le hm) (by positivity)
  have hf_meas : Measurable f := by
    let g : Finset (Fin m → ZMod 2) → ℝ := fun S ↦
      ∑ G, if ∃ x ∈ L, x ᵥ* G ∈ S then (pG G).toReal else 0
    rw [show f = fun y ↦ g (Finset.univ.filter fun u ↦ C₂.blockDensity 0 y ≤ C₂.blockDensity u y)
      from funext fun y ↦ Finset.sum_congr rfl fun G _ ↦ by simp]
    exact measurable_comp_blockDensity_le_two C₂ g
  have hf0 : ∀ y, 0 ≤ f y := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]
  have hf1 : ∀ y, f y ≤ 1 := fun _ ↦ (Finset.sum_le_sum fun G _ ↦ by
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans_eq (PMF.sum_toReal_eq_one pG)
  rw [hsum_eq]
  refine partialErrorExponent_integral_bound C₂ (by norm_num) (by norm_num) hM0 hMR hf_meas
    hf0 hf1 fun γ hγ y hw0 ↦ ?_
  let s : ℝ := 1 / (1 + γ)
  have hs_pos : 0 < s := div_pos one_pos (by linarith [hγ.1])
  let q_sum : ℝ := ∑ c : Fin m → ZMod 2,
    (p2 c).toReal * (C₂.blockDensity c y / C₂.blockDensity 0 y) ^ s
  have hq_nn : 0 ≤ q_sum := Finset.sum_nonneg fun c _ ↦
    mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (div_nonneg (C₂.blockDensity_nonneg c y) hw0.le) _)
  have hq_x : ∀ x ∈ L,
      ∑ G, (if C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y then (pG G).toReal else 0) ≤
        (1 + (1 - 2 * ρ) ^ T) ^ m * q_sum := fun x hx ↦ by
    have hstep1 : ∑ G, (if C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
          then (pG G).toReal else 0) ≤
        ∑ G, (pG G).toReal * (C₂.blockDensity (x ᵥ* G) y / C₂.blockDensity 0 y) ^ s :=
      Finset.sum_le_sum fun G _ ↦ by
        split_ifs with h
        · exact le_mul_of_one_le_right ENNReal.toReal_nonneg
            (Real.one_le_rpow ((one_le_div hw0).mpr h) hs_pos.le)
        · exact mul_nonneg ENNReal.toReal_nonneg
            (Real.rpow_nonneg (div_nonneg (C₂.blockDensity_nonneg _ y) hw0.le) _)
    have hstep2 : ∑ G, (pG G).toReal * (C₂.blockDensity (x ᵥ* G) y / C₂.blockDensity 0 y) ^ s =
        ∑ c : Fin m → ZMod 2, ((pG.map (fun G ↦ x ᵥ* G)) c).toReal *
          (C₂.blockDensity c y / C₂.blockDensity 0 y) ^ s := by
      rw [← Equiv.sum_comp (Equiv.refl _)]
      have hpush : ∀ c : Fin m → ZMod 2, ((pG.map (fun G ↦ x ᵥ* G)) c).toReal =
          ∑ G, if x ᵥ* G = c then (pG G).toReal else 0 := fun c ↦ by
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun G _ ↦ by
          split_ifs <;> [exact PMF.apply_ne_top _ G; exact ENNReal.zero_ne_top]]
        exact Finset.sum_congr rfl fun G _ ↦ by
          by_cases hG : x ᵥ* G = c
          · simp [hG]
          · simp only [hG, Ne.symm hG, ↓reduceIte, ENNReal.toReal_zero]
      simp_rw [hpush, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [Finset.sum_eq_single (x ᵥ* G) (fun c _ hc ↦ by simp [hc.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hstep3 : ∑ c : Fin m → ZMod 2, ((pG.map (fun G ↦ x ᵥ* G)) c).toReal *
          (C₂.blockDensity c y / C₂.blockDensity 0 y) ^ s ≤
        (1 + (1 - 2 * ρ) ^ T) ^ m * q_sum := by
      dsimp [q_sum]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
      have hrho := lemma_for_rho hρ0 hρ_half (hL_wt x hx) c
      have hprob_c : ((pG.map (fun G ↦ x ᵥ* G)) c).toReal ≤
          (1 + (1 - 2 * ρ) ^ T) ^ m * (p2 c).toReal := by
        have h1T : (1 - paritySuccessProb ρ T) ^ m = (1 + (1 - 2 * ρ) ^ T) ^ m * (2 : ℝ)⁻¹ ^ m := by
          rw [one_sub_paritySuccessProb, div_eq_mul_inv, mul_pow]
        rw [← toReal_bernoulliVectorPMF_half m c] at h1T
        exact (hrho.1.trans hrho.2).trans_eq h1T
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprob_c
        (Real.rpow_nonneg (div_nonneg (C₂.blockDensity_nonneg c y) hw0.le) _)
    exact hstep1.trans (hstep2 ▸ hstep3)
  have hf_ub : f y ≤ min 1 (M * q_sum) := le_min (hf1 y) (by
    calc f y ≤ ∑ G, ∑ x ∈ L, (if C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
            then (pG G).toReal else 0) := Finset.sum_le_sum fun G _ ↦ by
          split_ifs with h
          · obtain ⟨x, hxL, hx⟩ := h
            exact (Finset.single_le_sum (fun z _ ↦ by
              split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl) hxL).trans_eq'
              (by simp [hx])
          · exact Finset.sum_nonneg fun z _ ↦ by
              split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
      _ = ∑ x ∈ L, ∑ G, (if C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
            then (pG G).toReal else 0) := Finset.sum_comm
      _ ≤ ∑ _x ∈ L, (1 + (1 - 2 * ρ) ^ T) ^ m * q_sum := Finset.sum_le_sum fun x hx ↦ hq_x x hx
      _ = (L.card : ℝ) * ((1 + (1 - 2 * ρ) ^ T) ^ m * q_sum) := by simp
      _ ≤ M_L * ((1 + (1 - 2 * ρ) ^ T) ^ m * q_sum) :=
          mul_le_mul_of_nonneg_right hL_card (mul_nonneg (pow_nonneg h1ρ_pos.le m) hq_nn)
      _ = M * q_sum := by dsimp [M]; ring)
  exact (hf_ub.trans (min_one_le_rpow_two (mul_nonneg hM0 hq_nn) hγ.1 hγ.2)).trans_eq
    (Real.mul_rpow hM0 hq_nn)

private lemma twoStepDecoder_ensemble_fer_le {k m mT : ℕ} {V Y : Type*}
    [MeasurableSpace V] [MeasurableSpace Y] (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (T : ℕ) {ρ δ_L ε₁ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2) (hm : 1 ≤ m)
    (hL_size : ∀ v : Fin k → V,
      ((lcdaList C₁ A v).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (1 - C₁.biosCapacity + δ_L)))
    (hmiss : ∀ u : Fin k → ZMod 2,
      ∫ v, (if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0)
        ∂C₁.blockMeasure (Fin k) ≤ ε₁) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (bernoulliMatrixPMF k m ρ hρ0 (hρ_half.trans (by norm_num)) G).toReal *
          frameErrorRate (sysBlockMeasure C₁ C₂ k m) (sysBlockDensity C₁ C₂ G)
            (densityMLDecoder (sysBlockDensity C₁ C₂ G)) ≤
      ε₁ +
        (∑ ω ∈ Finset.Ico 1 T, (2 : ℝ) ^ (-(m : ℝ) * partialErrorExponent C₂
          (paritySuccessProb ρ ω) (Real.logb 2 (Nat.choose k ω : ℝ) / m))) +
        (2 : ℝ) ^ (-(m : ℝ) * partialErrorExponent C₂ (1 / 2)
          (Real.logb 2 (1 + (1 - 2 * ρ) ^ T) + (k : ℝ) / m * (1 - C₁.biosCapacity + δ_L))) := by
  classical
  let pG := bernoulliMatrixPMF k m ρ hρ0 (hρ_half.trans (by norm_num))
  let M_L : ℝ := (2 : ℝ) ^ ((k : ℝ) * (1 - C₁.biosCapacity + δ_L))
  let B_lo : ℝ := ∑ ω ∈ Finset.Ico 1 T, (2 : ℝ) ^ (-(m : ℝ) * partialErrorExponent C₂
    (paritySuccessProb ρ ω) (Real.logb 2 (Nat.choose k ω : ℝ) / m))
  let B_hi : ℝ := (2 : ℝ) ^ (-(m : ℝ) * partialErrorExponent C₂ (1 / 2)
    (Real.logb 2 (1 + (1 - 2 * ρ) ^ T) + (k : ℝ) / m * (1 - C₁.biosCapacity + δ_L)))
  have hB_nn : 0 ≤ B_lo + B_hi :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hS_bd : ∀ (u : Fin k → ZMod 2) (S : Finset (Fin k → ZMod 2)),
      u ∈ S → (S.card : ℝ) ≤ M_L →
      ∑ G, (pG G).toReal * ∫ y, (if ∃ w ∈ S, w ≠ u ∧
          C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
          then C₂.blockDensity (u ᵥ* G) y else 0) ∂C₂.blockMeasure (Fin m) ≤ B_lo + B_hi := by
    intro u S _ hScard
    let L : Finset (Fin k → ZMod 2) := (S.erase u).image (· + u)
    have hL_card : (L.card : ℝ) ≤ M_L :=
      (Nat.cast_le.mpr (Finset.card_image_le.trans Finset.card_erase_le)).trans hScard
    have h0_notMem : (0 : Fin k → ZMod 2) ∉ L := by
      simp only [L, Finset.mem_image, Finset.mem_erase, not_exists, not_and]
      rintro w ⟨hwu, _⟩ hw0; apply hwu
      have h1 : w + u + u = 0 + u := congrArg (· + u) hw0
      have h2 : u + u = 0 := funext fun i ↦ by
        simp [TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (u i)]
      simpa [add_assoc, h2] using h1
    let L_hi : Finset (Fin k → ZMod 2) := L.filter fun x ↦ T ≤ hammingNorm x
    let L_ω : ℕ → Finset (Fin k → ZMod 2) := fun ω ↦ L.filter fun x ↦ hammingNorm x = ω
    have hshift : ∀ G : Matrix (Fin k) (Fin m) (ZMod 2),
        ∫ y, (if ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
          then C₂.blockDensity (u ᵥ* G) y else 0) ∂C₂.blockMeasure (Fin m) ≤
        (∑ ω ∈ Finset.Ico 1 T,
          ∫ y, (if ∃ x ∈ L_ω ω, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
            then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m)) +
        ∫ y, (if ∃ x ∈ L_hi, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
          then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m) := fun G ↦ by
      let φ := C₂.blockSymm_MeasurableEquiv (u ᵥ* G)
      have hcomp := (C₂.measurePreserving_blockSymm (u ᵥ* G)).integral_comp' (f := φ) fun y ↦
        if ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
          then C₂.blockDensity 0 y else 0
      have hcongr : (∫ y, (if ∃ x ∈ L, C₂.blockDensity 0 (φ y) ≤ C₂.blockDensity (x ᵥ* G) (φ y)
            then C₂.blockDensity 0 (φ y) else 0) ∂C₂.blockMeasure (Fin m)) =
          ∫ y, (if ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
            then C₂.blockDensity (u ᵥ* G) y else 0) ∂C₂.blockMeasure (Fin m) :=
        MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ by
          have h0 : C₂.blockDensity 0 (φ y) = C₂.blockDensity (u ᵥ* G) y := by
            simpa [φ] using (C₂.blockDensity_add 0 (u ᵥ* G) y).symm
          have hx : ∀ x : Fin k → ZMod 2,
              C₂.blockDensity (x ᵥ* G) (φ y) = C₂.blockDensity ((x + u) ᵥ* G) y := fun x ↦ by
            simpa [φ, Matrix.add_vecMul] using (C₂.blockDensity_add (x ᵥ* G) (u ᵥ* G) y).symm
          have hex : (∃ x ∈ L, C₂.blockDensity 0 (φ y) ≤ C₂.blockDensity (x ᵥ* G) (φ y)) ↔
              (∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y) := by
            constructor
            · rintro ⟨x, hxL, hle⟩; simp only [L, Finset.mem_image, Finset.mem_erase] at hxL
              obtain ⟨w, ⟨hwu, hwS⟩, rfl⟩ := hxL
              have h2 : u + u = 0 := funext fun i ↦ by
                simp [TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (u i)]
              refine ⟨w, hwS, hwu, ?_⟩
              simpa [h0, hx, add_assoc, h2] using hle
            · rintro ⟨w, hwS, hwu, hle⟩
              have h2 : u + u = 0 := funext fun i ↦ by
                simp [TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (u i)]
              refine ⟨w + u, Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwu, hwS⟩, rfl⟩, ?_⟩
              simpa [h0, hx, add_assoc, h2] using hle
          by_cases h1 : ∃ x ∈ L, C₂.blockDensity 0 (φ y) ≤ C₂.blockDensity (x ᵥ* G) (φ y)
          · have h2 := hex.mp h1; simp only [h1, h2, ↓reduceIte]; exact h0
          · have h2 : ¬ ∃ w ∈ S, w ≠ u ∧
                C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y := mt hex.mpr h1
            simp only [h1, h2, ↓reduceIte])
      rw [← hcongr, hcomp]
      have hmeas_set : ∀ (F : Finset (Fin k → ZMod 2)),
          MeasurableSet
            {y : Fin m → Y | ∃ x ∈ F, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} :=
        fun F ↦ by
          rw [show {y | ∃ x ∈ F, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} =
              ⋃ x ∈ F, {y | C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y} by ext y; simp]
          exact MeasurableSet.biUnion F.countable_toSet fun x _ ↦
            measurableSet_le (C₂.measurable_blockDensity 0) (C₂.measurable_blockDensity (x ᵥ* G))
      have hint_L : Integrable (fun y ↦ if ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
          then C₂.blockDensity 0 y else 0) (C₂.blockMeasure (Fin m)) :=
        ((C₂.integrable_blockDensity 0).indicator (hmeas_set L)).congr
          (ae_of_all _ fun y ↦ by simp [Set.indicator])
      have hint_sum : Integrable (fun y ↦
          (∑ ω ∈ Finset.Ico 1 T, if ∃ x ∈ L_ω ω, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
            then C₂.blockDensity 0 y else 0) +
          (if ∃ x ∈ L_hi, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
            then C₂.blockDensity 0 y else 0)) (C₂.blockMeasure (Fin m)) :=
        (MeasureTheory.integrable_finsetSum _ fun ω _ ↦
          ((C₂.integrable_blockDensity 0).indicator (hmeas_set (L_ω ω))).congr
            (ae_of_all _ fun y ↦ by simp [Set.indicator])).add
          (((C₂.integrable_blockDensity 0).indicator (hmeas_set L_hi)).congr
            (ae_of_all _ fun y ↦ by simp [Set.indicator]))
      have hint_split : (∑ ω ∈ Finset.Ico 1 T, ∫ y, (if ∃ x ∈ L_ω ω,
              C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y then C₂.blockDensity 0 y else 0)
              ∂C₂.blockMeasure (Fin m)) +
            ∫ y, (if ∃ x ∈ L_hi, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
              then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m) =
          ∫ y, (∑ ω ∈ Finset.Ico 1 T, if ∃ x ∈ L_ω ω,
              C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y then C₂.blockDensity 0 y else 0) +
            (if ∃ x ∈ L_hi, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
              then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m) := by
        rw [← MeasureTheory.integral_finsetSum _ fun ω _ ↦
            ((C₂.integrable_blockDensity 0).indicator (hmeas_set (L_ω ω))).congr
              (ae_of_all _ fun y ↦ by simp [Set.indicator]),
          ← MeasureTheory.integral_add
            (MeasureTheory.integrable_finsetSum _ fun ω _ ↦
              ((C₂.integrable_blockDensity 0).indicator (hmeas_set (L_ω ω))).congr
                (ae_of_all _ fun y ↦ by simp [Set.indicator]))
            (((C₂.integrable_blockDensity 0).indicator (hmeas_set L_hi)).congr
              (ae_of_all _ fun y ↦ by simp [Set.indicator]))]
      rw [hint_split]
      refine MeasureTheory.integral_mono hint_L hint_sum fun y ↦ ?_
      have h0nn : 0 ≤ C₂.blockDensity 0 y := C₂.blockDensity_nonneg 0 y
      have hsum_nn : 0 ≤ ∑ ω ∈ Finset.Ico 1 T, if ∃ x ∈ L_ω ω,
          C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y then C₂.blockDensity 0 y else 0 :=
        Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> [exact h0nn; exact le_rfl]
      by_cases hL : ∃ x ∈ L, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
      · simp only [hL, ↓reduceIte]
        obtain ⟨x, hxL, hxle⟩ := hL
        have hx_ne : x ≠ 0 := fun h ↦ h0_notMem (h ▸ hxL)
        have hwt_pos : 1 ≤ hammingNorm x := hammingNorm_pos_iff.mpr hx_ne
        by_cases hxT : T ≤ hammingNorm x
        · have hhi : ∃ x ∈ L_hi, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y :=
            ⟨x, Finset.mem_filter.mpr ⟨hxL, hxT⟩, hxle⟩
          simp only [hhi, ↓reduceIte]; linarith
        · have hmem : hammingNorm x ∈ Finset.Ico 1 T :=
            Finset.mem_Ico.mpr ⟨hwt_pos, lt_of_not_ge hxT⟩
          have hlo : ∃ x' ∈ L_ω (hammingNorm x),
              C₂.blockDensity 0 y ≤ C₂.blockDensity (x' ᵥ* G) y :=
            ⟨x, Finset.mem_filter.mpr ⟨hxL, rfl⟩, hxle⟩
          have hterm : C₂.blockDensity 0 y ≤ ∑ ω ∈ Finset.Ico 1 T,
              if ∃ x' ∈ L_ω ω, C₂.blockDensity 0 y ≤ C₂.blockDensity (x' ᵥ* G) y
              then C₂.blockDensity 0 y else 0 :=
            (Finset.single_le_sum
              (fun ω _ ↦ by split_ifs <;> [exact h0nn; exact le_rfl]) hmem).trans_eq'
              (by simp [hlo])
          have hhi_nn : 0 ≤ if ∃ x ∈ L_hi, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
              then C₂.blockDensity 0 y else 0 := by split_ifs <;> [exact h0nn; exact le_rfl]
          linarith
      · simp only [hL, ↓reduceIte]
        have hhi_nn : 0 ≤ if ∃ x ∈ L_hi, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
            then C₂.blockDensity 0 y else 0 := by split_ifs <;> [exact h0nn; exact le_rfl]
        linarith
    calc ∑ G, (pG G).toReal * ∫ y, (if ∃ w ∈ S, w ≠ u ∧
            C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
            then C₂.blockDensity (u ᵥ* G) y else 0) ∂C₂.blockMeasure (Fin m)
        ≤ ∑ G, (pG G).toReal * ((∑ ω ∈ Finset.Ico 1 T, ∫ y, (if ∃ x ∈ L_ω ω,
              C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
              then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m)) +
            ∫ y, (if ∃ x ∈ L_hi, C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
              then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m)) :=
          Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left (hshift G) ENNReal.toReal_nonneg
      _ = (∑ ω ∈ Finset.Ico 1 T, ∑ G, (pG G).toReal * ∫ y, (if ∃ x ∈ L_ω ω,
              C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
              then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m)) +
            ∑ G, (pG G).toReal * ∫ y, (if ∃ x ∈ L_hi,
              C₂.blockDensity 0 y ≤ C₂.blockDensity (x ᵥ* G) y
              then C₂.blockDensity 0 y else 0) ∂C₂.blockMeasure (Fin m) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ B_lo + B_hi := by
          refine add_le_add (Finset.sum_le_sum fun ω _ ↦ lowWeight_list_expectation_le C₂ hρ0
            (hρ_half.trans (by norm_num)) (L_ω ω) fun x hx ↦ (Finset.mem_filter.mp hx).2) ?_
          refine highWeight_list_expectation_le C₂ hρ0 hρ_half (by positivity) (fun _ ↦ by
            dsimp [M_L]; rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'])
            L_hi (fun x hx ↦ (Finset.mem_filter.mp hx).2)
            ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hL_card)
  have hu_bd : ∀ u : Fin k → ZMod 2,
      ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), (pG G).toReal *
        condFrameError (sysBlockMeasure C₁ C₂ k m) (sysBlockDensity C₁ C₂ G)
          (twoStepDecoder C₁ C₂ A G) u ≤ ε₁ + B_lo + B_hi := fun u ↦ by
    let S_u : Finset (Finset (Fin k → ZMod 2)) :=
      Finset.univ.filter fun S ↦ u ∈ S ∧ (S.card : ℝ) ≤ M_L
    let w_A : Finset (Fin k → ZMod 2) → ℝ := fun S ↦
      ∫ v, (if lcdaList C₁ A v = S then C₁.blockDensity u v else 0) ∂C₁.blockMeasure (Fin k)
    have hcond_G : ∀ G : Matrix (Fin k) (Fin m) (ZMod 2),
        condFrameError (sysBlockMeasure C₁ C₂ k m) (sysBlockDensity C₁ C₂ G)
          (twoStepDecoder C₁ C₂ A G) u ≤
          (∫ v, (if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0)
            ∂C₁.blockMeasure (Fin k)) +
          ∑ S ∈ S_u, w_A S * ∫ y, (if ∃ w ∈ S, w ≠ u ∧
            C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
            then C₂.blockDensity (u ᵥ* G) y else 0) ∂C₂.blockMeasure (Fin m) := fun G ↦ by
      let dec := twoStepDecoder C₁ C₂ A G
      have hdec_m : Measurable dec := measurable_twoStepDecoder C₁ C₂ A G
      have hint_l : Integrable (({vy : (Fin k → V) × (Fin m → Y) | dec vy ≠ u}).indicator
          (sysBlockDensity C₁ C₂ G u)) (sysBlockMeasure C₁ C₂ k m) :=
        (integrable_sysBlockDensity C₁ C₂ G u).indicator
          ((measurableSet_singleton u).compl.preimage hdec_m)
      have hmiss_m : MeasurableSet {v : Fin k → V | u ∉ lcdaList C₁ A v} :=
        (measurableSet_mem_lcdaList C₁ A u).compl
      have hint_miss : Integrable (fun vy : (Fin k → V) × (Fin m → Y) ↦
          (if u ∉ lcdaList C₁ A vy.1 then C₁.blockDensity u vy.1 else 0) *
            C₂.blockDensity (u ᵥ* G) vy.2) (sysBlockMeasure C₁ C₂ k m) := by
        have hint1 : Integrable (fun v ↦
            if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0)
            (C₁.blockMeasure (Fin k)) :=
          ((C₁.integrable_blockDensity u).indicator hmiss_m).congr
            (ae_of_all _ fun v ↦ by by_cases hv : u ∉ lcdaList C₁ A v <;> simp [Set.indicator, hv])
        rw [sysBlockMeasure_def]
        exact hint1.mul_prod (C₂.integrable_blockDensity (u ᵥ* G))
      have hS_meas : ∀ S : Finset (Fin k → ZMod 2),
          MeasurableSet {y : Fin m → Y | ∃ w ∈ S, w ≠ u ∧
            C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y} := fun S ↦ by
        rw [show {y | ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y} =
            ⋃ w ∈ S.erase u, {y | C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y} by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase]
          exact ⟨fun ⟨w, hwS, hwu, h⟩ ↦ ⟨w, ⟨hwu, hwS⟩, h⟩,
            fun ⟨w, ⟨hwu, hwS⟩, h⟩ ↦ ⟨w, hwS, hwu, h⟩⟩]
        exact MeasurableSet.biUnion (S.erase u).countable_toSet fun w _ ↦
          measurableSet_le (C₂.measurable_blockDensity (u ᵥ* G))
            (C₂.measurable_blockDensity (w ᵥ* G))
      have hint_S : ∀ S : Finset (Fin k → ZMod 2),
          Integrable (fun vy : (Fin k → V) × (Fin m → Y) ↦
            (if lcdaList C₁ A vy.1 = S then C₁.blockDensity u vy.1 else 0) *
            (if ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) vy.2 ≤ C₂.blockDensity (w ᵥ* G) vy.2
              then C₂.blockDensity (u ᵥ* G) vy.2 else 0)) (sysBlockMeasure C₁ C₂ k m) := fun S ↦ by
        have h1 : Integrable (fun v ↦
            if lcdaList C₁ A v = S then C₁.blockDensity u v else 0)
            (C₁.blockMeasure (Fin k)) :=
          ((C₁.integrable_blockDensity u).indicator (measurableSet_lcdaList_eq C₁ A S)).congr
            (ae_of_all _ fun v ↦ by by_cases hv : lcdaList C₁ A v = S <;> simp [Set.indicator, hv])
        have h2 : Integrable (fun y ↦
            if ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
            then C₂.blockDensity (u ᵥ* G) y else 0) (C₂.blockMeasure (Fin m)) :=
          ((C₂.integrable_blockDensity (u ᵥ* G)).indicator (hS_meas S)).congr
            (ae_of_all _ fun y ↦ by
              by_cases hy : ∃ w ∈ S, w ≠ u ∧
                C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y <;>
                simp [Set.indicator, hy])
        rw [sysBlockMeasure_def]
        exact h1.mul_prod h2
      have hint_r : Integrable (fun vy : (Fin k → V) × (Fin m → Y) ↦
          (if u ∉ lcdaList C₁ A vy.1 then C₁.blockDensity u vy.1 else 0) *
            C₂.blockDensity (u ᵥ* G) vy.2 +
          ∑ S ∈ S_u, (if lcdaList C₁ A vy.1 = S then C₁.blockDensity u vy.1 else 0) *
            (if ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) vy.2 ≤ C₂.blockDensity (w ᵥ* G) vy.2
              then C₂.blockDensity (u ᵥ* G) vy.2 else 0)) (sysBlockMeasure C₁ C₂ k m) :=
        hint_miss.add (MeasureTheory.integrable_finsetSum _ fun S _ ↦ hint_S S)
      have hrhs_eq : (∫ v, (if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0)
              ∂C₁.blockMeasure (Fin k)) +
            ∑ S ∈ S_u, w_A S * ∫ y, (if ∃ w ∈ S, w ≠ u ∧
              C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
              then C₂.blockDensity (u ᵥ* G) y else 0) ∂C₂.blockMeasure (Fin m) =
          ∫ vy, ((if u ∉ lcdaList C₁ A vy.1 then C₁.blockDensity u vy.1 else 0) *
              C₂.blockDensity (u ᵥ* G) vy.2 +
            ∑ S ∈ S_u, (if lcdaList C₁ A vy.1 = S then C₁.blockDensity u vy.1 else 0) *
              (if ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) vy.2 ≤ C₂.blockDensity (w ᵥ* G) vy.2
                then C₂.blockDensity (u ᵥ* G) vy.2 else 0)) ∂sysBlockMeasure C₁ C₂ k m := by
        rw [MeasureTheory.integral_add hint_miss
          (MeasureTheory.integrable_finsetSum _ fun S _ ↦ hint_S S),
          MeasureTheory.integral_finsetSum _ fun S _ ↦ hint_S S]
        congr 1
        · symm; rw [sysBlockMeasure_def, MeasureTheory.integral_prod_mul
            (f := fun v ↦ if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0)
            (g := fun y ↦ C₂.blockDensity (u ᵥ* G) y),
            C₂.integral_blockDensity_eq_one (u ᵥ* G), mul_one]
        · refine Finset.sum_congr rfl fun S _ ↦ ?_
          symm; rw [sysBlockMeasure_def, MeasureTheory.integral_prod_mul
            (f := fun v ↦ if lcdaList C₁ A v = S then C₁.blockDensity u v else 0)
            (g := fun y ↦ if ∃ w ∈ S, w ≠ u ∧
              C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
              then C₂.blockDensity (u ᵥ* G) y else 0)]
      rw [condFrameError_def, hrhs_eq]
      refine MeasureTheory.integral_mono hint_l hint_r fun ⟨v, y⟩ ↦ ?_
      have hv_nn : 0 ≤ C₁.blockDensity u v := C₁.blockDensity_nonneg u v
      have hy_nn : 0 ≤ C₂.blockDensity (u ᵥ* G) y := C₂.blockDensity_nonneg (u ᵥ* G) y
      have hterm1_nn : 0 ≤ (if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0) *
          C₂.blockDensity (u ᵥ* G) y :=
        mul_nonneg (by split_ifs <;> first | exact le_rfl | exact hv_nn) hy_nn
      have hsum_nn : 0 ≤ ∑ S ∈ S_u, (if lcdaList C₁ A v = S then C₁.blockDensity u v else 0) *
          (if ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
            then C₂.blockDensity (u ᵥ* G) y else 0) :=
        Finset.sum_nonneg fun S _ ↦ mul_nonneg
          (by split_ifs <;> first | exact le_rfl | exact hv_nn)
          (by split_ifs <;> first | exact le_rfl | exact hy_nn)
      by_cases hdec : dec (v, y) = u
      · rw [Set.indicator_of_notMem (not_not.mpr hdec)]; linarith
      · rw [Set.indicator_of_mem hdec, sysBlockDensity_def]
        by_cases hu : u ∈ lcdaList C₁ A v
        · have hS_mem : lcdaList C₁ A v ∈ S_u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hL_size v⟩
          have hw_ex : ∃ w ∈ lcdaList C₁ A v, w ≠ u ∧
              C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y :=
            ⟨dec (v, y), twoStepPick_mem_of_nonempty C₂ G ⟨u, hu⟩ y, hdec,
              le_blockDensity_twoStepPick C₂ G y hu⟩
          have hle_sum : C₁.blockDensity u v * C₂.blockDensity (u ᵥ* G) y ≤
              ∑ S ∈ S_u, (if lcdaList C₁ A v = S then C₁.blockDensity u v else 0) *
                (if ∃ w ∈ S, w ≠ u ∧ C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
                  then C₂.blockDensity (u ᵥ* G) y else 0) :=
            (Finset.single_le_sum (fun S _ ↦ mul_nonneg
                (by split_ifs <;> first | exact le_rfl | exact hv_nn)
                (by split_ifs <;> first | exact le_rfl | exact hy_nn)) hS_mem).trans_eq'
              (by simp [hw_ex])
          linarith
        · have hmiss_eq : (if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0) *
              C₂.blockDensity (u ᵥ* G) y = C₁.blockDensity u v * C₂.blockDensity (u ᵥ* G) y := by
            simp [hu]
          linarith
    have hw_nn : ∀ S, 0 ≤ w_A S := fun S ↦ MeasureTheory.integral_nonneg fun v ↦ by
      split_ifs <;> [exact C₁.blockDensity_nonneg u v; exact le_rfl]
    have hw_sum_le : ∑ S ∈ S_u, w_A S ≤ 1 := by
      have hint_w : ∀ S, Integrable (fun v ↦ if lcdaList C₁ A v = S then C₁.blockDensity u v else 0)
          (C₁.blockMeasure (Fin k)) := fun S ↦
        ((C₁.integrable_blockDensity u).indicator (measurableSet_lcdaList_eq C₁ A S)).congr
          (ae_of_all _ fun v ↦ by simp [Set.indicator])
      rw [← MeasureTheory.integral_finsetSum _ fun S _ ↦ hint_w S,
        ← C₁.integral_blockDensity_eq_one u]
      refine MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun S _ ↦ hint_w S)
        (C₁.integrable_blockDensity u) fun v ↦ ?_
      by_cases hmem : lcdaList C₁ A v ∈ S_u
      · rw [Finset.sum_eq_single (lcdaList C₁ A v)
          (fun S _ hS ↦ by simp [hS.symm]) (fun h ↦ absurd hmem h)]
        simp
      · rw [Finset.sum_eq_zero fun S hS ↦ by
          rw [ite_eq_right_iff]; intro heq; exact absurd (heq ▸ hS) hmem]
        exact C₁.blockDensity_nonneg u v
    calc ∑ G, (pG G).toReal * condFrameError (sysBlockMeasure C₁ C₂ k m)
          (sysBlockDensity C₁ C₂ G) (twoStepDecoder C₁ C₂ A G) u
        ≤ ∑ G, (pG G).toReal * ((∫ v, (if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0)
              ∂C₁.blockMeasure (Fin k)) +
            ∑ S ∈ S_u, w_A S * ∫ y, (if ∃ w ∈ S, w ≠ u ∧
              C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
              then C₂.blockDensity (u ᵥ* G) y else 0) ∂C₂.blockMeasure (Fin m)) :=
          Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left (hcond_G G) ENNReal.toReal_nonneg
      _ = (∫ v, (if u ∉ lcdaList C₁ A v then C₁.blockDensity u v else 0)
              ∂C₁.blockMeasure (Fin k)) +
            ∑ S ∈ S_u, w_A S * ∑ G, (pG G).toReal * ∫ y, (if ∃ w ∈ S, w ≠ u ∧
              C₂.blockDensity (u ᵥ* G) y ≤ C₂.blockDensity (w ᵥ* G) y
              then C₂.blockDensity (u ᵥ* G) y else 0) ∂C₂.blockMeasure (Fin m) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            PMF.sum_toReal_eq_one pG, one_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_
          refine Finset.sum_congr rfl fun G _ ↦ by ring
      _ ≤ ε₁ + ∑ S ∈ S_u, w_A S * (B_lo + B_hi) :=
          add_le_add (hmiss u) (Finset.sum_le_sum fun S hS ↦
            mul_le_mul_of_nonneg_left
              (hS_bd u S (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2) (hw_nn S))
      _ = ε₁ + (∑ S ∈ S_u, w_A S) * (B_lo + B_hi) := by rw [← Finset.sum_mul]
      _ ≤ ε₁ + 1 * (B_lo + B_hi) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hw_sum_le hB_nn)
      _ = ε₁ + B_lo + B_hi := by ring
  have hml_le : ∑ G, (pG G).toReal * frameErrorRate (sysBlockMeasure C₁ C₂ k m)
        (sysBlockDensity C₁ C₂ G) (densityMLDecoder (sysBlockDensity C₁ C₂ G)) ≤
      ∑ G, (pG G).toReal * frameErrorRate (sysBlockMeasure C₁ C₂ k m)
        (sysBlockDensity C₁ C₂ G) (twoStepDecoder C₁ C₂ A G) :=
    Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left
      (frameErrorRate_le_of_isDensityMLDecoder (sysBlockMeasure C₁ C₂ k m)
        (sysBlockDensity C₁ C₂ G) (integral_sysBlockDensity_eq_one C₁ C₂ G)
        (measurable_densityMLDecoder _ (measurable_sysBlockDensity C₁ C₂ G))
        (isDensityMLDecoder_densityMLDecoder _) (measurable_twoStepDecoder C₁ C₂ A G))
      ENNReal.toReal_nonneg
  have havg_two : ∑ G, (pG G).toReal * frameErrorRate (sysBlockMeasure C₁ C₂ k m)
        (sysBlockDensity C₁ C₂ G) (twoStepDecoder C₁ C₂ A G) ≤ ε₁ + B_lo + B_hi := by
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin k → ZMod 2) := by positivity
    simp_rw [frameErrorRate_def, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [div_le_iff₀ hcard_pos, Finset.sum_comm]
    calc ∑ u : Fin k → ZMod 2, ∑ G, (pG G).toReal *
          condFrameError (sysBlockMeasure C₁ C₂ k m) (sysBlockDensity C₁ C₂ G)
            (twoStepDecoder C₁ C₂ A G) u
        ≤ ∑ _u : Fin k → ZMod 2, (ε₁ + B_lo + B_hi) := Finset.sum_le_sum fun u _ ↦ hu_bd u
      _ = (ε₁ + B_lo + B_hi) * (Fintype.card (Fin k → ZMod 2) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact hml_le.trans havg_two

/-- **General Two-Channel Systematic BGM Coding Theorem**:
Let `C₁ : BIOSChannel V` and `C₂ : BIOSChannel Y` be BIOS channels, and let `m : ℕ → ℕ` satisfy
`∀ᶠ k, r_lo * k ≤ m k` with `(1 - C₁.biosCapacity + δ_L) / r_lo < C₂.biosCapacity` (`r_lo > 0`,
`δ_L > 0`). For any positive `ρ ≤ 1 / 2` and `ε, η > 0`, for all sufficiently large `k` there
exists a binary parity-check generator matrix `G : Matrix (Fin k) (Fin (m k)) (ZMod 2)` with
`matrixDensity G - ρ` in `(-η, η)` and two-channel systematic MLD frame error rate at most `ε`. -/
theorem twoChannel_SBGMC_coding_theorem {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]
    (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {r_lo δ_L ρ ε η : ℝ}
    (hr_pos : 0 < r_lo) (hδL : 0 < δ_L)
    (hcap : (1 - C₁.biosCapacity + δ_L) / r_lo < C₂.biosCapacity)
    (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2) (hε : 0 < ε) (hη : 0 < η)
    {m : ℕ → ℕ} (hm : ∀ᶠ k : ℕ in atTop, r_lo * (k : ℝ) ≤ (m k : ℝ)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ G : Matrix (Fin k) (Fin (m k)) (ZMod 2),
        |matrixDensity G - ρ| < η ∧
        frameErrorRate (sysBlockMeasure C₁ C₂ k (m k)) (sysBlockDensity C₁ C₂ G)
          (densityMLDecoder (sysBlockDensity C₁ C₂ G)) ≤ ε := by
  have h1C1_nn : 0 ≤ 1 - C₁.biosCapacity + δ_L := by linarith [C₁.biosCapacity_le_one]
  have h1C1_pos : 0 < 1 - C₁.biosCapacity + δ_L := by linarith [C₁.biosCapacity_le_one]
  have hC2_pos : 0 < C₂.biosCapacity :=
    lt_of_le_of_lt (div_nonneg h1C1_nn hr_pos.le) hcap
  have hC2_nd : C₂.IsNondegenerate := C₂.isNondegenerate_iff_biosCapacity_pos.mpr hC2_pos
  let η' : ℝ := min (η / 2) (1 / 2)
  have hη'_pos : 0 < η' := lt_min (by linarith) (by norm_num)
  have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
  have hη'_lt : η' < η := (min_le_left _ _).trans_lt (by linarith)
  let δ_prob : ℝ := 1 - η'
  have hδ_prob_pos : 0 < δ_prob := by linarith
  let ε' : ℝ := δ_prob * ε
  have hε'_pos : 0 < ε' := mul_pos hδ_prob_pos hε
  let R_hi : ℝ := (1 - C₁.biosCapacity + δ_L) / r_lo +
    (C₂.biosCapacity - (1 - C₁.biosCapacity + δ_L) / r_lo) / 2
  have hgap : 0 < R_hi - (1 - C₁.biosCapacity + δ_L) / r_lo := by
    dsimp [R_hi]; rw [add_sub_cancel_left]; exact half_pos (sub_pos.mpr hcap)
  have hR_hi_lt : R_hi < C₂.partialMutualInfo0 (1 / 2) := by
    rw [← C₂.biosCapacity_eq_partialMutualInfo0_one_half, ← sub_pos]
    calc 0 < (C₂.biosCapacity - (1 - C₁.biosCapacity + δ_L) / r_lo) / 2 :=
          half_pos (sub_pos.mpr hcap)
      _ = C₂.biosCapacity - R_hi := by dsimp [R_hi]; ring
  have hE_tail : 0 < partialErrorExponent C₂ (1 / 2) R_hi :=
    partialErrorExponent_pos C₂ (by norm_num) (by norm_num) hR_hi_lt
  let E_tail := partialErrorExponent C₂ (1 / 2) R_hi
  have hlog_tend : Tendsto (fun T : ℕ ↦ Real.logb 2 (1 + (1 - 2 * ρ) ^ T)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun T : ℕ ↦ (1 - 2 * ρ) ^ T) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 (1 + x)) 0 := by
      simp_rw [Real.logb]
      exact ((Real.continuousAt_log (by norm_num)).comp
        ((continuous_const.add continuous_id).continuousAt)).div_const _
    have hlim : Tendsto (fun x : ℝ ↦ Real.logb 2 (1 + x)) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto
    exact hlim.comp hpow
  obtain ⟨T, hT1, hT_lt⟩ := ((Filter.eventually_ge_atTop 1).and
    (hlog_tend.eventually (gt_mem_nhds hgap))).exists
  have htail_ev : ∀ᶠ k : ℕ in atTop,
      (2 : ℝ) ^ (-(m k : ℝ) * partialErrorExponent C₂ (1 / 2)
        (Real.logb 2 (1 + (1 - 2 * ρ) ^ T) + (k : ℝ) / m k * (1 - C₁.biosCapacity + δ_L))) ≤
      ε' / 3 := by
    have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-(r_lo * E_tail))) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
          (Or.inl ⟨by norm_num, neg_lt_zero.mpr (mul_pos hr_pos hE_tail)⟩))
    filter_upwards [hm, Filter.eventually_ge_atTop 1,
      htend.eventually (gt_mem_nhds (show 0 < ε' / 3 by positivity))] with k hm_k hk1 hk_pow
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hmk_pos : (0 : ℝ) < m k := lt_of_lt_of_le (mul_pos hr_pos hk_pos) hm_k
    have hR_le : Real.logb 2 (1 + (1 - 2 * ρ) ^ T) + (k : ℝ) / m k * (1 - C₁.biosCapacity + δ_L) ≤
        R_hi := by
      have hk_div : (k : ℝ) / m k ≤ 1 / r_lo := by
        rw [div_le_div_iff₀ hmk_pos hr_pos]; linarith
      have hmul := mul_le_mul_of_nonneg_right hk_div h1C1_nn
      rw [one_div_mul_eq_div] at hmul; linarith
    have hE_ge := partialErrorExponent_antitone C₂ (p := 1 / 2) (by norm_num) (by norm_num) hR_le
    have hpow1 : (2 : ℝ) ^ (-(m k : ℝ) * partialErrorExponent C₂ (1 / 2)
          (Real.logb 2 (1 + (1 - 2 * ρ) ^ T) + (k : ℝ) / m k * (1 - C₁.biosCapacity + δ_L))) ≤
        (2 : ℝ) ^ (-(r_lo * (k : ℝ)) * E_tail) :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by nlinarith [hE_ge, hE_tail])
    have hpow2 : (2 : ℝ) ^ (-(r_lo * (k : ℝ)) * E_tail) = ((2 : ℝ) ^ (-(r_lo * E_tail))) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(r_lo * E_tail))) k, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    exact hpow1.trans (hpow2 ▸ hk_pow.le)
  have hlow_ev : ∀ᶠ k : ℕ in atTop,
      ∑ ω ∈ Finset.Ico 1 T, (2 : ℝ) ^ (-(m k : ℝ) * partialErrorExponent C₂
        (paritySuccessProb ρ ω) (Real.logb 2 (Nat.choose k ω : ℝ) / m k)) ≤ ε' / 3 := by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
    have hω_ev : ∀ ω ∈ Finset.Ico 1 T, ∀ᶠ k : ℕ in atTop,
        (2 : ℝ) ^ (-(m k : ℝ) * partialErrorExponent C₂
          (paritySuccessProb ρ ω) (Real.logb 2 (Nat.choose k ω : ℝ) / m k)) ≤
        ε' / (3 * T) := fun ω hω ↦ by
      have hω1 : 1 ≤ ω := (Finset.mem_Ico.mp hω).1
      have hω_pos : (0 : ℝ) < ω := Nat.cast_pos.mpr hω1
      let p_ω := paritySuccessProb ρ ω
      have hp0 : 0 < p_ω := paritySuccessProb_pos hρ0 hρ_half hω1
      have hp_half : p_ω ≤ 1 / 2 := paritySuccessProb_le_half hρ_half ω
      have hI_pos : 0 < C₂.partialMutualInfo0 p_ω := C₂.partialMutualInfo0_pos hC2_nd hp0 hp_half
      let R_ω : ℝ := C₂.partialMutualInfo0 p_ω / 2
      have hE_ω : 0 < partialErrorExponent C₂ p_ω R_ω :=
        partialErrorExponent_pos C₂ hp0.le (hp_half.trans_lt (by norm_num))
          (by dsimp [R_ω]; linarith)
      let E_ω := partialErrorExponent C₂ p_ω R_ω
      have hlo := (Real.isLittleO_logb_id_atTop (b := (2 : ℝ))).bound
        (show 0 < R_ω * r_lo / (ω : ℝ) by positivity)
      have hlo_nat : ∀ᶠ k : ℕ in atTop,
          ‖Real.logb 2 (k : ℝ)‖ ≤ (R_ω * r_lo / (ω : ℝ)) * ‖(k : ℝ)‖ :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlo
      have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-(r_lo * E_ω))) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          ((Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
            (Or.inl ⟨by norm_num, neg_lt_zero.mpr (mul_pos hr_pos hE_ω)⟩))
      filter_upwards [hm, Filter.eventually_ge_atTop (max 2 ω), hlo_nat,
        htend.eventually (gt_mem_nhds (show 0 < ε' / (3 * T) by positivity))]
        with k hm_k hk_max hk_o hk_pow
      have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk_max
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hmk_pos : (0 : ℝ) < m k := lt_of_lt_of_le (mul_pos hr_pos hk_pos) hm_k
      have hR_le : Real.logb 2 (Nat.choose k ω : ℝ) / m k ≤ R_ω := by
        rcases Nat.eq_zero_or_pos (Nat.choose k ω) with hc0 | hc_pos
        · rw [hc0, Nat.cast_zero, Real.logb_zero, zero_div]; positivity
        · have hlog_le : Real.logb 2 (Nat.choose k ω : ℝ) ≤ (ω : ℝ) * Real.logb 2 (k : ℝ) := by
            calc Real.logb 2 (Nat.choose k ω : ℝ) ≤ Real.logb 2 ((k : ℝ) ^ ω) :=
                  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hc_pos)
                    (by exact_mod_cast Nat.choose_le_pow k ω)
              _ = (ω : ℝ) * Real.logb 2 (k : ℝ) := by
                  rw [← Real.rpow_natCast (k : ℝ) ω, Real.logb_rpow_eq_mul_logb_of_pos hk_pos]
          have hk_o' : Real.logb 2 (k : ℝ) ≤ (R_ω * r_lo / (ω : ℝ)) * (k : ℝ) := by
            have h1 := (le_abs_self (Real.logb 2 (k : ℝ))).trans hk_o
            rwa [Real.norm_eq_abs, abs_of_pos hk_pos] at h1
          have hmul : (ω : ℝ) * Real.logb 2 (k : ℝ) ≤ R_ω * (m k : ℝ) := by
            calc (ω : ℝ) * Real.logb 2 (k : ℝ) ≤ (ω : ℝ) * ((R_ω * r_lo / (ω : ℝ)) * (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left hk_o' hω_pos.le
              _ = R_ω * (r_lo * (k : ℝ)) := by field_simp [hω_pos.ne']
              _ ≤ R_ω * (m k : ℝ) := mul_le_mul_of_nonneg_left hm_k (by positivity)
          exact (div_le_iff₀ hmk_pos).mpr (hlog_le.trans hmul)
      have hE_ge := partialErrorExponent_antitone C₂ hp0.le (hp_half.trans (by norm_num)) hR_le
      have hpow1 : (2 : ℝ) ^ (-(m k : ℝ) * partialErrorExponent C₂ (paritySuccessProb ρ ω)
            (Real.logb 2 (Nat.choose k ω : ℝ) / m k)) ≤
          (2 : ℝ) ^ (-(r_lo * (k : ℝ)) * E_ω) :=
        (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by nlinarith [hE_ge, hE_ω])
      have hpow2 : (2 : ℝ) ^ (-(r_lo * (k : ℝ)) * E_ω) = ((2 : ℝ) ^ (-(r_lo * E_ω))) ^ k := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(r_lo * E_ω))) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      exact hpow1.trans (hpow2 ▸ hk_pow.le)
    filter_upwards [(Filter.eventually_all_finset (Finset.Ico 1 T)).mpr hω_ev] with k hk
    calc ∑ ω ∈ Finset.Ico 1 T, (2 : ℝ) ^ (-(m k : ℝ) * partialErrorExponent C₂
            (paritySuccessProb ρ ω) (Real.logb 2 (Nat.choose k ω : ℝ) / m k))
        ≤ ∑ _ω ∈ Finset.Ico 1 T, (ε' / (3 * T)) := Finset.sum_le_sum fun ω hω ↦ hk ω hω
      _ = ((T - 1 : ℕ) : ℝ) * (ε' / (3 * T)) := by simp [Nat.card_Ico]
      _ ≤ (T : ℝ) * (ε' / (3 * T)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le T 1) (by positivity)
      _ = ε' / 3 := by field_simp [hT_pos.ne']
  obtain ⟨N_wlln, hN_wlln⟩ :=
    prob_abs_matrixDensity_sub_le ρ hρ0.le (hρ_half.trans (by norm_num)) hη'_pos
  obtain ⟨k_lcda, hk_lcda⟩ := theorem_for_SBGMC C₁ (show 0 < ε' / 3 by positivity) hδL
  have hwlln_ev : ∀ᶠ k : ℕ in atTop, N_wlln ≤ k * m k := by
    let k_n : ℕ := Nat.ceil ((N_wlln : ℝ) / r_lo) + 1
    filter_upwards [hm, Filter.eventually_ge_atTop (max 1 k_n)] with k hm_k hk_ge
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk_ge
    have hk_kn : k_n ≤ k := le_trans (le_max_right _ _) hk_ge
    have hk_r : (N_wlln : ℝ) / r_lo ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk_kn)
    have hnr : (N_wlln : ℝ) ≤ r_lo * k := by linarith [(div_le_iff₀ hr_pos).mp hk_r]
    have hmul : (N_wlln : ℝ) ≤ (k : ℝ) * (m k : ℝ) := calc
      (N_wlln : ℝ) ≤ 1 * (r_lo * k) := by linarith
      _ ≤ (k : ℝ) * (m k : ℝ) := mul_le_mul (by exact_mod_cast hk1) hm_k (by positivity)
        (Nat.cast_nonneg k)
    exact_mod_cast hmul
  have hall := hm.and ((Filter.eventually_ge_atTop (max 1 k_lcda)).and
    (htail_ev.and (hlow_ev.and hwlln_ev)))
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨hm_k, hk_ge, htail_k, hlow_k, hwlln_k⟩ := hk₀ k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk_ge
  have hk_lc : k_lcda ≤ k := le_trans (le_max_right _ _) hk_ge
  have hm_pos : 1 ≤ m k := by
    have : (0 : ℝ) < m k := lt_of_lt_of_le (mul_pos hr_pos (Nat.cast_pos.mpr hk1)) hm_k
    exact_mod_cast (show (0 : ℕ) < m k by exact_mod_cast this)
  obtain ⟨A, hA_size, hA_miss⟩ := hk_lcda k hk_lc
  have hens := twoStepDecoder_ensemble_fer_le C₁ C₂ A T hρ0.le hρ_half hm_pos hA_size hA_miss
  have havg_bd : ∑ G : Matrix (Fin k) (Fin (m k)) (ZMod 2),
        (bernoulliMatrixPMF k (m k) ρ hρ0.le (hρ_half.trans (by norm_num)) G).toReal *
          frameErrorRate (sysBlockMeasure C₁ C₂ k (m k)) (sysBlockDensity C₁ C₂ G)
            (densityMLDecoder (sysBlockDensity C₁ C₂ G)) ≤ δ_prob * ε :=
    hens.trans (by linarith)
  obtain ⟨G, hG_dens, hG_fer⟩ := exists_le_of_pmf_filtered
    (bernoulliMatrixPMF k (m k) ρ hρ0.le (hρ_half.trans (by norm_num)))
    (P := fun G ↦ |matrixDensity G - ρ| ≤ η')
    (fun G ↦ frameErrorRate_nonneg _ _ (sysBlockDensity_nonneg C₁ C₂ G) _)
    hδ_prob_pos (hN_wlln hwlln_k) havg_bd
  exact ⟨G, hG_dens.trans_lt hη'_lt, hG_fer⟩

/-- **Theorem 2 (`\label{main_theorem}`, Section III-A / IV-D)**:
For any BIOS channel `C`, positive `ρ ≤ 1 / 2`, and `ε, δ, η > 0` with `δ < C.biosCapacity`,
for all sufficiently large `k` and `m = ⌊k (1 - C + δ) / (C - δ)⌋`, there exists a matrix
`G : Matrix (Fin k) (Fin m) (ZMod 2)` with `matrixDensity G ≤ ρ + η`,
`m / k ≤ (1 - C + δ) / (C - δ)`, and MLD frame error rate at most `ε`. -/
theorem main_theorem {Y : Type*} [MeasurableSpace Y] (C : BIOSChannel Y)
    {ρ ε δ η : ℝ} (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hε : 0 < ε) (hδ : 0 < δ) (hδC : δ < C.biosCapacity) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ))
      ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
        matrixDensity G ≤ ρ + η ∧
        (m : ℝ) / k ≤ (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) ∧
        frameErrorRate (C.blockMeasure (Fin (k + m)))
          (fun u y ↦ C.blockDensity (Fin.append u (u ᵥ* G)) y)
          (densityMLDecoder fun u y ↦ C.blockDensity (Fin.append u (u ᵥ* G)) y) ≤ ε := by
  have hC1 : C.biosCapacity ≤ 1 := C.biosCapacity_le_one
  have hC_pos : 0 < C.biosCapacity := lt_trans hδ hδC
  have hCmδ : 0 < C.biosCapacity - δ := sub_pos.mpr hδC
  let δ_L : ℝ := δ / 2
  have hδL : 0 < δ_L := by dsimp [δ_L]; linarith
  let r_lo : ℝ := (1 - C.biosCapacity + 3 * δ / 4) / C.biosCapacity
  have hr_pos : 0 < r_lo := div_pos (by linarith) hC_pos
  have hcap : (1 - C.biosCapacity + δ_L) / r_lo < C.biosCapacity := by
    rw [div_lt_iff₀ hr_pos]; dsimp [δ_L, r_lo]
    rw [mul_div_cancel₀ _ hC_pos.ne']; linarith
  let m : ℕ → ℕ := fun k ↦ Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ))
  have hm_ev : ∀ᶠ k : ℕ in atTop, r_lo * (k : ℝ) ≤ (m k : ℝ) := by
    have hdiff : 0 < (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) - r_lo := by
      have h1 : (1 - C.biosCapacity + 3 * δ / 4) / C.biosCapacity <
          (1 - C.biosCapacity + δ) / C.biosCapacity :=
        div_lt_div_of_pos_right (by linarith) hC_pos
      have h2 : (1 - C.biosCapacity + δ) / C.biosCapacity ≤
          (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) :=
        div_le_div_of_nonneg_left (by linarith) hCmδ (by linarith)
      dsimp [r_lo]; linarith
    let gap := (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) - r_lo
    let k_n : ℕ := Nat.ceil (1 / gap) + 1
    filter_upwards [Filter.eventually_ge_atTop k_n] with k hk
    have hk_gap : 1 / gap ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk)
    have hk_mul : 1 ≤ gap * (k : ℝ) := by
      have h1 := (div_le_iff₀ hdiff).mp hk_gap; linarith
    have hm_gt := Nat.lt_floor_add_one ((k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ))
    have heq : (k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) =
        ((1 - C.biosCapacity + δ) / (C.biosCapacity - δ)) * k := by ring
    dsimp [m, gap] at *; linarith
  obtain ⟨k₀, hk₀⟩ :=
    twoChannel_SBGMC_coding_theorem C C hr_pos hδL hcap hρ0 hρ_half hε hη hm_ev
  refine ⟨max k₀ 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k :=
    Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hk))
  obtain ⟨G, hG_dens, hG_fer⟩ := hk₀ k (le_trans (le_max_left _ _) hk)
  refine ⟨G, by linarith [(abs_lt.mp hG_dens).2], ?_, ?_⟩
  · rw [div_le_iff₀ hk_pos]
    exact (Nat.floor_le
      (div_nonneg (mul_nonneg hk_pos.le (by linarith)) hCmδ.le)).trans_eq (by ring)
  · rw [frameErrorRate_densityMLDecoder_eq_of_equiv (finAddProdMeasurableEquiv Y k (m k))
      (measurePreserving_finAddProdMeasurableEquiv C k (m k)) (Equiv.refl _)
      (fun u ↦ C.measurable_blockDensity (Fin.append u (u ᵥ* G)))
      (fun u ↦ measurable_sysBlockDensity C C G u)
      (fun u ↦ C.integral_blockDensity_eq_one (Fin.append u (u ᵥ* G)))
      (fun u ↦ integral_sysBlockDensity_eq_one C C G u)
      (fun u z ↦ blockDensity_append_eq_sysBlockDensity C G u z)]
    exact hG_fer

/-- `sysBlockMeasure` / `sysBlockDensity` formulation of Theorem 2. -/
theorem main_theorem_fromCols {Y : Type*} [MeasurableSpace Y] (C : BIOSChannel Y)
    {ρ ε δ η : ℝ} (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hε : 0 < ε) (hδ : 0 < δ) (hδC : δ < C.biosCapacity) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ))
      ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
        matrixDensity G ≤ ρ + η ∧
        (m : ℝ) / k ≤ (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) ∧
        frameErrorRate (sysBlockMeasure C C k m) (sysBlockDensity C C G)
          (densityMLDecoder (sysBlockDensity C C G)) ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := main_theorem C hρ0 hρ_half hε hδ hδC hη
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨G, hG_dens, hm_le, hfer⟩ := hk₀ k hk
  refine ⟨G, hG_dens, hm_le, ?_⟩
  rw [← frameErrorRate_densityMLDecoder_eq_of_equiv (finAddProdMeasurableEquiv Y k _)
    (measurePreserving_finAddProdMeasurableEquiv C k _) (Equiv.refl _)
    (fun u ↦ C.measurable_blockDensity (Fin.append u (u ᵥ* G)))
    (fun u ↦ measurable_sysBlockDensity C C G u)
    (fun u ↦ C.integral_blockDensity_eq_one (Fin.append u (u ᵥ* G)))
    (fun u ↦ integral_sysBlockDensity_eq_one C C G u)
    (fun u z ↦ blockDensity_append_eq_sysBlockDensity C G u z)]
  exact hfer

end TwoChannelCodingTheorem
end Papers.arxiv_2504_13731
end
