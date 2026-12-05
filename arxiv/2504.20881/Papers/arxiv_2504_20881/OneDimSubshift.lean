module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.OneDimSubshiftTiling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2504_20881.Folklore
import Papers.arxiv_2504_20881.TilingEntropy

/-!
# Freezing Phase Transitions for General One-Sided Subshifts

This module proves Theorem 5.3 (`thm_super_pins`) and Corollary 5.5 (`cor_Thue_Morse`) of
Chazottes--Kucherenko--Quas (`arXiv:2504.20881`), together with a concrete non-vacuity witness
jointly inhabiting all hypotheses of both results on a non-degenerate proper subshift.

## Source correspondence

* Section 5.2, Theorem 5.3 (`thm:super-pins`) of `arXiv:2504.20881`: `thm_super_pins`.
* Section 5.2, Corollary 5.5 (`cor:Thue-Morse`) of `arXiv:2504.20881`: `cor_Thue_Morse`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Superpin Entropy-Potential Bound and Theorem 5.3 (`thm:super-pins`) -/

section SuperPinTheorem

variable {A : Type*}

/-- Upper bound `superpinPatternBound X0p i ≤ |A| ^ (i + 2)` for summability. -/
private lemma superpinPatternBound_le_card_pow [Fintype A] [TopologicalSpace A]
    (X0p : Subshift A ℕ) (i : ℕ) :
    superpinPatternBound X0p i ≤ Fintype.card A ^ (i + 2) := by
  let j := i + 1
  let K : Finset ℕ := (Finset.Ico 1 (Nat.log 2 j + 1)).filter fun k ↦ j.testBit k = true
  have hsum_le : ∑ k ∈ K, 2 ^ k ≤ j := by
    have hsub : K ⊆ (Finset.range (Nat.log 2 j + 1)).filter fun k ↦ j.testBit k = true := by
      intro k hk
      have hfk := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hfk.1).2, hfk.2⟩
    calc ∑ k ∈ K, 2 ^ k
        ≤ ∑ k ∈ (Finset.range (Nat.log 2 j + 1)).filter (fun k ↦ j.testBit k = true), 2 ^ k :=
          Finset.sum_le_sum_of_subset hsub
      _ = j := sum_two_pow_testBit_eq j
  have hcard_pos : 1 ≤ Fintype.card A ∨ Fintype.card A = 0 := by omega
  rcases hcard_pos with h1 | h0
  · rw [superpinPatternBound_def]
    calc Fintype.card A * ∏ k ∈ K, oneSidedLanguageCard X0p (2 ^ k)
        ≤ Fintype.card A * ∏ k ∈ K, Fintype.card A ^ (2 ^ k) :=
          Nat.mul_le_mul_left _ (Finset.prod_le_prod fun k _ ↦
            oneSidedLanguageCard_le_card_pow X0p (2 ^ k))
      _ = Fintype.card A * Fintype.card A ^ (∑ k ∈ K, 2 ^ k) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ Fintype.card A * Fintype.card A ^ j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 hsum_le)
      _ = Fintype.card A ^ (i + 2) := by simp [j, pow_succ']
  · rw [superpinPatternBound_def, h0, zero_mul]
    exact Nat.zero_le _

/-- Sharp logarithmic upper bound on `superpinPatternBound X0p i` in terms of `oneSidedKappa`
and `oneSidedTopEntropy`. -/
private lemma log_superpinPatternBound_le [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) (i : ℕ) :
    Real.log (superpinPatternBound X0p i) ≤
      Real.log (Fintype.card A) +
        (∑ k ∈ Finset.range (Nat.log 2 (i + 1) + 1), (2 ^ k : ℝ) * oneSidedKappa X0p k) +
        ((i + 1 : ℕ) : ℝ) * oneSidedTopEntropy X0p := by
  let j := i + 1
  let K : Finset ℕ := (Finset.Ico 1 (Nat.log 2 j + 1)).filter fun k ↦ j.testBit k = true
  have hsub_all : K ⊆ (Finset.range (Nat.log 2 j + 1)).filter fun k ↦ j.testBit k = true := by
    intro k hk
    have hfk := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hfk.1).2, hfk.2⟩
  have hsub_rng : K ⊆ Finset.range (Nat.log 2 j + 1) :=
    hsub_all.trans (Finset.filter_subset _ _)
  have hcard_ne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL_ne : ∀ k ∈ K, (oneSidedLanguageCard X0p (2 ^ k) : ℝ) ≠ 0 := fun k _ ↦
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (one_le_oneSidedLanguageCard hX₀ (2 ^ k)))
  have hprod_ne : (∏ k ∈ K, (oneSidedLanguageCard X0p (2 ^ k) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hL_ne
  have hlog_eq : Real.log (superpinPatternBound X0p i) =
      Real.log (Fintype.card A) +
        ∑ k ∈ K, Real.log (oneSidedLanguageCard X0p (2 ^ k)) := by
    rw [superpinPatternBound_def, Nat.cast_mul, Nat.cast_prod, Real.log_mul hcard_ne hprod_ne,
      Real.log_prod hL_ne]
  have hterm : ∀ k ∈ K, Real.log (oneSidedLanguageCard X0p (2 ^ k)) =
      (2 ^ k : ℝ) * oneSidedKappa X0p k + (2 ^ k : ℝ) * oneSidedTopEntropy X0p := fun k _ ↦ by
    have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
    rw [oneSidedKappa_def]
    field_simp [h2k]
    ring
  have hsum_K : ∑ k ∈ K, Real.log (oneSidedLanguageCard X0p (2 ^ k)) =
      (∑ k ∈ K, (2 ^ k : ℝ) * oneSidedKappa X0p k) +
        (∑ k ∈ K, (2 ^ k : ℝ)) * oneSidedTopEntropy X0p := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hκ_le : ∑ k ∈ K, (2 ^ k : ℝ) * oneSidedKappa X0p k ≤
      ∑ k ∈ Finset.range (Nat.log 2 j + 1), (2 ^ k : ℝ) * oneSidedKappa X0p k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun k _ _ ↦
      mul_nonneg (by positivity) (oneSidedKappa_nonneg hX₀ k)
  have h2k_le : ∑ k ∈ K, (2 ^ k : ℝ) ≤ (j : ℝ) := by
    have hnat : ∑ k ∈ K, 2 ^ k ≤ j :=
      (Finset.sum_le_sum_of_subset hsub_all).trans_eq (sum_two_pow_testBit_eq j)
    exact_mod_cast hnat
  have htop_nn : 0 ≤ oneSidedTopEntropy X0p := by
    rw [← zdTopEntropy_twoSidedOfOneSidedSubshift hX₀]
    obtain ⟨μ₀, hμ₀⟩ := zdMME_nonempty (twoSidedOfOneSidedSubshift_nonempty hX₀)
    rw [← (mem_zdMME_iff.mp hμ₀).2]
    exact zdMeasureEntropy_nonneg (μ₀ : Measure ((Fin 1 → ℤ) → A))
  have htop_le : (∑ k ∈ K, (2 ^ k : ℝ)) * oneSidedTopEntropy X0p ≤
      (j : ℝ) * oneSidedTopEntropy X0p :=
    mul_le_mul_of_nonneg_right h2k_le htop_nn
  rw [hlog_eq, hsum_K]
  linarith

/-- Key strict entropy-plus-potential inequality for every shift-invariant measure `μ` giving
measure `0` to `X₀ = twoSidedOfOneSidedSubshift X0p`, proved via the superpin tiling on the
lifted pin-sequence system `PinSpace X0p`. -/
private lemma strict_entropy_add_potential_lt_of_measure_zero_superpin
    [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    (hX₀ : X0p.carrier.Nonempty)
    {a : ℕ → ℝ} (hanti : Antitone a) (htend : Tendsto a atTop (𝓝 0))
    (hge : ∀ j : ℕ, 1 ≤ j →
      (2 * Real.log j) / (j : ℝ) +
        (1 / (j : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 j + 1),
          (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / (j : ℝ) ≤ a (3 * j)) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ μ ∈ zdInvariantProb A 1,
        (μ : Measure ((Fin 1 → ℤ) → A)) (twoSidedOfOneSidedSubshift X0p).carrier = 0 →
        zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) +
          β₀ * ∫ x, oneSidedPotentialOfSeq X0p a (oneSidedProj x)
            ∂(μ : Measure ((Fin 1 → ℤ) → A)) <
          zdTopEntropy (twoSidedOfOneSidedSubshift X0p) := by
  let X₀ := twoSidedOfOneSidedSubshift X0p
  let φp : (ℕ → A) → ℝ := oneSidedPotentialOfSeq X0p a
  let φ : ((Fin 1 → ℤ) → A) → ℝ := fun x ↦ φp (oneSidedProj x)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    have h1 := hge (n + 1) (Nat.succ_pos n)
    have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
    have hκ_nn : 0 ≤ ∑ i ∈ Finset.range (Nat.log 2 (n + 1) + 1),
        (2 ^ i : ℝ) * oneSidedKappa X0p i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (oneSidedKappa_nonneg hX₀ i)
    have hpos : (0 : ℝ) ≤ (2 * Real.log ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) +
        (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 (n + 1) + 1),
          (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    exact le_trans hpos (h1.trans (hanti (by omega : n ≤ 3 * (n + 1))))
  have hφp_cont : Continuous φp := continuous_oneSidedPotentialOfSeq hanti ha_nonneg htend
  have hφ_cont : Continuous φ := hφp_cont.comp continuous_oneSidedProj
  have htop_eq : zdTopEntropy X₀ = oneSidedTopEntropy X0p :=
    zdTopEntropy_twoSidedOfOneSidedSubshift hX₀
  let β₀ : ℝ := max 1 (Real.log (Fintype.card A) + 1)
  have hβ₀_ge1 : 1 ≤ β₀ := le_max_left _ _
  have hβ₀_geA : Real.log (Fintype.card A) + 1 ≤ β₀ := le_max_right _ _
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le zero_lt_one hβ₀_ge1
  refine ⟨β₀, hβ₀_pos, fun μ hμ_inv hμ_zero ↦ ?_⟩
  obtain ⟨ρ, hρ_mem, hρ_fst, hρ_pin⟩ := exists_pinSpace_invariant_lift hμ_inv hμ_zero
  have hρ_inv : IsZdShiftInvariant (ρ : Measure ((Fin 1 → ℤ) → A × Bool)) :=
    mem_zdInvariantProb_iff.mp hρ_mem
  have hρ_mp : IsFamilyMeasurePreserving (shift (A := A × Bool))
      (ρ : Measure ((Fin 1 → ℤ) → A × Bool)) := isZdShiftInvariant_iff.mp hρ_inv
  let mρ : Measure ((Fin 1 → ℤ) → A × Bool) := (ρ : Measure _)
  let E := SuperpinTile X0p
  let M := superpinPatternBound X0p
  have hT_zero : ∀ p : (Fin 1 → ℤ) → A × Bool, shift (0 : Fin 1 → ℤ) p = p := shift_zero
  have hT_add : ∀ u v (p : (Fin 1 → ℤ) → A × Bool), shift (u + v) p = shift u (shift v p) :=
    fun u v p ↦ funext fun w ↦ by simp only [shift_apply]; congr 1; abel
  have hE_meas : ∀ i : ℕ, MeasurableSet (E i) := measurableSet_superpinTile X0p
  have htile_disj := superpinTile_disjoint X0p
  have htile_cover : mρ (⋃ i : ℕ, ⋃ v ∈ ergBox 1 (i + 1), shift (-v) ⁻¹' E i)ᶜ = 0 :=
    superpinTile_ae_cover hρ_inv hρ_pin (by rw [hρ_fst]; exact hμ_zero)
  have hM_pos : ∀ i : ℕ, 1 ≤ M i := fun i ↦ one_le_superpinPatternBound hX₀ i
  have hpat : ∀ i : ℕ, ∃ W : Finset (ergBox 1 (i + 1) → A),
      W.card ≤ M i ∧ ∀ᵐ p ∂(mρ.restrict (E i)),
        (fun w : ergBox 1 (i + 1) ↦ pinFst p w.1) ∈ W := fun i ↦ by
    obtain ⟨W, hWcard, hWmem⟩ := superpinTile_exists_pattern_finset X0p i
    exact ⟨W, hWcard, (ae_restrict_iff' (hE_meas i)).mpr (Filter.Eventually.of_forall hWmem)⟩
  -- Kac identity and Shannon-tail strict bound
  obtain ⟨hc_pos, hKac, hc_sum, hp_sum⟩ :=
    tiling_kac_identity hT_zero hρ_mp hE_meas (fun i ↦ Nat.succ_pos i) htile_disj htile_cover
  set c : ℝ := mρ.real (⋃ i, E i)
  let p : ℕ → ℝ := fun i ↦ mρ.real (E i) / c
  let q : ℕ → ℝ := fun j ↦ match j with | 0 => 0 | i + 1 => p i
  have hKac1 : HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * mρ.real (E i)) 1 := by
    simpa only [pow_one] using hKac
  have hq_nonneg : ∀ j, 0 ≤ q j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ i => exact div_nonneg measureReal_nonneg hc_pos.le
  have hq_sum : HasSum q 1 := (hasSum_nat_add_iff' 1).mp (by
    simpa only [Finset.sum_range_one, q, sub_zero] using hp_sum)
  have hlog_sum : Summable fun j : ℕ ↦ q j * Real.log j := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (div_nonneg measureReal_nonneg hc_pos.le)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos i)))
      (fun i ↦ ?_) (hKac1.summable.div_const c)
    have hlog_le : Real.log ((i + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((i + 1 : ℕ) : ℝ) by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (div_nonneg (measureReal_nonneg (μ := mρ) (s := E i)) hc_pos.le)
    calc q (i + 1) * Real.log ((i + 1 : ℕ) : ℝ)
        = (mρ.real (E i) / c) * Real.log ((i + 1 : ℕ) : ℝ) := rfl
      _ ≤ (mρ.real (E i) / c) * ((i + 1 : ℕ) : ℝ) := hmul
      _ = ((i + 1 : ℕ) : ℝ) * mρ.real (E i) / c := by ring
  obtain ⟨hq_nml_sum, hq_nml_lt⟩ := tsum_negMulLog_lt_one_add rfl hq_nonneg hq_sum hlog_sum
  have hp_nml_sum : Summable fun i ↦ Real.negMulLog (p i) :=
    (summable_nat_add_iff 1).mpr hq_nml_sum
  have hE_nml_sum : Summable fun i ↦ Real.negMulLog (mρ.real (E i)) :=
    (summable_negMulLog_div_iff hc_pos.ne' hc_sum).mp hp_nml_sum
  have hM_log_sum : Summable fun i ↦ mρ.real (E i) * Real.log (M i) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg measureReal_nonneg
        (Real.log_nonneg (by exact_mod_cast hM_pos i)))
      (fun i ↦ ?_) (hKac1.summable.mul_left (2 * Real.log (Fintype.card A)))
    have hM_le : (M i : ℝ) ≤ (Fintype.card A : ℝ) ^ (i + 2) := by
      exact_mod_cast superpinPatternBound_le_card_pow X0p i
    have hlogM : Real.log (M i) ≤ 2 * Real.log (Fintype.card A) * ((i + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (hM_pos i)) hM_le
      rw [Real.log_pow] at h1
      have h2 : ((i + 2 : ℕ) : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i + 2 ≤ 2 * (i + 1))
      have hlogA : 0 ≤ Real.log (Fintype.card A) :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
      nlinarith
    calc mρ.real (E i) * Real.log (M i)
        ≤ mρ.real (E i) * (2 * Real.log (Fintype.card A) * ((i + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogM measureReal_nonneg
      _ = 2 * Real.log (Fintype.card A) * (((i + 1 : ℕ) : ℝ) * mρ.real (E i)) := by ring
  obtain ⟨_, _, _, hent_le⟩ := zdMeasureEntropy_le_tiling_bound hT_zero hT_add hρ_mp
    measurable_pinFst pinFst_shift hE_meas (fun i ↦ Nat.succ_pos i) htile_disj htile_cover
    hM_pos hpat hE_nml_sum hM_log_sum
  rw [hρ_fst] at hent_le
  -- Decompose `∫ x, φ x ∂μ = ∫ p, φ (pinFst p) ∂mρ` over the superpin tiling
  let ψρ : ((Fin 1 → ℤ) → A × Bool) → ℝ := fun z ↦ φ (pinFst z)
  have hψρ_cont : Continuous ψρ := hφ_cont.comp continuous_pinFst
  have hψρ_int : Integrable ψρ mρ :=
    hψρ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_eq_lift : ∫ x, φ x ∂(μ : Measure _) = ∫ z, ψρ z ∂mρ := by
    rw [← hρ_fst,
      integral_map measurable_pinFst.aemeasurable hφ_cont.measurable.aestronglyMeasurable]
  let B_tile : ℕ → Set ((Fin 1 → ℤ) → A × Bool) := fun i ↦
    ⋃ v ∈ ergBox 1 (i + 1), shift (-v) ⁻¹' E i
  have hB_meas : ∀ i, MeasurableSet (B_tile i) := fun i ↦
    Finset.measurableSet_biUnion _ fun v _ ↦ (measurable_zdShift (-v)) (hE_meas i)
  have hB_disj : Pairwise (Disjoint on B_tile) := fun i₁ i₂ hne ↦
    Set.disjoint_iUnion_left.mpr fun v₁ ↦ Set.disjoint_iUnion_left.mpr fun hv₁ ↦
      Set.disjoint_iUnion_right.mpr fun v₂ ↦ Set.disjoint_iUnion_right.mpr fun hv₂ ↦
        htile_disj i₁ i₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ fun h ↦ hne (congrArg Prod.fst h)
  have hB_int : ∀ i : ℕ, ∫ z in B_tile i, ψρ z ∂mρ =
      ∫ z in E i, (∑ r ∈ Finset.range (i + 1), ψρ (shift (natToInt1 r) z)) ∂mρ := fun i ↦ by
    have hfin_disj : Set.PairwiseDisjoint (ergBox 1 (i + 1) : Set (Fin 1 → ℤ))
        (fun v ↦ shift (-v) ⁻¹' E i) := fun v₁ hv₁ v₂ hv₂ hne ↦
      htile_disj i i ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ fun h ↦ hne (congrArg Prod.snd h)
    have hsum_int : ∀ r ∈ Finset.range (i + 1),
        IntegrableOn (fun z ↦ ψρ (shift (natToInt1 r) z)) (E i) mρ := fun r _ ↦
      (integrable_of_continuous_zd (hψρ_cont.comp (continuous_zdShift (natToInt1 r)))
        mρ).integrableOn
    rw [integral_biUnion_finset (ergBox 1 (i + 1)) (fun v _ ↦ (measurable_zdShift (-v)) (hE_meas i))
      hfin_disj (fun _ _ ↦ hψρ_int.integrableOn),
      integral_finsetSum (Finset.range (i + 1)) hsum_int]
    refine Finset.sum_bij (fun v _ ↦ (v 0).toNat)
      (fun v hv ↦ Finset.mem_range.mpr (by have := (mem_ergBox.mp hv) 0; omega))
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        have h1 := (mem_ergBox.mp hv₁) 0; have h2 := (mem_ergBox.mp hv₂) 0
        ext u; fin_cases u; dsimp; omega)
      (fun r hr ↦ ⟨natToInt1 r, mem_ergBox.mpr fun u ↦ by
          fin_cases u; simp only [natToInt1_apply]
          exact ⟨Int.natCast_nonneg r, by exact_mod_cast Finset.mem_range.mp hr⟩,
        by simp [natToInt1_apply]⟩)
      (fun v hv ↦ ?_)
    have hv_eq : natToInt1 (v 0).toNat = v := by
      have := (mem_ergBox.mp hv) 0; ext u; fin_cases u; simp [natToInt1_apply]; omega
    rw [hv_eq]
    let e : ((Fin 1 → ℤ) → A × Bool) ≃ᵐ ((Fin 1 → ℤ) → A × Bool) :=
      { toFun := shift (-v)
        invFun := shift v
        left_inv := fun z ↦ by rw [← hT_add, add_neg_cancel, hT_zero]
        right_inv := fun z ↦ by rw [← hT_add, neg_add_cancel, hT_zero]
        measurable_toFun := measurable_zdShift (-v)
        measurable_invFun := measurable_zdShift v }
    have hmp : MeasurePreserving e mρ mρ := hρ_mp (-v)
    have hpre := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun y ↦ ψρ (shift v y)) (E i)
    simpa [e, ← hT_add, add_neg_cancel, hT_zero] using hpre
  have hint_decomp : ∫ z, ψρ z ∂mρ =
      ∑' i : ℕ, ∫ z in E i, (∑ r ∈ Finset.range (i + 1), ψρ (shift (natToInt1 r) z)) ∂mρ := by
    have hcov : ∫ z, ψρ z ∂mρ = ∫ z in ⋃ i : ℕ, B_tile i, ψρ z ∂mρ := by
      rw [← setIntegral_univ, ← Measure.restrict_congr_set (ae_eq_univ.mpr htile_cover)]
    rw [hcov, integral_iUnion hB_meas hB_disj hψρ_int.integrableOn]
    exact tsum_congr hB_int
  -- Pointwise and integrated potential bound on `E i`
  have htile_pot : ∀ i : ℕ, ∀ z ∈ E i,
      ∑ r ∈ Finset.range (i + 1), ψρ (shift (natToInt1 r) z) ≤
        -(((i + 1 : ℕ) : ℝ) * a (3 * (i + 1))) := fun i z hz ↦ by
    have hsum_le : ∑ r ∈ Finset.range (i + 1), ψρ (shift (natToInt1 r) z) ≤
        ∑ _r ∈ Finset.range (i + 1), (-a (3 * (i + 1))) :=
      Finset.sum_le_sum fun r hr ↦ by
        have hstep := superpinTile_potential_le hanti hz (Finset.mem_range.mp hr)
        have hr_eq : intToInt1 (r : ℤ) = natToInt1 r := by
          ext u; fin_cases u; simp [intToInt1_apply, natToInt1_apply]
        rw [hr_eq] at hstep
        simpa only [ψρ, φ, φp, pinFst_shift] using hstep
    simpa [Finset.sum_const, nsmul_eq_mul, mul_neg] using hsum_le
  have hpot_int_le : ∀ i : ℕ,
      ∫ z in E i, (∑ r ∈ Finset.range (i + 1), ψρ (shift (natToInt1 r) z)) ∂mρ ≤
        -(mρ.real (E i) * (((i + 1 : ℕ) : ℝ) * a (3 * (i + 1)))) := fun i ↦ by
    calc ∫ z in E i, (∑ r ∈ Finset.range (i + 1), ψρ (shift (natToInt1 r) z)) ∂mρ
        ≤ ∫ _z in E i, (-(((i + 1 : ℕ) : ℝ) * a (3 * (i + 1)))) ∂mρ :=
          setIntegral_mono_on
            (integrable_finsetSum _ fun r _ ↦
              (integrable_of_continuous_zd (hψρ_cont.comp (continuous_zdShift (natToInt1 r)))
                mρ).integrableOn)
            (integrableOn_const (measure_ne_top _ _)) (hE_meas i) (htile_pot i)
      _ = -(mρ.real (E i) * (((i + 1 : ℕ) : ℝ) * a (3 * (i + 1)))) := by
          rw [setIntegral_const, smul_eq_mul, mul_neg]
  have ha_tile_sum : Summable fun i : ℕ ↦
      mρ.real (E i) * (((i + 1 : ℕ) : ℝ) * a (3 * (i + 1))) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha_nonneg _)))
      (fun i ↦ ?_) (hKac1.summable.mul_left (a 0))
    have ha_le : a (3 * (i + 1)) ≤ a 0 := hanti (Nat.zero_le _)
    calc mρ.real (E i) * (((i + 1 : ℕ) : ℝ) * a (3 * (i + 1)))
        ≤ mρ.real (E i) * (((i + 1 : ℕ) : ℝ) * a 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg _))
            measureReal_nonneg
      _ = a 0 * (((i + 1 : ℕ) : ℝ) * mρ.real (E i)) := by ring
  have hpot_summable : Summable fun i : ℕ ↦
      ∫ z in E i, (∑ r ∈ Finset.range (i + 1), ψρ (shift (natToInt1 r) z)) ∂mρ := by
    have h1 : HasSum (fun i : ℕ ↦ ∫ z in B_tile i, ψρ z ∂mρ) (∫ z in ⋃ i, B_tile i, ψρ z ∂mρ) :=
      hasSum_integral_iUnion hB_meas hB_disj hψρ_int.integrableOn
    exact h1.summable.congr hB_int
  have hint_ub : ∫ x, φ x ∂(μ : Measure _) ≤
      - ∑' i : ℕ, mρ.real (E i) * (((i + 1 : ℕ) : ℝ) * a (3 * (i + 1))) := by
    rw [hint_eq_lift, hint_decomp, ← tsum_neg]
    exact hpot_summable.tsum_le_tsum hpot_int_le ha_tile_sum.neg
  -- Combine strict Shannon-tail bound, pattern bound, and potential bound term-by-term
  have htsum_q_eq : ∑' i : ℕ, Real.negMulLog (p i) = ∑' j : ℕ, Real.negMulLog (q j) := by
    rw [← hq_nml_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp [q]
  have h2log_sum : Summable fun j : ℕ ↦ 2 * q j * Real.log j :=
    (hlog_sum.mul_left 2).congr fun j ↦ by ring
  have htsum_log_eq : c * ∑' j : ℕ, 2 * q j * Real.log j =
      ∑' i : ℕ, 2 * mρ.real (E i) * Real.log ((i + 1 : ℕ) : ℝ) := by
    rw [← h2log_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [q, mul_zero, zero_mul, zero_add, ← tsum_mul_left]
    congr 1; ext i; simp only [p]; field_simp [hc_pos.ne']
  have hlog_E_sum : Summable fun i : ℕ ↦ 2 * mρ.real (E i) * Real.log ((i + 1 : ℕ) : ℝ) := by
    have h1 : Summable fun i : ℕ ↦ 2 * q (i + 1) * Real.log ((i + 1 : ℕ) : ℝ) :=
      (summable_nat_add_iff 1).mpr h2log_sum
    exact (h1.mul_left c).congr fun i ↦ by simp only [q, p]; field_simp [hc_pos.ne']
  have hent_lt : zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) <
      c + (∑' i : ℕ, 2 * mρ.real (E i) * Real.log ((i + 1 : ℕ) : ℝ)) +
        ∑' i : ℕ, mρ.real (E i) * Real.log (M i) := by
    have h1 := mul_lt_mul_of_pos_left hq_nml_lt hc_pos
    rw [mul_add, mul_one, htsum_log_eq, ← htsum_q_eq] at h1
    linarith
  have hterm_le : ∀ i : ℕ,
      mρ.real (E i) + 2 * mρ.real (E i) * Real.log ((i + 1 : ℕ) : ℝ) +
        mρ.real (E i) * Real.log (M i) -
        β₀ * (mρ.real (E i) * (((i + 1 : ℕ) : ℝ) * a (3 * (i + 1)))) ≤
      ((i + 1 : ℕ) : ℝ) * mρ.real (E i) * oneSidedTopEntropy X0p := fun i ↦ by
    set j : ℕ := i + 1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos i)
    set Sκ : ℝ := ∑ k ∈ Finset.range (Nat.log 2 j + 1), (2 ^ k : ℝ) * oneSidedKappa X0p k
    have hSκ_nn : 0 ≤ Sκ :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (oneSidedKappa_nonneg hX₀ k)
    have hge_j : 2 * Real.log (j : ℝ) + Sκ + 1 ≤ (j : ℝ) * a (3 * j) := by
      have h1 := mul_le_mul_of_nonneg_left (hge j (Nat.succ_pos i)) hj_pos.le
      have hsimp : (j : ℝ) * ((2 * Real.log (j : ℝ)) / (j : ℝ) + (1 / (j : ℝ)) * Sκ + 1 / (j : ℝ)) =
          2 * Real.log (j : ℝ) + Sκ + 1 := by field_simp [hj_pos.ne']
      linarith
    have hlogM := log_superpinPatternBound_le hX₀ i
    have hbracket : 1 + 2 * Real.log (j : ℝ) + Real.log (M i) -
        β₀ * ((j : ℝ) * a (3 * j)) ≤ (j : ℝ) * oneSidedTopEntropy X0p := by
      have hβ_low : 1 + 2 * Real.log (j : ℝ) + Real.log (Fintype.card A) + Sκ ≤
          β₀ * (2 * Real.log (j : ℝ) + Sκ + 1) := by nlinarith
      have hβ_a : β₀ * (2 * Real.log (j : ℝ) + Sκ + 1) ≤ β₀ * ((j : ℝ) * a (3 * j)) :=
        mul_le_mul_of_nonneg_left hge_j hβ₀_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbracket (measureReal_nonneg (μ := mρ) (s := E i))
    linarith
  have hsum_lhs := ((hc_sum.summable.add hlog_E_sum).add hM_log_sum).sub (ha_tile_sum.mul_left β₀)
  have hsum_rhs : Summable fun i : ℕ ↦
      ((i + 1 : ℕ) : ℝ) * mρ.real (E i) * oneSidedTopEntropy X0p :=
    hKac1.summable.mul_right (oneSidedTopEntropy X0p)
  have htsum_le := hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
  rw [((hc_sum.summable.add hlog_E_sum).add hM_log_sum).tsum_sub (ha_tile_sum.mul_left β₀),
    (hc_sum.summable.add hlog_E_sum).tsum_add hM_log_sum,
    hc_sum.summable.tsum_add hlog_E_sum, hc_sum.tsum_eq, tsum_mul_left, tsum_mul_right,
    hKac1.tsum_eq, one_mul] at htsum_le
  have hint_scaled := mul_le_mul_of_nonneg_left hint_ub hβ₀_pos.le
  rw [htop_eq]
  linarith

/-- **Theorem 5.3 (`thm:super-pins`)**: Let `X0p ⊆ A^ℕ` be a nonempty proper one-sided subshift
and let `a : ℕ → ℝ` be an antitone sequence tending to `0` such that for every `j ≥ 1`,
`(2 * log j) / j + (1 / j) * ∑_{i ≤ ⌊log₂ j⌋} 2^i * κ_i + 1 / j ≤ a (3 * j)`, where
`κ_i = oneSidedKappa X0p i`. Then `φp := oneSidedPotentialOfSeq X0p a` exhibits a freezing phase
transition at some `βc > 0` with `oneSidedZTA φp = oneSidedMME X0p`. -/
theorem thm_super_pins [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    (hX₀ : X0p.carrier.Nonempty) (hproper : X0p.carrier ≠ Set.univ)
    {a : ℕ → ℝ} (hanti : Antitone a) (htend : Tendsto a atTop (𝓝 0))
    (hge : ∀ j : ℕ, 1 ≤ j →
      (2 * Real.log j) / (j : ℝ) +
        (1 / (j : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 j + 1),
          (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / (j : ℝ) ≤ a (3 * j)) :
    let φp := oneSidedPotentialOfSeq X0p a
    ∃ βc : ℝ, 0 < βc ∧
      HasFreezingPhaseTransitionOneSided φp βc ∧
      oneSidedZTA φp = oneSidedMME X0p := by
  intro φp
  let X₀ := twoSidedOfOneSidedSubshift X0p
  let φ : ((Fin 1 → ℤ) → A) → ℝ := fun x ↦ φp (oneSidedProj x)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    have h1 := hge (n + 1) (Nat.succ_pos n)
    have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
    have hκ_nn : 0 ≤ ∑ i ∈ Finset.range (Nat.log 2 (n + 1) + 1),
        (2 ^ i : ℝ) * oneSidedKappa X0p i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (oneSidedKappa_nonneg hX₀ i)
    have hpos : (0 : ℝ) ≤ (2 * Real.log ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) +
        (1 / ((n + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 (n + 1) + 1),
          (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    exact le_trans hpos (h1.trans (hanti (by omega : n ≤ 3 * (n + 1))))
  have hφp_cont : Continuous φp := continuous_oneSidedPotentialOfSeq hanti ha_nonneg htend
  have hφ_cont : Continuous φ := hφp_cont.comp continuous_oneSidedProj
  have hX₀_2 : X₀.carrier.Nonempty := twoSidedOfOneSidedSubshift_nonempty hX₀
  obtain ⟨β₀, hβ₀_pos, hstrict0⟩ :=
    strict_entropy_add_potential_lt_of_measure_zero_superpin hX₀ hanti htend hge
  -- Extend strict inequality to all invariant measures `μ` with `μ X₀ᶜ ≠ 0` by convex splitting
  have hstrict_all : ∀ μ ∈ zdInvariantProb A 1,
      (μ : Measure ((Fin 1 → ℤ) → A)) X₀.carrierᶜ ≠ 0 →
      zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) +
        β₀ * ∫ x, φ x ∂(μ : Measure ((Fin 1 → ℤ) → A)) < zdTopEntropy X₀ := by
    intro μ hμ_inv hcompl_ne
    by_cases hX0_zero : (μ : Measure ((Fin 1 → ℤ) → A)) X₀.carrier = 0
    · exact hstrict0 μ hμ_inv hX0_zero
    · have hmeas_X0 : MeasurableSet X₀.carrier := X₀.isClosed.measurableSet
      let t : ℝ := ((μ : Measure _) X₀.carrier).toReal
      have ht_pos : 0 < t := ENNReal.toReal_pos hX0_zero (measure_ne_top _ _)
      have hsum_e : (μ : Measure _) X₀.carrier + (μ : Measure _) X₀.carrierᶜ = 1 := by
        rw [measure_add_measure_compl hmeas_X0, measure_univ]
      have hsum_r : t + ((μ : Measure _) X₀.carrierᶜ).toReal = 1 := by
        have := congrArg ENNReal.toReal hsum_e
        rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.toReal_one] at this
      have hs_pos : 0 < 1 - t := by
        have : 0 < ((μ : Measure _) X₀.carrierᶜ).toReal :=
          ENNReal.toReal_pos hcompl_ne (measure_ne_top _ _)
        linarith
      have ht_coe : ENNReal.ofReal t = (μ : Measure _) X₀.carrier :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)
      have hs_coe : ENNReal.ofReal (1 - t) = (μ : Measure _) X₀.carrierᶜ := by
        rw [show 1 - t = ((μ : Measure _) X₀.carrierᶜ).toReal by linarith]
        exact ENNReal.ofReal_toReal (measure_ne_top _ _)
      let m₁ : Measure ((Fin 1 → ℤ) → A) :=
        (ENNReal.ofReal t)⁻¹ • (μ : Measure _).restrict X₀.carrier
      let m₂ : Measure ((Fin 1 → ℤ) → A) :=
        (ENNReal.ofReal (1 - t))⁻¹ • (μ : Measure _).restrict X₀.carrierᶜ
      have hm₁_prob : IsProbabilityMeasure m₁ := ⟨by
        simp only [m₁, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← ht_coe]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top⟩
      have hm₂_prob : IsProbabilityMeasure m₂ := ⟨by
        simp only [m₂, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← hs_coe]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top⟩
      have hshift_pre : ∀ v : Fin 1 → ℤ, shift (A := A) v ⁻¹' X₀.carrier = X₀.carrier := fun v ↦ by
        ext x; simp only [Set.mem_preimage]
        refine ⟨fun h ↦ ?_, fun h ↦ X₀.mapsTo v h⟩
        have hback := X₀.mapsTo (-v) h
        have hcancel : shift (-v) (shift v x) = x := by ext k; simp [shift_apply]
        rwa [hcancel] at hback
      have hm₁_inv : IsZdShiftInvariant m₁ := isZdShiftInvariant_iff.mpr fun v ↦ by
        have hv := (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ_inv)) v
        refine ⟨hv.measurable, ?_⟩
        ext E hE
        rw [Measure.map_apply hv.measurable hE]
        simp only [m₁, smul_apply, Measure.restrict_apply hE,
          Measure.restrict_apply (hv.measurable hE), smul_eq_mul]
        congr 1
        calc (μ : Measure _) (shift v ⁻¹' E ∩ X₀.carrier)
            = (μ : Measure _) (shift v ⁻¹' (E ∩ X₀.carrier)) := by
                rw [Set.preimage_inter, hshift_pre v]
          _ = (μ : Measure _) (E ∩ X₀.carrier) :=
                hv.measure_preimage (hE.inter hmeas_X0).nullMeasurableSet
      have hm₂_inv : IsZdShiftInvariant m₂ := isZdShiftInvariant_iff.mpr fun v ↦ by
        have hv := (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ_inv)) v
        refine ⟨hv.measurable, ?_⟩
        ext E hE
        rw [Measure.map_apply hv.measurable hE]
        simp only [m₂, smul_apply, Measure.restrict_apply hE,
          Measure.restrict_apply (hv.measurable hE), smul_eq_mul]
        congr 1
        have hpre_c : shift (A := A) v ⁻¹' X₀.carrierᶜ = X₀.carrierᶜ := by
          rw [Set.preimage_compl, hshift_pre v]
        calc (μ : Measure _) (shift v ⁻¹' E ∩ X₀.carrierᶜ)
            = (μ : Measure _) (shift v ⁻¹' (E ∩ X₀.carrierᶜ)) := by
                rw [Set.preimage_inter, hpre_c]
          _ = (μ : Measure _) (E ∩ X₀.carrierᶜ) :=
                hv.measure_preimage (hE.inter hmeas_X0.compl).nullMeasurableSet
      have hcomb : (μ : Measure ((Fin 1 → ℤ) → A)) =
          ENNReal.ofReal t • m₁ + ENNReal.ofReal (1 - t) • m₂ := by
        ext E hE
        simp only [add_apply, m₁, m₂, smul_apply, smul_eq_mul, Measure.restrict_apply hE]
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht_pos).ne'
            ENNReal.ofReal_ne_top, one_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top,
          one_mul, ← Set.sdiff_eq, measure_inter_add_sdiff E hmeas_X0]
      have hent_comb : zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) =
          t * zdMeasureEntropy m₁ + (1 - t) * zdMeasureEntropy m₂ := by
        rw [hcomb]
        exact zdMeasureEntropy_convex_comb (by omega : 0 < 1) hm₁_inv hm₂_inv ht_pos.le
          (by linarith)
      have hint_comb : ∫ x, φ x ∂(μ : Measure _) =
          t * ∫ x, φ x ∂m₁ + (1 - t) * ∫ x, φ x ∂m₂ := by
        have h1 : Integrable φ (ENNReal.ofReal t • m₁) :=
          (integrable_of_continuous_zd hφ_cont m₁).smul_measure ENNReal.ofReal_ne_top
        have h2 : Integrable φ (ENNReal.ofReal (1 - t) • m₂) :=
          (integrable_of_continuous_zd hφ_cont m₂).smul_measure ENNReal.ofReal_ne_top
        rw [hcomb, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure]
        simp [ENNReal.toReal_ofReal ht_pos.le, ENNReal.toReal_ofReal hs_pos.le]
      have hm₁_supp : m₁ X₀.carrierᶜ = 0 := by simp [m₁, Measure.restrict_apply hmeas_X0.compl]
      have hm₁_int : ∫ x, φ x ∂m₁ = 0 := by
        rw [integral_congr_ae (show φ =ᵐ[m₁] fun _ ↦ (0 : ℝ) by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm₁_supp] with x hx
          exact oneSidedPotentialOfSeq_eq_zero_of_mem
            (oneSidedProj_mem_of_mem_twoSidedOfOneSidedSubshift (not_not.mp hx))), integral_zero]
      have hm₁_le : zdMeasureEntropy m₁ + β₀ * ∫ x, φ x ∂m₁ ≤ zdTopEntropy X₀ := by
        rw [hm₁_int, mul_zero, add_zero]
        exact zdMeasureEntropy_le_zdTopEntropy hX₀_2 hm₁_inv hm₁_supp
      have hm₂_zero : m₂ X₀.carrier = 0 := by simp [m₂, Measure.restrict_apply hmeas_X0]
      have hm₂_lt : zdMeasureEntropy m₂ + β₀ * ∫ x, φ x ∂m₂ < zdTopEntropy X₀ :=
        hstrict0 ⟨m₂, hm₂_prob⟩ (mem_zdInvariantProb_iff.mpr hm₂_inv) hm₂_zero
      rw [hent_comb, hint_comb]
      nlinarith
  -- Apply `prop_special_class_oneSided` to `ψp = β₀ * φp` and rescale back
  let ψp : (ℕ → A) → ℝ := fun x ↦ β₀ * φp x
  let ψ : ((Fin 1 → ℤ) → A) → ℝ := fun x ↦ ψp (oneSidedProj x)
  have hψp_cont : Continuous ψp := continuous_const.mul hφp_cont
  have hψ_cont : Continuous ψ := hψp_cont.comp continuous_oneSidedProj
  have hint_zero_on : ∀ {μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)},
      (μ : Measure _) X₀.carrierᶜ = 0 → ∫ x, ψ x ∂(μ : Measure _) = 0 := fun hsupp ↦ by
    rw [integral_congr_ae (show ψ =ᵐ[_] fun _ ↦ (0 : ℝ) by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsupp] with x hx
      simp [ψ, ψp, φp, oneSidedPotentialOfSeq_eq_zero_of_mem
        (oneSidedProj_mem_of_mem_twoSidedOfOneSidedSubshift (not_not.mp hx))]), integral_zero]
  have hval_le : ∀ μ ∈ zdInvariantProb A 1,
      zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) + ∫ x, ψ x ∂(μ : Measure _) ≤
        zdTopEntropy X₀ := by
    intro μ hμ
    by_cases hsupp : (μ : Measure _) X₀.carrierᶜ = 0
    · rw [hint_zero_on hsupp, add_zero]
      exact zdMeasureEntropy_le_zdTopEntropy hX₀_2 (mem_zdInvariantProb_iff.mp hμ) hsupp
    · have hlt := hstrict_all μ hμ hsupp
      simpa [ψ, ψp, integral_const_mul] using hlt.le
  obtain ⟨μ₀, hμ₀_mme⟩ := zdMME_nonempty hX₀_2
  have hp1 : zdPressureFn ψ 1 = zdTopEntropy X₀ := by
    rw [zdPressureFn_def, show (fun x ↦ (1 : ℝ) * ψ x) = ψ from funext fun _ ↦ one_mul _]
    refine le_antisymm ?_ ?_
    · rw [zdPressure_def]
      refine csSup_le
        ⟨_, ⟨μ₀, (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hμ₀_mme).1).1, rfl⟩⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact hval_le μ hμ
    · have h := le_zdPressure hψ_cont
        (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hμ₀_mme).1).1
      rwa [hint_zero_on (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hμ₀_mme).1).2,
        add_zero, (mem_zdMME_iff.mp hμ₀_mme).2] at h
  have hp1' : zdPressure ψ = zdTopEntropy X₀ := by
    simpa [zdPressureFn_def] using hp1
  have hes1 : zdEquilibriumStates ψ = zdMME X₀ := by
    ext μ; rw [mem_zdEquilibriumStates_iff, mem_zdMME_iff, mem_zdInvariantProbOn_iff, hp1']
    constructor
    · rintro ⟨hμ, heq⟩
      have hsupp : (μ : Measure _) X₀.carrierᶜ = 0 := by
        by_contra hne
        have hlt := hstrict_all μ hμ hne
        have heq' : zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) +
            β₀ * ∫ x, φ x ∂(μ : Measure _) = zdTopEntropy X₀ := by
          simpa [ψ, ψp, integral_const_mul] using heq
        linarith
      rw [hint_zero_on hsupp, add_zero] at heq
      exact ⟨⟨hμ, hsupp⟩, heq⟩
    · rintro ⟨⟨hμ, hsupp⟩, hent⟩
      exact ⟨hμ, by rw [hint_zero_on hsupp, add_zero, hent]⟩
  obtain ⟨βc', hβc'_mem, hfreeze_ψp, hzta_ψp⟩ := prop_special_class_oneSided hX₀ hproper hψp_cont
    (fun x hx ↦ by simp [ψp, φp, oneSidedPotentialOfSeq_eq_zero_of_mem hx])
    (fun x ↦ mul_nonpos_of_nonneg_of_nonpos hβ₀_pos.le
      (oneSidedPotentialOfSeq_nonpos ha_nonneg x))
    hp1 hes1
  have hfreeze_φp : HasFreezingPhaseTransitionOneSided φp (β₀ * βc') := by
    rw [hasFreezingPhaseTransitionOneSided_iff_zd hφp_cont]
    exact (hasFreezingPhaseTransition_smul hβ₀_pos).mp
      ((hasFreezingPhaseTransitionOneSided_iff_zd hψp_cont βc').mp hfreeze_ψp)
  have hzta_φp : oneSidedZTA φp = oneSidedMME X0p := by
    rw [oneSidedZTA_eq_image hφp_cont, ← zdZeroTempAccum_smul hβ₀_pos,
      ← oneSidedZTA_eq_image hψp_cont, hzta_ψp]
  exact ⟨β₀ * βc', mul_pos hβ₀_pos hβc'_mem.1, hfreeze_φp, hzta_φp⟩

end SuperPinTheorem

/-! ### 2. Corollary 5.5 (`cor:Thue-Morse`) -/

section PolynomialComplexityCorollary

variable {A : Type*}

/-- Polynomial word complexity implies zero topological entropy. -/
private lemma oneSidedTopEntropy_eq_zero_of_poly_complexity
    [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    (hX₀ : X0p.carrier.Nonempty) {C : ℝ} {q : ℕ}
    (hpoly : ∀ n : ℕ, 1 ≤ n → (oneSidedLanguageCard X0p n : ℝ) ≤ C * (n : ℝ) ^ q) :
    oneSidedTopEntropy X0p = 0 := by
  let _ : Fintype A := Fintype.ofFinite A
  have hC1 : 1 ≤ C := by
    have h1 := hpoly 1 le_rfl
    have hL1 : (1 : ℝ) ≤ (oneSidedLanguageCard X0p 1 : ℝ) := by
      exact_mod_cast one_le_oneSidedLanguageCard hX₀ 1
    simpa using hL1.trans h1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have htop_nn : 0 ≤ oneSidedTopEntropy X0p := by
    rw [← zdTopEntropy_twoSidedOfOneSidedSubshift hX₀]
    obtain ⟨μ₀, hμ₀⟩ := zdMME_nonempty (twoSidedOfOneSidedSubshift_nonempty hX₀)
    rw [← (mem_zdMME_iff.mp hμ₀).2]
    exact zdMeasureEntropy_nonneg (μ₀ : Measure ((Fin 1 → ℤ) → A))
  have htop_le : oneSidedTopEntropy X0p ≤ 0 := by
    have htend : Tendsto (fun n : ℕ ↦ (Real.log C + (q : ℝ) * Real.log (n : ℝ)) / (n : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      have h2 : Tendsto (fun n : ℕ ↦ (q : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (hlog_div.comp tendsto_natCast_atTop_atTop).const_mul (q : ℝ)
      simpa [add_div, mul_div_assoc] using h1.add h2
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_pos : (0 : ℝ) < (oneSidedLanguageCard X0p n : ℝ) :=
      Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ n)
    have hlog_le : Real.log (oneSidedLanguageCard X0p n) ≤
        Real.log C + (q : ℝ) * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log hL_pos (hpoly n hn)
      rw [Real.log_mul hC_pos.ne' (pow_pos hn_pos q).ne', Real.log_pow] at h1
      exact h1
    exact (oneSidedTopEntropy_le_div hX₀ (by omega)).trans
      (div_le_div_of_nonneg_right hlog_le hn_pos.le)
  exact le_antisymm htop_le htop_nn

/-- Elementary bound `(2 * log j) / j + (1 / j) * ∑_{i ≤ ⌊log₂ j⌋} 2^i * κ_i + 1 / j ≤
3 * (1 + log C + 2 * q) * ((log (3 * j)) ^ 2 / (3 * j))` for a subshift with polynomial word
complexity `|L_n(X0p)| ≤ C * n ^ q`. -/
private lemma superpin_lhs_le_of_poly_complexity
    [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    (hX₀ : X0p.carrier.Nonempty) {C : ℝ} {q : ℕ}
    (hpoly : ∀ n : ℕ, 1 ≤ n → (oneSidedLanguageCard X0p n : ℝ) ≤ C * (n : ℝ) ^ q)
    {j : ℕ} (hj : 1 ≤ j) :
    (2 * Real.log j) / (j : ℝ) +
      (1 / (j : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 j + 1),
        (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / (j : ℝ) ≤
      (3 * (1 + Real.log C + 2 * (q : ℝ))) *
        ((Real.log ((3 * j : ℕ) : ℝ)) ^ 2 / ((3 * j : ℕ) : ℝ)) := by
  have hC1 : 1 ≤ C := by
    have h1 := hpoly 1 le_rfl
    have hL1 : (1 : ℝ) ≤ (oneSidedLanguageCard X0p 1 : ℝ) := by
      exact_mod_cast one_le_oneSidedLanguageCard hX₀ 1
    simpa using hL1.trans h1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC1
  have htop0 : oneSidedTopEntropy X0p = 0 :=
    oneSidedTopEntropy_eq_zero_of_poly_complexity hX₀ hpoly
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast hj)
  have hterm : ∀ i ∈ Finset.range (Nat.log 2 j + 1),
      (2 ^ i : ℝ) * oneSidedKappa X0p i ≤ Real.log C + (q : ℝ) * Real.log (j : ℝ) := fun i hi ↦ by
    have hi_le : i ≤ Nat.log 2 j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2i_pos : (0 : ℝ) < (2 ^ i : ℝ) := by positivity
    have h2i_le_j : (2 ^ i : ℝ) ≤ (j : ℝ) := by
      have hnat : 2 ^ i ≤ j :=
        (Nat.pow_le_pow_right (by norm_num) hi_le).trans (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast hnat
    have hL_pos : (0 : ℝ) < (oneSidedLanguageCard X0p (2 ^ i) : ℝ) :=
      Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ (2 ^ i))
    have h1 : (2 ^ i : ℝ) * oneSidedKappa X0p i = Real.log (oneSidedLanguageCard X0p (2 ^ i)) := by
      rw [oneSidedKappa_def, htop0, sub_zero, mul_div_cancel₀ _ h2i_pos.ne']
    have h2 := Real.log_le_log hL_pos (hpoly (2 ^ i) (Nat.one_le_pow i 2 (by norm_num)))
    have h2i_pow_pos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) ^ q :=
      pow_pos (by exact_mod_cast Nat.one_le_pow i 2 (by norm_num)) q
    rw [Real.log_mul hC_pos.ne' h2i_pow_pos.ne',
      Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h2
    have hlog2i_le : Real.log ((2 : ℝ) ^ i) ≤ Real.log (j : ℝ) := Real.log_le_log h2i_pos h2i_le_j
    rw [h1]
    nlinarith [show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q]
  have hsum_κ : ∑ i ∈ Finset.range (Nat.log 2 j + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i ≤
      ((Nat.log 2 j : ℝ) + 1) * (Real.log C + (q : ℝ) * Real.log (j : ℝ)) := by
    calc ∑ i ∈ Finset.range (Nat.log 2 j + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i
        ≤ ∑ _i ∈ Finset.range (Nat.log 2 j + 1), (Real.log C + (q : ℝ) * Real.log (j : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Nat.log 2 j : ℝ) + 1) * (Real.log C + (q : ℝ) * Real.log (j : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hnatlog_le : (Nat.log 2 j : ℝ) ≤ 2 * Real.log (j : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 j) ≤ (j : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 j)) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [show (0 : ℝ) ≤ (Nat.log 2 j : ℝ) from Nat.cast_nonneg _]
  have hlog3j : 1 + Real.log (j : ℝ) ≤ Real.log ((3 * j : ℕ) : ℝ) := by
    have hlog3 : 1 ≤ Real.log 3 := by
      have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hj_pos.ne']
    linarith
  have hsq : (1 + Real.log (j : ℝ)) ^ 2 ≤ (Real.log ((3 * j : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlog3j 2
  have hnum : 2 * Real.log (j : ℝ) +
      ∑ i ∈ Finset.range (Nat.log 2 j + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 ≤
      (1 + Real.log C + 2 * (q : ℝ)) * (Real.log ((3 * j : ℕ) : ℝ)) ^ 2 := by
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hprod_le : ((Nat.log 2 j : ℝ) + 1) * (Real.log C + (q : ℝ) * Real.log (j : ℝ)) ≤
        (2 * Real.log (j : ℝ) + 1) * (Real.log C + (q : ℝ) * Real.log (j : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsq_mul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 + Real.log C + 2 * (q : ℝ) by
      linarith)
    have hpoly_le : 2 * Real.log (j : ℝ) +
        (2 * Real.log (j : ℝ) + 1) * (Real.log C + (q : ℝ) * Real.log (j : ℝ)) + 1 ≤
        (1 + Real.log C + 2 * (q : ℝ)) * (1 + Real.log (j : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (j : ℝ))]
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum hj_pos.le
  have hlhs_eq : (2 * Real.log (j : ℝ) +
      ∑ i ∈ Finset.range (Nat.log 2 j + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i + 1) / (j : ℝ) =
      (2 * Real.log j) / (j : ℝ) +
        (1 / (j : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 j + 1),
          (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / (j : ℝ) := by
    field_simp [hj_pos.ne']
  have hrhs_eq : ((1 + Real.log C + 2 * (q : ℝ)) * (Real.log ((3 * j : ℕ) : ℝ)) ^ 2) / (j : ℝ) =
      (3 * (1 + Real.log C + 2 * (q : ℝ))) *
        ((Real.log ((3 * j : ℕ) : ℝ)) ^ 2 / ((3 * j : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hj_pos.ne']
  linarith

/-- **Corollary 5.5 (`cor:Thue-Morse`)**: Let `X0p ⊆ A^ℕ` be a nonempty proper one-sided subshift
with at most polynomial word complexity (`|L_n(X0p)| ≤ C * n ^ q`) that is the smallest subshift
containing the supports of all its shift-invariant probability measures. If `a : ℕ → ℝ` is
antitone, converges to `0`, and satisfies `(log j)^2 / j ≤ a j` for all `j ≥ 1`, then the
distance-based potential `oneSidedPotentialOfSeq X0p a` freezes on `X0p`. -/
theorem cor_Thue_Morse [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    (hX₀ : X0p.carrier.Nonempty) (hproper : X0p.carrier ≠ Set.univ)
    (hpoly : ∃ (C : ℝ) (q : ℕ), ∀ n : ℕ, 1 ≤ n →
      (oneSidedLanguageCard X0p n : ℝ) ≤ C * (n : ℝ) ^ q)
    (hsmall : IsSmallestOneSidedSubshiftContainingSupports X0p (oneSidedInvariantProbOn X0p))
    {a : ℕ → ℝ} (hanti : Antitone a) (htend : Tendsto a atTop (𝓝 0))
    (hge : ∀ j : ℕ, 1 ≤ j → (Real.log j) ^ 2 / (j : ℝ) ≤ a j) :
    FreezesOnOneSided X0p (oneSidedPotentialOfSeq X0p a) := by
  obtain ⟨C, q, hCq⟩ := hpoly
  have hC1 : 1 ≤ C := by
    have h1 := hCq 1 le_rfl
    have hL1 : (1 : ℝ) ≤ (oneSidedLanguageCard X0p 1 : ℝ) := by
      exact_mod_cast one_le_oneSidedLanguageCard hX₀ 1
    simpa using hL1.trans h1
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC1
  have htop0 : oneSidedTopEntropy X0p = 0 :=
    oneSidedTopEntropy_eq_zero_of_poly_complexity hX₀ hCq
  let C₀ : ℝ := 3 * (1 + Real.log C + 2 * (q : ℝ))
  have hC₀_pos : 0 < C₀ := by
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    dsimp [C₀]; linarith
  let b : ℕ → ℝ := fun n ↦ C₀ * a n
  have hb_anti : Antitone b := fun m n hmn ↦ mul_le_mul_of_nonneg_left (hanti hmn) hC₀_pos.le
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    simpa [b, mul_zero] using htend.const_mul C₀
  have hb_ge : ∀ j : ℕ, 1 ≤ j →
      (2 * Real.log j) / (j : ℝ) +
        (1 / (j : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 j + 1),
          (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / (j : ℝ) ≤ b (3 * j) := fun j hj ↦
    (superpin_lhs_le_of_poly_complexity hX₀ hCq hj).trans
      (mul_le_mul_of_nonneg_left (hge (3 * j) (by omega)) hC₀_pos.le)
  obtain ⟨βc', hβc'_pos, hfreeze_b, hzta_b⟩ := thm_super_pins hX₀ hproper hb_anti hb_tend hb_ge
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    have h1 := hge (n + 1) (Nat.succ_pos n)
    have hpos : (0 : ℝ) ≤ (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 / ((n + 1 : ℕ) : ℝ) := by positivity
    exact hpos.trans (h1.trans (hanti (Nat.le_succ n)))
  let φp := oneSidedPotentialOfSeq X0p a
  have hφp_cont : Continuous φp := continuous_oneSidedPotentialOfSeq hanti ha_nonneg htend
  have hpot_b : oneSidedPotentialOfSeq X0p b = fun x ↦ C₀ * φp x :=
    funext fun x ↦ (oneSidedPotentialOfSeq_smul X0p a C₀ x).symm
  have hψp_cont : Continuous (fun x ↦ C₀ * φp x) := continuous_const.mul hφp_cont
  rw [hpot_b] at hfreeze_b hzta_b
  have hfreeze_φp : HasFreezingPhaseTransitionOneSided φp (C₀ * βc') := by
    rw [hasFreezingPhaseTransitionOneSided_iff_zd hφp_cont]
    exact (hasFreezingPhaseTransition_smul hC₀_pos).mp
      ((hasFreezingPhaseTransitionOneSided_iff_zd hψp_cont βc').mp hfreeze_b)
  have hzta_φp : oneSidedZTA φp = oneSidedMME X0p := by
    rw [oneSidedZTA_eq_image hφp_cont, ← zdZeroTempAccum_smul hC₀_pos,
      ← oneSidedZTA_eq_image hψp_cont, hzta_b]
  -- Since `oneSidedTopEntropy X0p = 0`, every invariant measure on `X0p` is an MME
  have hmme_eq : oneSidedMME X0p = oneSidedInvariantProbOn X0p := by
    ext μ
    rw [mem_oneSidedMME_iff, htop0, and_iff_left_iff_imp]
    intro hμ_on
    have hμ_inv : μ ∈ oneSidedInvariantProb A := (mem_oneSidedInvariantProbOn_iff.mp hμ_on).1
    obtain ⟨ν, hν_inv, hν_proj⟩ := bijOn_oneSidedProjProb.surjOn hμ_inv
    have hν_on : ν ∈ zdInvariantProbOn (twoSidedOfOneSidedSubshift X0p) :=
      (oneSidedProjProb_mem_oneSidedInvariantProbOn_iff hν_inv).mp (hν_proj.symm ▸ hμ_on)
    have hent_eq : oneSidedMeasureEntropy (μ : Measure (ℕ → A)) =
        zdMeasureEntropy (ν : Measure ((Fin 1 → ℤ) → A)) := by
      rw [← hν_proj, coe_oneSidedProjProb,
        oneSidedMeasureEntropy_map_oneSidedProj (ν : Measure ((Fin 1 → ℤ) → A))]
    rw [hent_eq]
    refine le_antisymm ?_ (zdMeasureEntropy_nonneg (ν : Measure ((Fin 1 → ℤ) → A)))
    have hle := zdMeasureEntropy_le_zdTopEntropy (twoSidedOfOneSidedSubshift_nonempty hX₀)
      (mem_zdInvariantProb_iff.mp hν_inv) (mem_zdInvariantProbOn_iff.mp hν_on).2
    rwa [zdTopEntropy_twoSidedOfOneSidedSubshift hX₀, htop0] at hle
  refine freezesOnOneSided_iff.mpr ⟨C₀ * βc', freezesOnAtOneSided_iff.mpr ⟨hfreeze_φp, ?_⟩⟩
  rw [hzta_φp, hmme_eq]
  exact hsmall

end PolynomialComplexityCorollary

/-! ### 3. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-degenerate period-2 subshift `X₀⁺ = {even, odd} ⊆ Bool^ℕ` and concrete antitone
sequence `a j = 30 * (log (j + 9))^2 / (j + 9)` jointly satisfying every hypothesis of both
`thm_super_pins` (Theorem 5.3) and `cor_Thue_Morse` (Corollary 5.5). -/
theorem witness_thm_super_pins_and_cor_Thue_Morse :
    ∃ (X0p : Subshift Bool ℕ) (a : ℕ → ℝ),
      X0p.carrier.Nonempty ∧
      X0p.carrier ≠ Set.univ ∧
      (∃ (C : ℝ) (q : ℕ), ∀ n : ℕ, 1 ≤ n →
        (oneSidedLanguageCard X0p n : ℝ) ≤ C * (n : ℝ) ^ q) ∧
      IsSmallestOneSidedSubshiftContainingSupports X0p (oneSidedInvariantProbOn X0p) ∧
      Antitone a ∧
      Tendsto a atTop (𝓝 0) ∧
      (∀ j : ℕ, 1 ≤ j →
        (2 * Real.log j) / (j : ℝ) +
          (1 / (j : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 j + 1),
            (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / (j : ℝ) ≤ a (3 * j)) ∧
      (∀ j : ℕ, 1 ≤ j → (Real.log j) ^ 2 / (j : ℝ) ≤ a j) ∧
      (∃ βc : ℝ, 0 < βc ∧
        HasFreezingPhaseTransitionOneSided (oneSidedPotentialOfSeq X0p a) βc ∧
        oneSidedZTA (oneSidedPotentialOfSeq X0p a) = oneSidedMME X0p) ∧
      FreezesOnOneSided X0p (oneSidedPotentialOfSeq X0p a) := by
  let x₀ : ℕ → Bool := fun n ↦ decide (Even n)
  let x₁ : ℕ → Bool := fun n ↦ decide (Odd n)
  have hsh0 : shift (A := Bool) (1 : ℕ) x₀ = x₁ := by
    ext n; simp only [shift_apply, x₀, x₁, decide_eq_decide]
    rw [add_comm, Nat.even_add_one, Nat.not_even_iff_odd]
  have hsh1 : shift (A := Bool) (1 : ℕ) x₁ = x₀ := by
    ext n; simp only [shift_apply, x₀, x₁, decide_eq_decide]
    rw [add_comm, Nat.odd_add_one, Nat.not_odd_iff_even]
  let X0p : Subshift Bool ℕ :=
    { carrier := {x₀, x₁}
      isClosed := ({x₀, x₁} : Set (ℕ → Bool)).toFinite.isClosed
      mapsTo := fun k x hx ↦ by
        rcases hx with rfl | rfl
        · by_cases hk : Even k
          · left; ext n; simp [shift_apply, x₀, Nat.even_add, hk]
          · right; ext n
            simp only [shift_apply, x₀, x₁, Nat.even_add, hk, false_iff, Nat.not_even_iff_odd]
        · by_cases hk : Even k
          · right; ext n
            have hnk : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
            simp only [shift_apply, x₁, Nat.odd_add, hnk, false_iff, Nat.not_even_iff_odd]
          · left; ext n
            have hok : Odd k := Nat.not_even_iff_odd.mp hk
            simp only [shift_apply, x₀, x₁, Nat.odd_add, hok, true_iff] }
  have hX₀ : X0p.carrier.Nonempty := ⟨x₀, Or.inl rfl⟩
  have hproper : X0p.carrier ≠ Set.univ := fun hall ↦ by
    have hmem : (fun _ : ℕ ↦ true) ∈ X0p.carrier := hall.symm ▸ Set.mem_univ _
    rcases hmem with h0 | h1
    · have := congrFun h0 1; simp [x₀] at this
    · have := congrFun h1 0; simp [x₁] at this
  have hpoly : ∀ n : ℕ, 1 ≤ n → (oneSidedLanguageCard X0p n : ℝ) ≤ (2 : ℝ) * (n : ℝ) ^ 0 := by
    intro n _
    have hsub : oneSidedWords X0p.carrier n ⊆
        {fun i : Fin n ↦ x₀ i.1, fun i : Fin n ↦ x₁ i.1} := by
      intro w hw
      obtain ⟨y, hy, hyw⟩ := mem_oneSidedWords.mp hw
      rcases hy with rfl | rfl
      · left; exact funext fun i ↦ (hyw i).symm
      · right; exact funext fun i ↦ (hyw i).symm
    have hcard : oneSidedLanguageCard X0p n ≤ 2 := by
      rw [oneSidedLanguageCard_def]
      calc Nat.card (oneSidedWords X0p.carrier n)
          ≤ Nat.card ({fun i : Fin n ↦ x₀ i.1, fun i : Fin n ↦ x₁ i.1} : Set (Fin n → Bool)) :=
            Nat.card_mono (Set.toFinite _) hsub
        _ ≤ 2 := by
            rw [Nat.card_coe_set_eq]
            exact (Set.ncard_insert_le _ _).trans (by simp)
    simpa using (Nat.cast_le (α := ℝ).mpr hcard)
  -- Construct the invariant probability measure `(1/2) δ_{x₀} + (1/2) δ_{x₁}` supported on `X0p`
  let m : Measure (ℕ → Bool) :=
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac x₀ + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac x₁
  have hm_prob : IsProbabilityMeasure m := ⟨by
    simp only [m, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let μp : ProbabilityMeasure (ℕ → Bool) := ⟨m, hm_prob⟩
  have hsh_meas : Measurable (shift (A := Bool) (1 : ℕ)) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (1 + n)
  have hμp_inv : μp ∈ oneSidedInvariantProb Bool := by
    rw [mem_oneSidedInvariantProb_iff, isOneSidedShiftInvariant_def]
    refine ⟨hsh_meas, ?_⟩
    change m.map (shift (1 : ℕ)) = m
    ext s hs
    classical
    rw [Measure.map_apply hsh_meas hs]
    simp only [m, add_apply, smul_apply, Measure.dirac_apply' _ (hsh_meas hs),
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.mem_preimage, Pi.one_apply, hsh0, hsh1]
    rw [add_comm]
  have hμp_supp : (μp : Measure (ℕ → Bool)) X0p.carrierᶜ = 0 := by
    change m X0p.carrierᶜ = 0
    have h0 : x₀ ∉ X0p.carrierᶜ := by simp [X0p]
    have h1 : x₁ ∉ X0p.carrierᶜ := by simp [X0p]
    simp [m, Measure.dirac_apply' _ X0p.isClosed.measurableSet.compl, h0, h1]
  have hμp_on : μp ∈ oneSidedInvariantProbOn X0p :=
    mem_oneSidedInvariantProbOn_iff.mpr ⟨hμp_inv, hμp_supp⟩
  have hsmall : IsSmallestOneSidedSubshiftContainingSupports X0p (oneSidedInvariantProbOn X0p) := by
    refine isSmallestOneSidedSubshiftContainingSupports_of_forall_prefix_pos
      (fun μ hμ ↦ (mem_oneSidedInvariantProbOn_iff.mp hμ).2) fun n w ⟨y, hycyl, hyX⟩ ↦ ?_
    refine ⟨μp, hμp_on, ?_⟩
    have hcyl_meas : MeasurableSet (oneSidedPrefixCylinder n w) :=
      (isClopen_oneSidedPrefixCylinder n w).isOpen.measurableSet
    change 0 < m (oneSidedPrefixCylinder n w)
    rcases hyX with rfl | rfl
    · simp only [m, add_apply, smul_apply, Measure.dirac_apply' _ hcyl_meas,
        Set.indicator_of_mem hycyl, Pi.one_apply, smul_eq_mul, mul_one]
      exact lt_of_lt_of_le (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) le_self_add
    · simp only [m, add_apply, smul_apply, Measure.dirac_apply' _ hcyl_meas,
        Set.indicator_of_mem hycyl, Pi.one_apply, smul_eq_mul, mul_one]
      exact lt_of_lt_of_le (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) le_add_self
  -- Define concrete antitone sequence `a j = 30 * (log (j + 9))^2 / (j + 9)`
  let f : ℝ → ℝ := fun x ↦ (Real.log x) ^ 2 / x
  let a : ℕ → ℝ := fun j ↦ 30 * f ((j + 9 : ℕ) : ℝ)
  have hf_anti : AntitoneOn f (Set.Ici (9 : ℝ)) := by
    have hcont : ContinuousOn f (Set.Ici (9 : ℝ)) := by
      refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦
        ne_of_gt (by linarith [Set.mem_Ici.mp hx])
      exact (Real.continuousOn_log.mono fun x hx ↦
        ne_of_gt (by linarith [Set.mem_Ici.mp hx])).pow 2
    have hderiv : ∀ x ∈ interior (Set.Ici (9 : ℝ)),
        HasDerivAt f ((2 * Real.log x - (Real.log x) ^ 2) / x ^ 2) x := fun x hx ↦ by
      have hx_gt : (9 : ℝ) < x := by simpa [interior_Ici] using hx
      have hx_ne : x ≠ 0 := by linarith
      have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
      have hdiv := (hlog.mul hlog).div (hasDerivAt_id x) hx_ne
      have hf_eq : f = (fun t ↦ Real.log t * Real.log t) / id := by
        ext t; simp [f, sq]
      rw [hf_eq]
      convert hdiv using 1
      simp only [id_eq, Pi.mul_apply, sq]
      field_simp [hx_ne]
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici 9) hcont
      (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hderiv x hx).deriv]
    have hx_gt : (9 : ℝ) < x := by simpa [interior_Ici] using hx
    have h2_lt : (2 : ℝ) < Real.log x := by
      have hexp2 : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have h0 : 0 < Real.exp 1 := Real.exp_pos 1
        nlinarith
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (hexp2.trans hx_gt)
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    nlinarith
  have ha_anti : Antitone a := fun m n hmn ↦ by
    refine mul_le_mul_of_nonneg_left (hf_anti ?_ ?_ ?_) (by norm_num)
    · exact Set.mem_Ici.mpr (by exact_mod_cast (by omega : 9 ≤ m + 9))
    · exact Set.mem_Ici.mpr (by exact_mod_cast (by omega : 9 ≤ n + 9))
    · exact_mod_cast (by omega : m + 9 ≤ n + 9)
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have hf_tend : Tendsto f atTop (𝓝 0) := by
      simpa [f, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
    have hshift : Tendsto (fun j : ℕ ↦ ((j + 9 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 9)
    simpa [a, mul_zero] using (hf_tend.comp hshift).const_mul (30 : ℝ)
  have ha_cor : ∀ j : ℕ, 1 ≤ j → (Real.log j) ^ 2 / (j : ℝ) ≤ a j := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj9_pos : (0 : ℝ) < ((j + 9 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (j : ℝ) ≤ Real.log ((j + 9 : ℕ) : ℝ) :=
      Real.log_le_log hj_pos (by exact_mod_cast (by omega : j ≤ j + 9))
    have hsq_le : (Real.log (j : ℝ)) ^ 2 ≤ (Real.log ((j + 9 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hj)) hlog_le 2
    have hden : ((j + 9 : ℕ) : ℝ) ≤ 30 * (j : ℝ) := by
      exact_mod_cast (by omega : j + 9 ≤ 30 * j)
    dsimp [a, f]
    rw [← mul_div_assoc, div_le_div_iff₀ hj_pos hj9_pos]
    have hmul1 : (Real.log (j : ℝ)) ^ 2 * ((j + 9 : ℕ) : ℝ) ≤
        (Real.log ((j + 9 : ℕ) : ℝ)) ^ 2 * (30 * (j : ℝ)) :=
      mul_le_mul hsq_le hden hj9_pos.le (sq_nonneg _)
    linarith
  have ha_thm : ∀ j : ℕ, 1 ≤ j →
      (2 * Real.log j) / (j : ℝ) +
        (1 / (j : ℝ)) * ∑ i ∈ Finset.range (Nat.log 2 j + 1),
          (2 ^ i : ℝ) * oneSidedKappa X0p i + 1 / (j : ℝ) ≤ a (3 * j) := fun j hj ↦ by
    have h1 := superpin_lhs_le_of_poly_complexity hX₀ hpoly hj
    have h3j_pos : (0 : ℝ) < ((3 * j : ℕ) : ℝ) := by positivity
    have h3j9_pos : (0 : ℝ) < ((3 * j + 9 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log ((3 * j : ℕ) : ℝ) ≤ Real.log ((3 * j + 9 : ℕ) : ℝ) :=
      Real.log_le_log h3j_pos (by exact_mod_cast (by omega : 3 * j ≤ 3 * j + 9))
    have hsq_le : (Real.log ((3 * j : ℕ) : ℝ)) ^ 2 ≤ (Real.log ((3 * j + 9 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * j))) hlog_le 2
    have hC0_le : 3 * (1 + Real.log (2 : ℝ) + 2 * ((0 : ℕ) : ℝ)) ≤ 6 := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      linarith
    have hden : ((3 * j + 9 : ℕ) : ℝ) ≤ 5 * ((3 * j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * j + 9 ≤ 5 * (3 * j))
    have h2 : (3 * (1 + Real.log (2 : ℝ) + 2 * ((0 : ℕ) : ℝ))) *
        ((Real.log ((3 * j : ℕ) : ℝ)) ^ 2 / ((3 * j : ℕ) : ℝ)) ≤ a (3 * j) := by
      dsimp [a, f]
      have hstep1 : (3 * (1 + Real.log (2 : ℝ) + 2 * ((0 : ℕ) : ℝ))) *
          ((Real.log ((3 * j : ℕ) : ℝ)) ^ 2 / ((3 * j : ℕ) : ℝ)) ≤
          6 * ((Real.log ((3 * j : ℕ) : ℝ)) ^ 2 / ((3 * j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hC0_le (div_nonneg (sq_nonneg _) h3j_pos.le)
      have hstep2 : 6 * ((Real.log ((3 * j : ℕ) : ℝ)) ^ 2 / ((3 * j : ℕ) : ℝ)) ≤
          30 * ((Real.log ((3 * j + 9 : ℕ) : ℝ)) ^ 2 / ((3 * j + 9 : ℕ) : ℝ)) := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ h3j_pos h3j9_pos]
        have hmul := mul_le_mul hsq_le hden h3j9_pos.le (sq_nonneg _)
        linarith
      exact hstep1.trans hstep2
    exact h1.trans h2
  exact ⟨X0p, a, hX₀, hproper, ⟨2, 0, hpoly⟩, hsmall, ha_anti, ha_tend, ha_thm, ha_cor,
    thm_super_pins hX₀ hproper ha_anti ha_tend ha_thm,
    cor_Thue_Morse hX₀ hproper ⟨2, 0, hpoly⟩ hsmall ha_anti ha_tend ha_cor⟩

end NonVacuityWitness

end Papers.arxiv_2504_20881
