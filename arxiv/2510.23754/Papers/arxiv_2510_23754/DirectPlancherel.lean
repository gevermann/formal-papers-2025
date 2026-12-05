module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyali Chakraborty, Dorin Ervin Dutkay,
   "Some Plancherel identities for unbounded subsets of $\mathbb R$ in duality",
   arXiv:2510.23754, https://arxiv.org/abs/2510.23754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23754.TilingStructure

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Direct Plancherel Identity for Unbounded Tiling Sets

Formalization of Proposition 2.8 (`\label{iso}`) in Chakraborty and Dutkay, *Some Plancherel
identities for unbounded subsets of $\mathbb R$ in duality* (`arXiv:2510.23754v2`, 2025,
revised `2026-03-04`), proved under standard Lean axioms:

* **Proposition 2.8** (`prop_2_8_measurable`, `prop_2_8`, `prop_2_8_compact_smooth`): for a
  measurable `pℤ`-periodic tile `Ω ⊆ ℝ` (and in particular an open set `Ω ⊆ ℝ` tiling `ℝ` by
  `{0, 1, ..., p - 1}` with `2 ≤ p`), the Fourier transform
  `L¹(Ω) ∩ L²(Ω) ∋ f ↦ 𝓕 (Ω.indicator f)` maps isometrically into
  `L²([-1/(2p), 1/(2p)] + ℤ, p dx)`.

## Main declarations

* `Papers.arxiv_2510_23754.prop_2_8_measurable`
* `Papers.arxiv_2510_23754.prop_2_8`
* `Papers.arxiv_2510_23754.prop_2_8_compact_smooth`

## Source correspondence

* `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`):
  * `\label{iso}`: `prop_2_8_measurable`, `prop_2_8`, `prop_2_8_compact_smooth`
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Pointwise
  SchwartzMap Topology

namespace Papers.arxiv_2510_23754

/-! ### 1. Midpoint Riemann sums and Bernstein / Schwartz tail bounds -/

section RiemannAndBernstein

/-- The closed fundamental frequency interval `[-1/(2p), 1/(2p)]`. -/
def dualBaseIcc (p : ℕ) : Set ℝ :=
  Set.Icc (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ)))

/-- The open fundamental frequency interval `(-1/(2p), 1/(2p))`. -/
def dualBaseIoo (p : ℕ) : Set ℝ :=
  Set.Ioo (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ)))

/-- The open frequency union `⋃ k : ℤ, k + (-1/(2p), 1/(2p))`. -/
def dualOpenUnion (p : ℕ) : Set ℝ :=
  ⋃ k : ℤ, (k : ℝ) +ᵥ dualBaseIoo p

lemma dualBaseIcc_def (p : ℕ) :
    dualBaseIcc p = Set.Icc (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ))) := by rfl

lemma dualBaseIoo_def (p : ℕ) :
    dualBaseIoo p = Set.Ioo (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ))) := by rfl

lemma dualOpenUnion_def (p : ℕ) :
    dualOpenUnion p = ⋃ k : ℤ, (k : ℝ) +ᵥ dualBaseIoo p := by rfl

private lemma mem_vadd_iff {c x : ℝ} {S : Set ℝ} : x ∈ c +ᵥ S ↔ x - c ∈ S := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

lemma pairwiseDisjoint_dualBaseIcc {p : ℕ} (hp : 2 ≤ p) :
    Pairwise (Disjoint on fun k : ℤ ↦ (k : ℝ) +ᵥ dualBaseIcc p) := by
  intro k₁ k₂ hne
  change Disjoint ((k₁ : ℝ) +ᵥ dualBaseIcc p) ((k₂ : ℝ) +ᵥ dualBaseIcc p)
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_vadd_iff] at hx₁ hx₂; dsimp only [dualBaseIcc] at hx₁ hx₂; rw [Set.mem_Icc] at hx₁ hx₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : 1 / (2 * (p : ℝ)) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hlt1 : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 :=
    lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) (show (1 : ℝ) / 2 < 1 by norm_num)
  have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
    by_contra hne'
    have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rw [show (k₁ : ℝ) - (k₂ : ℝ) = ((k₁ - k₂ : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne' (congrArg Int.cast h))
    linarith
  exact hne (Int.cast_injective hk_eq)

lemma dualBandMeasure_eq_restrict_dualOpenUnion (p : ℕ) :
    dualBandMeasure p = ENNReal.ofReal (p : ℝ) • (volume.restrict (dualOpenUnion p)) := by
  have hsub : dualOpenUnion p ⊆ dualBandSet p := by
    rw [dualOpenUnion, dualBandSet_def]
    exact Set.iUnion_mono fun _ ↦ Set.vadd_set_mono Set.Ioo_subset_Icc_self
  have hdiff : dualBandSet p \ dualOpenUnion p ⊆
      ⋃ k : ℤ, ({(k : ℝ) - 1 / (2 * (p : ℝ)), (k : ℝ) + 1 / (2 * (p : ℝ))} : Set ℝ) := by
    intro x ⟨hxB, hxO⟩
    rw [dualBandSet_def, Set.mem_iUnion] at hxB
    obtain ⟨k, hxk⟩ := hxB; rw [mem_vadd_iff, Set.mem_Icc] at hxk
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    by_cases hlo : x - (k : ℝ) = -(1 / (2 * (p : ℝ)))
    · left; rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg] at hlo; exact hlo
    · by_cases hhi : x - (k : ℝ) = 1 / (2 * (p : ℝ))
      · right; rw [sub_eq_iff_eq_add, add_comm] at hhi; exact hhi
      · exfalso; apply hxO
        refine Set.mem_iUnion.mpr ⟨k, mem_vadd_iff.mpr ⟨lt_of_le_of_ne hxk.1 (Ne.symm hlo),
          lt_of_le_of_ne hxk.2 hhi⟩⟩
  have hnull : volume (dualBandSet p \ dualOpenUnion p) = 0 :=
    measure_mono_null hdiff (measure_iUnion_null fun _ ↦
      ((Set.countable_singleton _).union (Set.countable_singleton _)).measure_zero volume)
  have hae : dualOpenUnion p =ᵐ[volume] dualBandSet p :=
    ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hnull⟩
  rw [dualBandMeasure_def, Measure.restrict_congr_set hae]

private lemma setIntegral_dualBandSet_eq_tsum {p : ℕ} (hp : 2 ≤ p)
    {g : ℝ → ℝ} (hg : IntegrableOn g (dualBandSet p) volume) :
    ∫ t in dualBandSet p, g t ∂volume =
      ∑' k : ℤ, ∫ u in dualBaseIcc p, g (u + (k : ℝ)) ∂volume := by
  have hdisj := pairwiseDisjoint_dualBaseIcc hp
  have hm : ∀ k : ℤ, MeasurableSet ((k : ℝ) +ᵥ dualBaseIcc p) := fun _ ↦
    measurableSet_Icc.const_vadd _
  have hband_eq : dualBandSet p = ⋃ k : ℤ, (k : ℝ) +ᵥ dualBaseIcc p := dualBandSet_def p
  rw [hband_eq, integral_iUnion hm hdisj (by rwa [← hband_eq])]
  refine tsum_congr fun k ↦ ?_
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + (k : ℝ))
      (volume.restrict (dualBaseIcc p)) (volume.restrict ((k : ℝ) +ᵥ dualBaseIcc p)) := by
    have h0 := (measurePreserving_add_right volume (k : ℝ)).restrict_preimage (hm k)
    have hpre : (fun u : ℝ ↦ u + (k : ℝ)) ⁻¹' ((k : ℝ) +ᵥ dualBaseIcc p) = dualBaseIcc p := by
      ext u; simp only [Set.mem_preimage, mem_vadd_iff, add_sub_cancel_right]
    rwa [hpre] at h0
  exact (hmp.integral_comp (measurableEmbedding_addRight (k : ℝ)) g).symm

private def riemannSubIcc (p n : ℕ) (j : ℤ) : Set ℝ :=
  Set.Icc (((j : ℝ) - 1 / 2) / ((p : ℝ) * (2 * (n : ℝ) + 1)))
    (((j : ℝ) + 1 / 2) / ((p : ℝ) * (2 * (n : ℝ) + 1)))

private def riemannSubIco (p n : ℕ) (j : ℤ) : Set ℝ :=
  Set.Ico (((j : ℝ) - 1 / 2) / ((p : ℝ) * (2 * (n : ℝ) + 1)))
    (((j : ℝ) + 1 / 2) / ((p : ℝ) * (2 * (n : ℝ) + 1)))

private lemma riemannSubIcc_subset_dualBaseIcc {p : ℕ} (hp : 2 ≤ p) (n : ℕ)
    {j : ℤ} (hj : j ∈ symmIntervalFinset n) :
    riemannSubIcc p n j ⊆ dualBaseIcc p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hpN_pos : (0 : ℝ) < (p : ℝ) * (2 * (n : ℝ) + 1) := mul_pos hp_pos hN_pos
  rw [mem_symmIntervalFinset_iff] at hj
  have hj_lo : -(n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hj_hi : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.2
  intro u hu; dsimp only [riemannSubIcc, dualBaseIcc] at hu ⊢; rw [Set.mem_Icc] at hu ⊢
  have hu1 := (div_le_iff₀ hpN_pos).mp hu.1
  have hu2 := (le_div_iff₀ hpN_pos).mp hu.2
  refine ⟨?_, ?_⟩
  · rw [neg_le_iff_add_nonneg]
    have hmul : 0 ≤ (u + 1 / (2 * (p : ℝ))) * ((p : ℝ) * (2 * (n : ℝ) + 1)) := by
      have h1 : (1 / (2 * (p : ℝ))) * ((p : ℝ) * (2 * (n : ℝ) + 1)) = (2 * (n : ℝ) + 1) / 2 := by
        field_simp
      nlinarith
    exact nonneg_of_mul_nonneg_left hmul hpN_pos
  · rw [le_div_iff₀ (by positivity)]; nlinarith

private lemma setIntegral_dualBaseIcc_eq_sum_riemannSubIcc {p : ℕ} (hp : 2 ≤ p) (n : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u in dualBaseIcc p, f u ∂volume =
      ∑ j ∈ symmIntervalFinset n, ∫ u in riemannSubIcc p n j, f u ∂volume := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hpN_pos : (0 : ℝ) < (p : ℝ) * (2 * (n : ℝ) + 1) := mul_pos hp_pos hN_pos
  have hIco_eq : ∫ u in dualBaseIcc p, f u ∂volume =
      ∫ u in Set.Ico (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ))), f u ∂volume := by
    dsimp only [dualBaseIcc]; rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
  have hsub_eq : ∀ j : ℤ, ∫ u in riemannSubIcc p n j, f u ∂volume =
      ∫ u in riemannSubIco p n j, f u ∂volume := fun j ↦ by
    dsimp only [riemannSubIcc, riemannSubIco]; rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
  rw [hIco_eq]; simp_rw [hsub_eq]
  have hunion : (⋃ j ∈ symmIntervalFinset n, riemannSubIco p n j) =
      Set.Ico (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ))) := by
    ext u
    simp only [Set.mem_iUnion, mem_symmIntervalFinset_iff, riemannSubIco, Set.mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, hu1, hu2⟩
      have hj1' : -(n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hj2' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj2
      have hu1' := (div_le_iff₀ hpN_pos).mp hu1
      have hu2' := (lt_div_iff₀ hpN_pos).mp hu2
      refine ⟨?_, ?_⟩
      · rw [neg_le_iff_add_nonneg]
        have hmul : 0 ≤ (u + 1 / (2 * (p : ℝ))) * ((p : ℝ) * (2 * (n : ℝ) + 1)) := by
          have h1 : (1 / (2 * (p : ℝ))) * ((p : ℝ) * (2 * (n : ℝ) + 1)) =
              (2 * (n : ℝ) + 1) / 2 := by field_simp
          nlinarith
        exact nonneg_of_mul_nonneg_left hmul hpN_pos
      · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rintro ⟨hu1, hu2⟩
      have hu1' : -(2 * (n : ℝ) + 1) / 2 ≤ u * ((p : ℝ) * (2 * (n : ℝ) + 1)) := by
        have h1 : 0 ≤ (1 / (2 * (p : ℝ)) + u) * ((p : ℝ) * (2 * (n : ℝ) + 1)) :=
          mul_nonneg (by linarith) hpN_pos.le
        have h2 : (1 / (2 * (p : ℝ))) * ((p : ℝ) * (2 * (n : ℝ) + 1)) =
            (2 * (n : ℝ) + 1) / 2 := by field_simp
        linarith
      have hu2' : u * ((p : ℝ) * (2 * (n : ℝ) + 1)) < (2 * (n : ℝ) + 1) / 2 := by
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))).mp hu2
        nlinarith
      let x : ℝ := u * ((p : ℝ) * (2 * (n : ℝ) + 1)) + 1 / 2
      refine ⟨⌊x⌋, ⟨?_, ?_⟩, ?_, ?_⟩
      · have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
        have hbound : -(n : ℝ) - 1 < (⌊x⌋ : ℝ) := by dsimp only [x] at hlt; linarith
        have hint : -(n : ℤ) - 1 < ⌊x⌋ := by exact_mod_cast hbound
        omega
      · have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
        have hbound : (⌊x⌋ : ℝ) < (n : ℝ) + 1 := by dsimp only [x] at hle; linarith
        have hint : ⌊x⌋ < (n : ℤ) + 1 := by exact_mod_cast hbound
        omega
      · rw [div_le_iff₀ hpN_pos]; have := Int.floor_le x; dsimp only [x] at this; linarith
      · rw [lt_div_iff₀ hpN_pos]; have := Int.lt_floor_add_one x; dsimp only [x] at this; linarith
  have hdisj : (symmIntervalFinset n : Set ℤ).PairwiseDisjoint (riemannSubIco p n) := by
    intro j₁ _ j₂ _ hne
    change Disjoint (riemannSubIco p n j₁) (riemannSubIco p n j₂)
    rw [Set.disjoint_left]; intro u hu₁ hu₂
    dsimp only [riemannSubIco] at hu₁ hu₂; rw [Set.mem_Ico] at hu₁ hu₂
    have h1 := (div_le_iff₀ hpN_pos).mp hu₁.1
    have h2 := (lt_div_iff₀ hpN_pos).mp hu₁.2
    have h3 := (div_le_iff₀ hpN_pos).mp hu₂.1
    have h4 := (lt_div_iff₀ hpN_pos).mp hu₂.2
    have hlt1 : j₁ < j₂ + 1 := by exact_mod_cast (show (j₁ : ℝ) < (j₂ : ℝ) + 1 by linarith)
    have hlt2 : j₂ < j₁ + 1 := by exact_mod_cast (show (j₂ : ℝ) < (j₁ : ℝ) + 1 by linarith)
    omega
  have hbi : ∫ u in Set.Ico (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ))), f u ∂volume =
      ∫ u in ⋃ j ∈ symmIntervalFinset n, riemannSubIco p n j, f u ∂volume := by rw [hunion]
  have hbi_eq : ∫ u in ⋃ j ∈ symmIntervalFinset n, riemannSubIco p n j, f u ∂volume =
      ∑ j ∈ symmIntervalFinset n, ∫ u in riemannSubIco p n j, f u ∂volume :=
    integral_biUnion_finset (symmIntervalFinset n) (fun _ _ ↦ measurableSet_Ico) hdisj
      (fun _ _ ↦ hf.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
  rw [hbi, hbi_eq]

private lemma tendsto_midpoint_riemannSum_dualBaseIcc {p : ℕ} (hp : 2 ≤ p)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦
        (1 / ((p : ℝ) * (2 * (n : ℝ) + 1))) *
          ∑ j ∈ symmIntervalFinset n, f ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))))
      atTop (𝓝 (∫ u in dualBaseIcc p, f u ∂volume)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [Metric.tendsto_atTop]; intro ε hε
  have huc : UniformContinuousOn f (dualBaseIcc p) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε * (p : ℝ) / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (2 * (p : ℝ) * δ))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hpN_pos : (0 : ℝ) < (p : ℝ) * (2 * (n : ℝ) + 1) := mul_pos hp_pos hN_pos
  have hstep_lt : 1 / (2 * ((p : ℝ) * (2 * (n : ℝ) + 1))) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hn_real : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 := (div_lt_iff₀ (by positivity)).mp hN₀
    nlinarith
  rw [setIntegral_dualBaseIcc_eq_sum_riemannSubIcc hp n hf]
  have hterm_eq : ∀ j ∈ symmIntervalFinset n,
      (1 / ((p : ℝ) * (2 * (n : ℝ) + 1))) * f ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))) =
        ∫ _ in riemannSubIcc p n j, f ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))) ∂volume := by
    intro j _
    rw [setIntegral_const, Measure.real_def, riemannSubIcc, Real.volume_Icc,
      ENNReal.toReal_ofReal (by
        rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by linarith) hpN_pos.le),
      smul_eq_mul]
    congr 1; field_simp; ring
  have hsum_eq : (1 / ((p : ℝ) * (2 * (n : ℝ) + 1))) *
      ∑ j ∈ symmIntervalFinset n, f ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))) =
      ∑ j ∈ symmIntervalFinset n,
        ∫ _ in riemannSubIcc p n j, f ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))) ∂volume := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm_eq
  rw [Real.dist_eq, hsum_eq, ← Finset.sum_sub_distrib]
  have habs_le : |∑ j ∈ symmIntervalFinset n,
      ((∫ _ in riemannSubIcc p n j, f ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))) ∂volume) -
        ∫ u in riemannSubIcc p n j, f u ∂volume)| ≤
      ∑ j ∈ symmIntervalFinset n, (ε / (2 * (2 * (n : ℝ) + 1))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hmeas_sub : MeasurableSet (riemannSubIcc p n j) := measurableSet_Icc
    have hint1 : IntegrableOn (fun _ : ℝ ↦ f ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))))
        (riemannSubIcc p n j) volume :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hint2 : IntegrableOn f (riemannSubIcc p n j) volume := hf.continuousOn.integrableOn_Icc
    rw [← integral_sub hint1 hint2]
    refine abs_integral_le_integral_abs.trans ?_
    have hc_mem : (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) ∈ riemannSubIcc p n j := by
      dsimp only [riemannSubIcc]; rw [Set.mem_Icc]
      exact ⟨div_le_div_of_nonneg_right (by linarith) hpN_pos.le,
        div_le_div_of_nonneg_right (by linarith) hpN_pos.le⟩
    have hpt : ∀ u ∈ riemannSubIcc p n j,
        |f ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))) - f u| ≤ ε * (p : ℝ) / 2 := by
      intro u hu
      have hdist : dist ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1))) u < δ := by
        rw [Real.dist_eq]
        dsimp only [riemannSubIcc] at hu; rw [Set.mem_Icc] at hu
        have h1 : ((j : ℝ) - 1 / 2) / ((p : ℝ) * (2 * (n : ℝ) + 1)) =
            (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) -
              1 / (2 * ((p : ℝ) * (2 * (n : ℝ) + 1))) := by field_simp
        have h2 : ((j : ℝ) + 1 / 2) / ((p : ℝ) * (2 * (n : ℝ) + 1)) =
            (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) +
              1 / (2 * ((p : ℝ) * (2 * (n : ℝ) + 1))) := by field_simp
        have habs_le : |(j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) - u| ≤
            1 / (2 * ((p : ℝ) * (2 * (n : ℝ) + 1))) :=
          abs_sub_le_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact habs_le.trans_lt hstep_lt
      exact le_of_lt (hδ _ (riemannSubIcc_subset_dualBaseIcc hp n hj hc_mem) _
        (riemannSubIcc_subset_dualBaseIcc hp n hj hu) hdist)
    refine (setIntegral_mono_on (hint1.sub hint2).abs
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) hmeas_sub hpt).trans ?_
    rw [setIntegral_const, Measure.real_def, riemannSubIcc, Real.volume_Icc,
      ENNReal.toReal_ofReal (by
        rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by linarith) hpN_pos.le),
      smul_eq_mul]
    have hlen : (((j : ℝ) + 1 / 2) / ((p : ℝ) * (2 * (n : ℝ) + 1)) -
        ((j : ℝ) - 1 / 2) / ((p : ℝ) * (2 * (n : ℝ) + 1))) * (ε * (p : ℝ) / 2) =
        ε / (2 * (2 * (n : ℝ) + 1)) := by field_simp; ring
    exact hlen.le
  refine habs_le.trans_lt ?_
  rw [Finset.sum_const, card_symmIntervalFinset, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  have heq_half : ((2 : ℝ) * (n : ℝ) + 1) * (ε / (2 * (2 * (n : ℝ) + 1))) = ε / 2 := by
    field_simp
  rw [heq_half]; exact half_lt_self hε

private lemma summable_inv_one_add_int_sq :
    Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2)⁻¹ := by
  have hdom := Real.summable_abs_int_rpow one_lt_two
  refine summable_iff_vanishing_norm.mpr fun e he ↦ ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hdom e he
  refine ⟨insert 0 s, fun t hts ↦
    lt_of_le_of_lt ?_ (hs t (hts.mono_right (Finset.subset_insert _ _)))⟩
  have h0 : (0 : ℤ) ∉ t := fun h0 ↦ Finset.disjoint_left.mp hts h0 (Finset.mem_insert_self 0 s)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr fun h ↦ h0 (h ▸ hk))
  have hk2 : |(k : ℝ)| ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by rw [sq_abs]; linarith
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_abs.le, Real.rpow_natCast]
  exact inv_anti₀ (by positivity) hk2

private lemma tsum_inv_one_add_sub_sq_le (y : ℝ) :
    (∑' k : ℤ, (1 + ((k : ℝ) - y) ^ 2)⁻¹) ≤ 4 * (∑' m : ℤ, (1 + (m : ℝ) ^ 2)⁻¹) := by
  let e : ℤ ≃ ℤ := Equiv.addRight ⌊y⌋
  rw [← e.tsum_eq]
  have hterm : ∀ m : ℤ, (1 + ((e m : ℝ) - y) ^ 2)⁻¹ ≤ 4 * (1 + (m : ℝ) ^ 2)⁻¹ := by
    intro m
    have hfl1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have hfl2 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
    have he_cast : (e m : ℝ) = (m : ℝ) + (⌊y⌋ : ℝ) := by simp [e]
    rw [he_cast, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_or_gt m 0 with hm0 | hm1
    · have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      nlinarith [sq_nonneg ((m : ℝ) + 2 * ((⌊y⌋ : ℝ) - y))]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith [sq_nonneg ((m : ℝ) + 2 * ((⌊y⌋ : ℝ) - y))]
  rw [← tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm
    (summable_inv_one_add_int_sq.mul_left 4)).tsum_le_tsum
    hterm (summable_inv_one_add_int_sq.mul_left 4)

private lemma norm_schwartz_sub_sq_le_on_dualBaseIcc {p : ℕ} (hp : 2 ≤ p) (Y : 𝓢(ℝ, ℂ))
    {u : ℝ} (hu : u ∈ dualBaseIcc p) (k : ℤ) (y : ℝ) :
    ‖Y (u + (k : ℝ) - y)‖ ≤
      4 * (SchwartzMap.seminorm ℝ 0 0 Y + SchwartzMap.seminorm ℝ 2 0 Y) *
        (1 + ((k : ℝ) - y) ^ 2)⁻¹ := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  dsimp only [dualBaseIcc] at hu; rw [Set.mem_Icc] at hu
  have hu_abs : |u| ≤ 1 / 4 := by
    rw [abs_le]
    have h1 : (1 : ℝ) / (2 * (p : ℝ)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    exact ⟨by linarith, by linarith⟩
  set z : ℝ := u + (k : ℝ) - y
  have h0 := Y.norm_le_seminorm ℝ z
  have h2 : ‖z‖ ^ 2 * ‖Y z‖ ≤ SchwartzMap.seminorm ℝ 2 0 Y := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 2 0 Y z
  rw [Real.norm_eq_abs, sq_abs] at h2
  set S : ℝ := SchwartzMap.seminorm ℝ 0 0 Y + SchwartzMap.seminorm ℝ 2 0 Y
  have h1 : (1 + z ^ 2) * ‖Y z‖ ≤ S := by nlinarith
  have hquad : 1 + ((k : ℝ) - y) ^ 2 ≤ 4 * (1 + z ^ 2) := by
    have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp hu_abs]
    dsimp only [z]; nlinarith [sq_nonneg (2 * u + ((k : ℝ) - y))]
  have hinv : (1 + z ^ 2)⁻¹ ≤ 4 * (1 + ((k : ℝ) - y) ^ 2)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc ‖Y z‖
      = (1 + z ^ 2)⁻¹ * ((1 + z ^ 2) * ‖Y z‖) := by field_simp
    _ ≤ (4 * (1 + ((k : ℝ) - y) ^ 2)⁻¹) * S :=
        mul_le_mul hinv h1 (mul_nonneg (by positivity) (norm_nonneg _)) (by positivity)
    _ = 4 * S * (1 + ((k : ℝ) - y) ^ 2)⁻¹ := by ring

private lemma real_cauchy_schwarz_sq {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Integrable (fun y ↦ f₁ y ^ 2) volume)
    (hf₂ : Integrable (fun y ↦ f₂ y ^ 2) volume)
    (hf₁₂ : Integrable (fun y ↦ f₁ y * f₂ y) volume) :
    (∫ y, f₁ y * f₂ y ∂volume) ^ 2 ≤
      (∫ y, f₁ y ^ 2 ∂volume) * (∫ y, f₂ y ^ 2 ∂volume) := by
  set A : ℝ := ∫ y, f₁ y ^ 2 ∂volume
  set B : ℝ := ∫ y, f₁ y * f₂ y ∂volume
  set C : ℝ := ∫ y, f₂ y ^ 2 ∂volume
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · have hae0 : (fun y ↦ f₁ y ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf₁).mp hA0
    have hB0 : B = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with y hy
      have hf10 : f₁ y = 0 := sq_eq_zero_iff.mp hy
      simp [hf10]
    rw [hA0, hB0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    set t : ℝ := -B / A
    have hquad_nn : 0 ≤ ∫ y, (t ^ 2 * f₁ y ^ 2 + 2 * t * (f₁ y * f₂ y) + f₂ y ^ 2) ∂volume :=
      integral_nonneg fun y ↦ by
        have hsq : t ^ 2 * f₁ y ^ 2 + 2 * t * (f₁ y * f₂ y) + f₂ y ^ 2 =
            (t * f₁ y + f₂ y) ^ 2 := by ring
        rw [hsq]; exact sq_nonneg _
    rw [integral_add (f := fun y ↦ t ^ 2 * f₁ y ^ 2 + 2 * t * (f₁ y * f₂ y))
        (g := fun y ↦ f₂ y ^ 2) ((hf₁.const_mul (t ^ 2)).add (hf₁₂.const_mul (2 * t))) hf₂,
      integral_add (f := fun y ↦ t ^ 2 * f₁ y ^ 2) (g := fun y ↦ 2 * t * (f₁ y * f₂ y))
        (hf₁.const_mul (t ^ 2)) (hf₁₂.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hquad_nn
    change 0 ≤ t ^ 2 * A + 2 * t * B + C at hquad_nn
    have hident : (t ^ 2 * A + 2 * t * B + C) * A = A * C - B ^ 2 := by
      dsimp only [t]; field_simp; ring
    have hmul_nn : 0 ≤ A * C - B ^ 2 := by rw [← hident]; exact mul_nonneg hquad_nn hA_pos.le
    linarith

private lemma summable_inv_one_add_sub_sq (y : ℝ) :
    Summable fun k : ℤ ↦ (1 + ((k : ℝ) - y) ^ 2)⁻¹ := by
  let e : ℤ ≃ ℤ := Equiv.addRight ⌊y⌋
  rw [← e.summable_iff]
  have hterm : ∀ m : ℤ, (1 + ((e m : ℝ) - y) ^ 2)⁻¹ ≤ 4 * (1 + (m : ℝ) ^ 2)⁻¹ := by
    intro m
    have hfl1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have hfl2 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
    have he_cast : (e m : ℝ) = (m : ℝ) + (⌊y⌋ : ℝ) := by simp [e]
    rw [he_cast, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_or_gt m 0 with hm0 | hm1
    · have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      nlinarith [sq_nonneg ((m : ℝ) + 2 * ((⌊y⌋ : ℝ) - y))]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith [sq_nonneg ((m : ℝ) + 2 * ((⌊y⌋ : ℝ) - y))]
  exact Summable.of_nonneg_of_le
    (fun _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _))) hterm
    (summable_inv_one_add_int_sq.mul_left 4)

private lemma summable_integral_norm_sq_mul_inv {φ : ℝ → ℂ} (hφ_cont : Continuous φ)
    (hφ_sq_int : Integrable (fun y : ℝ ↦ ‖φ y‖ ^ 2) volume) :
    Summable fun k : ℤ ↦ ∫ y : ℝ, ‖φ y‖ ^ 2 * (1 + ((k : ℝ) - y) ^ 2)⁻¹ ∂volume := by
  let g : ℤ → ℝ → ℝ≥0∞ := fun k y ↦
    ENNReal.ofReal (‖φ y‖ ^ 2 * (1 + ((k : ℝ) - y) ^ 2)⁻¹)
  have hg_meas : ∀ k : ℤ, Measurable (g k) := fun k ↦
    Measurable.ennreal_ofReal (by fun_prop)
  have hton := lintegral_tsum (μ := volume) fun k ↦ (hg_meas k).aemeasurable
  have hbound_ton : (∑' k : ℤ, ∫⁻ y : ℝ, g k y) < ⊤ := by
    rw [← hton]
    have hpt_le : ∀ y : ℝ, (∑' k : ℤ, g k y) ≤
        ENNReal.ofReal (4 * (∑' m : ℤ, (1 + (m : ℝ) ^ 2)⁻¹)) *
          ENNReal.ofReal (‖φ y‖ ^ 2) := fun y ↦ by
      have hsumm_y : Summable fun k : ℤ ↦ ‖φ y‖ ^ 2 * (1 + ((k : ℝ) - y) ^ 2)⁻¹ :=
        (summable_inv_one_add_sub_sq y).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_y,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [tsum_mul_left, mul_comm (‖φ y‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (tsum_inv_one_add_sub_sq_le y) (sq_nonneg _)
    refine (lintegral_mono hpt_le).trans_lt ?_
    rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_sq_int.lintegral_lt_top
  refine (ENNReal.summable_toReal hbound_ton.ne).congr fun k ↦ ?_
  symm
  have hcont_k : Continuous fun y : ℝ ↦ ‖φ y‖ ^ 2 * (1 + ((k : ℝ) - y) ^ 2)⁻¹ :=
    Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ by positivity) hcont_k.aestronglyMeasurable]

private lemma exists_bernstein_dominant {h : ℝ → ℂ} (hh_int : Integrable h volume)
    (hh_mem : MemLp h 2 volume) {R : ℝ} (hR : 0 < R) (hsupp : ∀ x : ℝ, R < |x| → h x = 0) :
    ∃ B : ℤ → ℝ, Summable B ∧
      ∀ (p : ℕ), 2 ≤ p → ∀ {u : ℝ}, u ∈ dualBaseIcc p → ∀ (k : ℤ),
        ‖𝓕 h (u + (k : ℝ))‖ ^ 2 ≤ B k := by
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  let χ : ℝ → ℂ := fun x ↦ (b x : ℂ)
  have hχ_diff : ContDiff ℝ (⊤ : ℕ∞) χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχ_comp : HasCompactSupport χ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let X : 𝓢(ℝ, ℂ) := hχ_comp.toSchwartzMap hχ_diff
  let Y : 𝓢(ℝ, ℂ) := 𝓕 X
  have hX_inv : 𝓕⁻ Y = X := FourierTransform.fourierInv_fourier_eq X
  have hhX : ∀ x : ℝ, h x * X x = h x := fun x ↦ by
    by_cases hxR : |x| ≤ R
    · have hb1 : b x = 1 := b.one_of_mem_closedBall (by simpa [Real.dist_eq] using hxR)
      simp [X, hχ_comp.toSchwartzMap_toFun, χ, hb1]
    · push Not at hxR; simp [hsupp x hxR]
  have hconv_id : ∀ ξ : ℝ, 𝓕 h ξ = ∫ y : ℝ, 𝓕 h y * Y (ξ - y) ∂volume := by
    intro ξ
    let Yξ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun y : ℝ ↦ ξ - y)
      (by fun_prop) (Isometry.antilipschitzWith fun x y ↦ by
        simp only [edist_dist, dist_eq_norm, Real.norm_eq_abs,
          show ξ - x - (ξ - y) = -(x - y) by ring, abs_neg]) Y
    have hfour_Yξ : ∀ x : ℝ, (𝓕 (Yξ : ℝ → ℂ)) x =
        Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) * X x := fun x ↦ by
      rw [Real.fourier_real_eq_integral_exp_smul, ← hX_inv,
        congrFun (SchwartzMap.fourierInv_coe Y) x, Real.fourierInv_eq_fourier_neg,
        Real.fourier_real_eq_integral_exp_smul, ← integral_sub_left_eq_self _ volume ξ,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only
      have hYξ_val : (Yξ : ℝ → ℂ) (ξ - η) = Y η := by
        change Y (ξ - (ξ - η)) = Y η; rw [sub_sub_cancel]
      rw [hYξ_val, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hYξ_int : Integrable (Yξ : ℝ → ℂ) volume := Yξ.integrable
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hh_int hYξ_int
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • h x ∂volume
        = ∫ x : ℝ, h x • (𝓕 (Yξ : ℝ → ℂ)) x ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [hfour_Yξ x, smul_eq_mul, smul_eq_mul, mul_left_comm (h x), hhX x]
      _ = ∫ y : ℝ, 𝓕 h y * Y (ξ - y) ∂volume := by
          have hflip_inner : (innerₗ ℝ).flip = innerₗ ℝ :=
            LinearMap.ext₂ fun a b ↦ real_inner_comm a b
          have hflip' : ∫ ξ₁ : ℝ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) h ξ₁ *
              Yξ ξ₁ ∂volume =
              ∫ x : ℝ, h x * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (⇑Yξ) x
                ∂volume := by
            simpa only [smul_eq_mul, hflip_inner] using hflip
          simp_rw [Real.fourier_eq, smul_eq_mul]
          exact hflip'.symm
  have hfour_mem : MemLp (𝓕 h) 2 volume := hh_int.memLp_fourier_two hh_mem
  have hfour_cont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hh_int
  have hfour_sq_int : Integrable (fun y : ℝ ↦ ‖𝓕 h y‖ ^ 2) volume :=
    hfour_mem.integrable_norm_pow two_ne_zero
  set L₁ : ℝ := ∫ y : ℝ, ‖Y y‖ ∂volume
  have hL₁_nn : 0 ≤ L₁ := integral_nonneg fun _ ↦ norm_nonneg _
  set SY : ℝ := 4 * (SchwartzMap.seminorm ℝ 0 0 Y + SchwartzMap.seminorm ℝ 2 0 Y)
  have hSY_nn : 0 ≤ SY := by positivity
  let B : ℤ → ℝ := fun k ↦
    L₁ * SY * ∫ y : ℝ, ‖𝓕 h y‖ ^ 2 * (1 + ((k : ℝ) - y) ^ 2)⁻¹ ∂volume
  refine ⟨B, (summable_integral_norm_sq_mul_inv hfour_cont hfour_sq_int).mul_left (L₁ * SY), ?_⟩
  intro p hp u hu k
  have hnorm_le : ‖𝓕 h (u + (k : ℝ))‖ ≤
      ∫ y : ℝ, ‖𝓕 h y‖ * ‖Y (u + (k : ℝ) - y)‖ ∂volume := by
    rw [hconv_id (u + (k : ℝ))]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ norm_mul _ _)
  let f₁ : ℝ → ℝ := fun y ↦ ‖𝓕 h y‖ * Real.sqrt ‖Y (u + (k : ℝ) - y)‖
  let f₂ : ℝ → ℝ := fun y ↦ Real.sqrt ‖Y (u + (k : ℝ) - y)‖
  have hf₁₂_eq :
      (fun y ↦ f₁ y * f₂ y) = fun y ↦ ‖𝓕 h y‖ * ‖Y (u + (k : ℝ) - y)‖ := funext fun y ↦ by
    dsimp only [f₁, f₂]; rw [mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have hf₂_sq : (fun y ↦ f₂ y ^ 2) = fun y ↦ ‖Y (u + (k : ℝ) - y)‖ := funext fun y ↦
    Real.sq_sqrt (norm_nonneg _)
  have hf₁_sq :
      (fun y ↦ f₁ y ^ 2) = fun y ↦ ‖𝓕 h y‖ ^ 2 * ‖Y (u + (k : ℝ) - y)‖ := funext fun y ↦ by
    dsimp only [f₁]; rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have hY_int : Integrable (Y : ℝ → ℂ) volume := Y.integrable
  have hint_f₂_sq : Integrable (fun y ↦ f₂ y ^ 2) volume := by
    rw [hf₂_sq]
    exact hY_int.norm.comp_sub_left (u + (k : ℝ))
  have hint_f₁_sq : Integrable (fun y ↦ f₁ y ^ 2) volume := by
    rw [hf₁_sq]
    refine (hfour_sq_int.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 Y)
      ((Y.continuous.norm.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)).congr (ae_of_all _ fun y ↦ mul_comm _ _)
    dsimp only [Function.comp_def, Pi.sub_apply, id_eq]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact Y.norm_le_seminorm ℝ (u + (k : ℝ) - y)
  have hY_mem : MemLp (Y : ℝ → ℂ) 2 volume := Y.memLp 2 volume
  have hint_f₁₂ : Integrable (fun y ↦ f₁ y * f₂ y) volume := by
    rw [hf₁₂_eq]
    refine ((hfour_sq_int.add ((hY_mem.integrable_norm_pow two_ne_zero).comp_sub_left
      (u + (k : ℝ)))).const_mul (1 / 2)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖𝓕 h y‖ - ‖Y (u + (k : ℝ) - y)‖)]
  have hcs := real_cauchy_schwarz_sq hint_f₁_sq hint_f₂_sq hint_f₁₂
  rw [hf₁₂_eq, hf₁_sq, hf₂_sq] at hcs
  have hL₁_shift : (∫ y : ℝ, ‖Y (u + (k : ℝ) - y)‖ ∂volume) = L₁ :=
    integral_sub_left_eq_self (fun y ↦ ‖Y y‖) volume (u + (k : ℝ))
  have hdom_int : (∫ y : ℝ, ‖𝓕 h y‖ ^ 2 * ‖Y (u + (k : ℝ) - y)‖ ∂volume) ≤
      SY * ∫ y : ℝ, ‖𝓕 h y‖ ^ 2 * (1 + ((k : ℝ) - y) ^ 2)⁻¹ ∂volume := by
    rw [← integral_const_mul]
    have hcont_inv : Continuous fun y : ℝ ↦ (1 + ((k : ℝ) - y) ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun y ↦ by positivity
    refine integral_mono (hf₁_sq ▸ hint_f₁_sq)
      (((hfour_sq_int.bdd_mul hcont_inv.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((k : ℝ) - y)]))).congr
        (ae_of_all _ fun y ↦ mul_comm _ _)).const_mul SY)
      fun y ↦ ?_
    have hpt := norm_schwartz_sub_sq_le_on_dualBaseIcc hp Y hu k y
    calc ‖𝓕 h y‖ ^ 2 * ‖Y (u + (k : ℝ) - y)‖
        ≤ ‖𝓕 h y‖ ^ 2 * (SY * (1 + ((k : ℝ) - y) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hpt (sq_nonneg _)
      _ = SY * (‖𝓕 h y‖ ^ 2 * (1 + ((k : ℝ) - y) ^ 2)⁻¹) := by ring
  calc ‖𝓕 h (u + (k : ℝ))‖ ^ 2
      ≤ (∫ y : ℝ, ‖𝓕 h y‖ * ‖Y (u + (k : ℝ) - y)‖ ∂volume) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ (∫ y : ℝ, ‖𝓕 h y‖ ^ 2 * ‖Y (u + (k : ℝ) - y)‖ ∂volume) *
          (∫ y : ℝ, ‖Y (u + (k : ℝ) - y)‖ ∂volume) := hcs
    _ = L₁ * (∫ y : ℝ, ‖𝓕 h y‖ ^ 2 * ‖Y (u + (k : ℝ) - y)‖ ∂volume) := by
        rw [hL₁_shift, mul_comm]
    _ ≤ L₁ * (SY * ∫ y : ℝ, ‖𝓕 h y‖ ^ 2 * (1 + ((k : ℝ) - y) ^ 2)⁻¹ ∂volume) :=
        mul_le_mul_of_nonneg_left hdom_int hL₁_nn
    _ = B k := by dsimp only [B]; ring

end RiemannAndBernstein

/-! ### 2. Direct Plancherel isometry (Proposition 2.8) -/

section DirectIsometry

private lemma iUnion_vadd_periodSlice_ae_eq_of_periodic {Ω : Set ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hper : ∀ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ Ω =ᵐ[volume] Ω) :
    Ω =ᵐ[volume] ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hbad : volume (⋃ k : ℤ, (Ω \ (((k : ℝ) * (p : ℝ)) +ᵥ Ω)) ∪
      ((((k : ℝ) * (p : ℝ)) +ᵥ Ω) \ Ω)) = 0 :=
    measure_iUnion_null fun k ↦ by
      have h0 := ae_eq_set.mp (hper k)
      exact measure_union_null h0.2 h0.1
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun x ⟨hxΩ, hxU⟩ ↦ ?_) hbad,
    measure_mono_null (fun x ⟨hxU, hxΩ⟩ ↦ ?_) hbad⟩
  · let k : ℤ := ⌊x / (p : ℝ)⌋
    have hfl1 : (k : ℝ) ≤ x / (p : ℝ) := Int.floor_le _
    have hfl2 : x / (p : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hy0 : 0 ≤ x - (k : ℝ) * (p : ℝ) := by
      have := (le_div_iff₀ hp_pos).mp hfl1; linarith
    have hyp : x - (k : ℝ) * (p : ℝ) < (p : ℝ) := by
      have := (div_lt_iff₀ hp_pos).mp hfl2; linarith
    have hy_not : x - (k : ℝ) * (p : ℝ) ∉ Ω := fun hyΩ ↦ hxU
      (Set.mem_iUnion.mpr ⟨k, mem_vadd_iff.mpr (mem_periodSlice_iff.mpr ⟨hyΩ, hy0, hyp⟩)⟩)
    refine Set.mem_iUnion.mpr ⟨k, Or.inl ⟨hxΩ, fun hmem ↦ hy_not ?_⟩⟩
    obtain ⟨y, hyΩ, hyx⟩ := Set.mem_vadd_set.mp hmem; simp only [vadd_eq_add] at hyx
    convert hyΩ using 1; linarith
  · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    rw [mem_vadd_iff, mem_periodSlice_iff] at hxk
    exact Set.mem_iUnion.mpr ⟨k, Or.inr
      ⟨Set.mem_vadd_set.mpr ⟨x - (k : ℝ) * (p : ℝ), hxk.1, by simp [vadd_eq_add]⟩, hxΩ⟩⟩

private lemma approxDomain_ae_eq_inter_Ico {Ω : Set ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hcover : Ω =ᵐ[volume] ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) (n : ℕ) :
    approxDomain Ω p n =ᵐ[volume] Ω ∩ Set.Ico (-(n : ℝ) * (p : ℝ)) (((n : ℝ) + 1) * (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have heq : approxDomain Ω p n =
      (⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) ∩
        Set.Ico (-(n : ℝ) * (p : ℝ)) (((n : ℝ) + 1) * (p : ℝ)) := by
    ext x
    simp only [mem_approxDomain_iff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_vadd_set,
      mem_symmIntervalFinset_iff, mem_periodSlice_iff, Set.mem_Ico, vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨l, ⟨hl1, hl2⟩, y, ⟨hyΩ, hy0, hyp⟩, rfl⟩
      have hl1' : -(n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
      have hl2' : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl2
      exact ⟨⟨l, y, ⟨hyΩ, hy0, hyp⟩, rfl⟩, by nlinarith, by nlinarith⟩
    · rintro ⟨⟨k, y, ⟨hyΩ, hy0, hyp⟩, rfl⟩, hx1, hx2⟩
      have hk1 : -(n : ℝ) - 1 < (k : ℝ) := by nlinarith
      have hk2 : (k : ℝ) < (n : ℝ) + 1 := by nlinarith
      have hk1' : -(n : ℤ) - 1 < k := by exact_mod_cast hk1
      have hk2' : k < (n : ℤ) + 1 := by exact_mod_cast hk2
      exact ⟨k, ⟨by omega, by omega⟩, y, ⟨hyΩ, hy0, hyp⟩, rfl⟩
  rw [heq]
  exact hcover.symm.inter (ae_eq_set.mpr ⟨by simp, by simp⟩)

private lemma indicator_approxDomain_ae_eq_of_bdd_support {Ω : Set ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hcover : Ω =ᵐ[volume] ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p)
    {f : ℝ → ℂ} {R : ℝ} (hsupp : ∀ x : ℝ, R < |x| → Ω.indicator f x = 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (approxDomain Ω p n).indicator (Ω.indicator f) =ᵐ[volume] Ω.indicator f := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (R / (p : ℝ))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hRp : R ≤ (n : ℝ) * (p : ℝ) := by
    have h1 := (div_le_iff₀ hp_pos).mp hn₀
    have h2 : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hae_set := approxDomain_ae_eq_inter_Ico hp hcover n
  have h0 := ae_eq_set.mp hae_set
  refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0.1 h0.2))
  simp only [Set.mem_ofPred_eq] at hx
  by_cases hfx : Ω.indicator f x = 0
  · exfalso; apply hx; simp [hfx]
  · have hxΩ : x ∈ Ω := by by_contra hnΩ; exact hfx (Set.indicator_of_notMem hnΩ f)
    have hxR : |x| ≤ R := by by_contra hgt; push Not at hgt; exact hfx (hsupp x hgt)
    have hxI : x ∈ Set.Ico (-(n : ℝ) * (p : ℝ)) (((n : ℝ) + 1) * (p : ℝ)) := by
      rw [abs_le] at hxR; exact ⟨by nlinarith, by nlinarith⟩
    by_cases hxn : x ∈ approxDomain Ω p n
    · exact Or.inl ⟨hxn, fun h ↦ hx (by simp [hxn])⟩
    · exact Or.inr ⟨⟨hxΩ, hxI⟩, hxn⟩

private theorem prop_2_8_bdd_support {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {p : ℕ} (hp : 2 ≤ p)
    (hper : ∀ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ Ω =ᵐ[volume] Ω)
    (hslice : TilesSpaceBy (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ)))
    {f : ℝ → ℂ} (hf₁ : IntegrableOn f Ω volume) (hf₂ : MemLp f 2 (volume.restrict Ω))
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x : ℝ, R < |x| → Ω.indicator f x = 0) :
    MemLp (𝓕 (Ω.indicator f)) 2 (dualBandMeasure p) ∧
      ∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂dualBandMeasure p = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  set h : ℝ → ℂ := Ω.indicator f
  have hh_int : Integrable h volume := (integrable_indicator_iff hΩ).mpr hf₁
  have hh_mem : MemLp h 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hf₂
  have hh_four_vol : MemLp (𝓕 h) 2 volume := hh_int.memLp_fourier_two hh_mem
  have hh_four_cont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hh_int
  have hh_four_band : MemLp (𝓕 h) 2 (dualBandMeasure p) :=
    (hh_four_vol.smul_measure ENNReal.ofReal_ne_top).mono_measure (dualBandMeasure_le_smul_volume p)
  refine ⟨hh_four_band, ?_⟩
  have hcover := iUnion_vadd_periodSlice_ae_eq_of_periodic hp hper
  obtain ⟨n₀, hn₀⟩ := indicator_approxDomain_ae_eq_of_bdd_support hp hcover hsupp
  have hparseval : ∀ n ≥ n₀,
      ∫ x in Ω, ‖f x‖ ^ 2 ∂volume =
        (p : ℝ) * ∑' k : ℤ,
          (1 / ((p : ℝ) * (2 * (n : ℝ) + 1))) *
            ∑ j ∈ symmIntervalFinset n,
              ‖𝓕 h ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ))‖ ^ 2 := by
    intro n hn
    have hae_n := hn₀ n hn
    have hfour_n : ∀ ξ : ℝ, 𝓕 ((approxDomain Ω p n).indicator h) ξ = 𝓕 h ξ := fun ξ ↦
      Real.fourier_congr_ae hae_n ξ
    have hsp := (approxDomain_hasSetSpectrum hΩ hp hslice n).hasSpectralPairMeasure_diracComb
    have hh_int_n : IntegrableOn h (approxDomain Ω p n) volume := hh_int.integrableOn
    have hh_mem_n : MemLp h 2 (volume.restrict (approxDomain Ω p n)) :=
      hh_mem.mono_measure Measure.restrict_le_self
    have hpl := hsp.integral_norm_fourier_sq hh_int_n hh_mem_n
    have hvol_n : volume (approxDomain Ω p n) = ((2 * n + 1 : ℕ) : ℝ≥0∞) := by
      have hdisj : (symmIntervalFinset n : Set ℤ).PairwiseDisjoint
          fun l : ℤ ↦ ((l : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p := fun l₁ _ l₂ _ hne ↦ by
        change Disjoint (((l₁ : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p)
          (((l₂ : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p)
        rw [Set.disjoint_left]; intro x hx₁ hx₂
        obtain ⟨y₁, hy₁, rfl⟩ := Set.mem_vadd_set.mp hx₁
        obtain ⟨y₂, hy₂, heq⟩ := Set.mem_vadd_set.mp hx₂
        rw [mem_periodSlice_iff] at hy₁ hy₂; simp only [vadd_eq_add] at heq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by exact_mod_cast (show l₁ + 1 ≤ l₂ by omega)
          nlinarith
        · have : (l₂ : ℝ) + 1 ≤ (l₁ : ℝ) := by exact_mod_cast (show l₂ + 1 ≤ l₁ by omega)
          nlinarith
      rw [approxDomain_def, measure_biUnion_finset hdisj fun _ _ ↦
        (measurableSet_periodSlice hΩ p).const_vadd _]
      simp_rw [measure_vadd, volume_eq_one_of_tilesSpaceBy_int hslice]
      rw [Finset.sum_const, card_symmIntervalFinset, nsmul_eq_mul, mul_one]
    have hlhs : ∫ x in approxDomain Ω p n, ‖h x‖ ^ 2 ∂volume = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume := by
      rw [← integral_indicator (measurableSet_approxDomain hΩ p n), ← integral_indicator hΩ]
      refine integral_congr_ae ?_
      filter_upwards [hae_n] with x hx
      have hx_eq : h x = (approxDomain Ω p n).indicator h x := hx.symm
      by_cases hxn : x ∈ approxDomain Ω p n
      · rw [Set.indicator_of_mem hxn] at hx_eq
        rw [Set.indicator_of_mem hxn, ← hx_eq]
        dsimp only [h]; by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
      · rw [Set.indicator_of_notMem hxn] at hx_eq
        rw [Set.indicator_of_notMem hxn]
        dsimp only [h] at hx_eq ⊢
        by_cases hxΩ : x ∈ Ω
        · have hf0 : f x = 0 := by simpa [hxΩ] using hx_eq
          simp [hxΩ, hf0]
        · simp [hxΩ]
    rw [hlhs, integral_smul_measure, integral_norm_sq_diracComb (countable_approxSpectrum p n),
      smul_eq_mul, ENNReal.toReal_inv, hvol_n, ENNReal.toReal_natCast, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hpl
    simp_rw [hfour_n] at hpl
    let N : ℝ := 2 * (n : ℝ) + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    let specMap : symmIntervalFinset n × ℤ → ℝ :=
      fun jk ↦ (jk.1.1 : ℝ) / ((p : ℝ) * N) + (jk.2 : ℝ)
    have hinj : Function.Injective specMap := by
      rintro ⟨⟨j₁, hj₁⟩, k₁⟩ ⟨⟨j₂, hj₂⟩, k₂⟩ heq
      simp only [specMap] at heq; rw [mem_symmIntervalFinset_iff] at hj₁ hj₂
      have hpN : (p : ℝ) * N ≠ 0 := by positivity
      have hmul : (j₁ : ℝ) + (k₁ : ℝ) * ((p : ℝ) * N) = (j₂ : ℝ) + (k₂ : ℝ) * ((p : ℝ) * N) := by
        have h1 := congrArg (fun x : ℝ ↦ x * ((p : ℝ) * N)) heq
        field_simp at h1; linarith
      have hint : j₁ + k₁ * ((p : ℤ) * (2 * (n : ℤ) + 1)) =
          j₂ + k₂ * ((p : ℤ) * (2 * (n : ℤ) + 1)) := by
        have hN_cast : (N : ℝ) = ((2 * (n : ℤ) + 1 : ℤ) : ℝ) := by
          dsimp only [N]; push_cast; ring
        rw [hN_cast] at hmul; exact_mod_cast hmul
      have hM_ge : (2 * (n : ℤ) + 1 : ℤ) ≤ (p : ℤ) * (2 * (n : ℤ) + 1) := by nlinarith
      have hk_eq : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exfalso; have h1 : (1 : ℤ) ≤ k₂ - k₁ := by omega
          have h2 : (p : ℤ) * (2 * (n : ℤ) + 1) ≤
              (k₂ - k₁) * ((p : ℤ) * (2 * (n : ℤ) + 1)) := by nlinarith
          have h3 : j₁ - j₂ = (k₂ - k₁) * ((p : ℤ) * (2 * (n : ℤ) + 1)) := by linarith
          omega
        · rfl
        · exfalso; have h1 : (1 : ℤ) ≤ k₁ - k₂ := by omega
          have h2 : (p : ℤ) * (2 * (n : ℤ) + 1) ≤
              (k₁ - k₂) * ((p : ℤ) * (2 * (n : ℤ) + 1)) := by nlinarith
          have h3 : j₂ - j₁ = (k₁ - k₂) * ((p : ℤ) * (2 * (n : ℤ) + 1)) := by linarith
          omega
      exact Prod.ext (Subtype.ext (by rw [hk_eq] at hint; linarith)) hk_eq
    have hrange : Set.range specMap = approxSpectrum p n := by
      ext ξ; simp only [Set.mem_range, Prod.exists, Subtype.exists, specMap,
        mem_approxSpectrum_iff, N]
      exact ⟨fun ⟨j, hj, k, h⟩ ↦ ⟨j, hj, k, h.symm⟩, fun ⟨j, hj, k, h⟩ ↦ ⟨j, hj, k, h.symm⟩⟩
    let eSpec : symmIntervalFinset n × ℤ ≃ approxSpectrum p n :=
      (Equiv.ofInjective specMap hinj).trans (Equiv.subtypeEquivRight fun x ↦ by rw [← hrange])
    have hsumm_prod : Summable (fun jk : symmIntervalFinset n × ℤ ↦
        ‖𝓕 h (specMap jk)‖ ^ 2) := by
      have h0 : Summable fun x : approxSpectrum p n ↦ ‖𝓕 h x.1‖ ^ 2 := by
        by_contra hns
        have hts0 := tsum_eq_zero_of_not_summable hns
        rw [hts0, mul_zero] at hpl
        have hae_f0 : f =ᵐ[volume.restrict Ω] 0 := by
          have hae_sq0 : (fun x : ℝ ↦ ‖f x‖ ^ 2) =ᵐ[volume.restrict Ω] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
              (hf₂.integrable_norm_pow two_ne_zero)).mp hpl.symm
          filter_upwards [hae_sq0] with x hx
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
        have hae_h0 : h =ᵐ[volume] 0 := by
          change ∀ᵐ x ∂volume, h x = 0
          rw [ae_iff]
          have hsub : {x : ℝ | ¬ h x = 0} = {x : ℝ | ¬ f x = 0} ∩ Ω := by
            ext x; by_cases hxΩ : x ∈ Ω <;> simp [h, hxΩ]
          rw [hsub, ← Measure.restrict_apply' hΩ]; exact ae_iff.mp hae_f0
        have hfour_all0 : ∀ ξ : ℝ, 𝓕 h ξ = 0 := fun ξ ↦ by
          rw [Real.fourier_congr_ae hae_h0 ξ]; simp [Real.fourier_eq']
        exact hns (summable_zero.congr fun x ↦ by simp [hfour_all0 x.1])
      exact (eSpec.summable_iff).mpr h0
    have hpl' : ∫ x in Ω, ‖f x‖ ^ 2 ∂volume =
        (2 * (n : ℝ) + 1)⁻¹ * ∑' x : approxSpectrum p n, ‖𝓕 h x.1‖ ^ 2 := hpl.symm
    let eComm : ℤ × symmIntervalFinset n ≃ symmIntervalFinset n × ℤ := Equiv.prodComm _ _
    have hsumm_comm : Summable fun kj : ℤ × symmIntervalFinset n ↦
        ‖𝓕 h (specMap (eComm kj))‖ ^ 2 :=
      hsumm_prod.comp_injective eComm.injective
    rw [hpl', ← eSpec.tsum_eq, ← eComm.tsum_eq]
    change (2 * (n : ℝ) + 1)⁻¹ * ∑' c : ℤ × symmIntervalFinset n, ‖𝓕 h (specMap (eComm c))‖ ^ 2 = _
    rw [hsumm_comm.tsum_prod' fun k ↦ hsumm_comm.prod_factor k]
    have hinner : ∀ k : ℤ,
        (∑' j : symmIntervalFinset n, ‖𝓕 h (specMap (eComm (k, j)))‖ ^ 2) =
          ∑ j ∈ symmIntervalFinset n,
            ‖𝓕 h ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ))‖ ^ 2 := fun k ↦ by
      simp only [eComm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, specMap]
      rw [tsum_fintype, Finset.sum_coe_sort (symmIntervalFinset n)
        (fun j : ℤ ↦ ‖𝓕 h ((j : ℝ) / ((p : ℝ) * N) + (k : ℝ))‖ ^ 2)]
    simp_rw [hinner, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; field_simp
  obtain ⟨B, hB_summ, hB_bound⟩ := exists_bernstein_dominant hh_int hh_mem hR hsupp
  let F : ℕ → ℤ → ℝ := fun n k ↦
    (1 / ((p : ℝ) * (2 * (n : ℝ) + 1))) *
      ∑ j ∈ symmIntervalFinset n,
        ‖𝓕 h ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ))‖ ^ 2
  have hdom_bound : ∀ (n : ℕ) (k : ℤ), ‖F n k‖ ≤ B k := by
    intro n k
    have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hpN_pos : (0 : ℝ) < (p : ℝ) * (2 * (n : ℝ) + 1) := mul_pos hp_pos hN_pos
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    have hsum_le : (∑ j ∈ symmIntervalFinset n,
        ‖𝓕 h ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ))‖ ^ 2) ≤
        (2 * (n : ℝ) + 1) * B k := by
      have hterm_le : ∀ j ∈ symmIntervalFinset n,
          ‖𝓕 h ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ))‖ ^ 2 ≤ B k := fun j hj ↦ by
        refine hB_bound p hp ?_ k
        have hc_mem : (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) ∈ riemannSubIcc p n j := by
          dsimp only [riemannSubIcc]; rw [Set.mem_Icc]
          exact ⟨div_le_div_of_nonneg_right (by linarith) hpN_pos.le,
            div_le_div_of_nonneg_right (by linarith) hpN_pos.le⟩
        exact riemannSubIcc_subset_dualBaseIcc hp n hj hc_mem
      calc _ ≤ ∑ _j ∈ symmIntervalFinset n, B k := Finset.sum_le_sum hterm_le
        _ = ((2 * n + 1 : ℕ) : ℝ) * B k := by
              rw [Finset.sum_const, card_symmIntervalFinset, nsmul_eq_mul]
        _ = (2 * (n : ℝ) + 1) * B k := by push_cast; ring
    have hB_nn : 0 ≤ B k := by
      have h0 := hB_bound p hp (by
        dsimp only [dualBaseIcc]; rw [Set.mem_Icc]
        exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩) k
      exact (sq_nonneg _).trans h0
    calc (1 / ((p : ℝ) * (2 * (n : ℝ) + 1))) *
          ∑ j ∈ symmIntervalFinset n,
            ‖𝓕 h ((j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ))‖ ^ 2
        ≤ (1 / ((p : ℝ) * (2 * (n : ℝ) + 1))) * ((2 * (n : ℝ) + 1) * B k) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B k / (p : ℝ) := by field_simp
      _ ≤ B k / 1 := div_le_div_of_nonneg_left hB_nn zero_lt_one
          (by exact_mod_cast (by omega : 1 ≤ p))
      _ = B k := div_one _
  have hlim_k : ∀ k : ℤ, Tendsto (fun n : ℕ ↦ F n k) atTop
      (𝓝 (∫ u in dualBaseIcc p, ‖𝓕 h (u + (k : ℝ))‖ ^ 2 ∂volume)) := fun k ↦
    tendsto_midpoint_riemannSum_dualBaseIcc hp
      ((hh_four_cont.norm.pow 2).comp (continuous_id.add continuous_const))
  have htend_tsum := tendsto_tsum_of_dominated_convergence
    hB_summ hlim_k (Eventually.of_forall hdom_bound)
  have htend_const : Tendsto (fun n : ℕ ↦ (p : ℝ) * ∑' k : ℤ, F n k) atTop
      (𝓝 (∫ x in Ω, ‖f x‖ ^ 2 ∂volume)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ hparseval n hn⟩)
  have heq_limit : (p : ℝ) * ∑' k : ℤ, ∫ u in dualBaseIcc p, ‖𝓕 h (u + (k : ℝ))‖ ^ 2 ∂volume =
      ∫ x in Ω, ‖f x‖ ^ 2 ∂volume :=
    tendsto_nhds_unique (htend_tsum.const_mul (p : ℝ)) htend_const
  rw [dualBandMeasure_def, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hp_pos.le,
    setIntegral_dualBandSet_eq_tsum hp ((hh_four_vol.integrable_norm_pow two_ne_zero).integrableOn),
    heq_limit]

/-- **Proposition 2.8 (measurable `pℤ`-periodic tile case)** (`\label{iso}`): if `Ω ⊆ ℝ` is
measurable, `pℤ`-invariant a.e., and its slice `Ω ∩ [0, p)` tiles `ℝ` by `ℤ` (`2 ≤ p`), then
`f ↦ 𝓕 (Ω.indicator f)` maps `L¹(Ω) ∩ L²(Ω)` isometrically into `L²(dualBandMeasure p)`. -/
theorem prop_2_8_measurable {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {p : ℕ} (hp : 2 ≤ p)
    (hper : ∀ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ Ω =ᵐ[volume] Ω)
    (hslice : TilesSpaceBy (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ)))
    {f : ℝ → ℂ} (hf₁ : IntegrableOn f Ω volume) (hf₂ : MemLp f 2 (volume.restrict Ω)) :
    MemLp (𝓕 (Ω.indicator f)) 2 (dualBandMeasure p) ∧
      ∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂dualBandMeasure p = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume := by
  have hind_int : Integrable (Ω.indicator f) volume := (integrable_indicator_iff hΩ).mpr hf₁
  have hind_mem : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hf₂
  have hfour_vol : MemLp (𝓕 (Ω.indicator f)) 2 volume := hind_int.memLp_fourier_two hind_mem
  have hfour_band : MemLp (𝓕 (Ω.indicator f)) 2 (dualBandMeasure p) :=
    (hfour_vol.smul_measure ENNReal.ofReal_ne_top).mono_measure (dualBandMeasure_le_smul_volume p)
  refine ⟨hfour_band, ?_⟩
  let fn : ℕ → ℝ → ℂ := fun N ↦ (Metric.closedBall (0 : ℝ) (N + 1)).indicator f
  have hfn_int : ∀ N : ℕ, IntegrableOn (fn N) Ω volume := fun N ↦
    hf₁.indicator measurableSet_closedBall
  have hfn_mem : ∀ N : ℕ, MemLp (fn N) 2 (volume.restrict Ω) := fun N ↦
    have hcb : MeasurableSet (Metric.closedBall (0 : ℝ) (N + 1)) := measurableSet_closedBall
    MemLp.indicator hcb.nullMeasurableSet hf₂
  have hfn_pl : ∀ N : ℕ,
      ∫ t, ‖𝓕 (Ω.indicator (fn N)) t‖ ^ 2 ∂dualBandMeasure p =
        ∫ x in Ω, ‖fn N x‖ ^ 2 ∂volume := fun N ↦
    (prop_2_8_bdd_support hΩ hp hper hslice (hfn_int N) (hfn_mem N)
      (by positivity : (0 : ℝ) < (N : ℝ) + 1) fun x hx ↦ by
        have hx_not : x ∉ Metric.closedBall (0 : ℝ) (N + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith
        by_cases hxΩ : x ∈ Ω <;> simp [fn, hxΩ, hx_not]).2
  let R : Lp ℂ 2 volume →L[ℝ] Lp ℂ 2 (dualBandMeasure p) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (dualBandMeasure_le_smul_volume p)
  let T : Lp ℂ 2 (volume.restrict Ω) → Lp ℂ 2 (dualBandMeasure p) :=
    R ∘ ⇑(Lp.fourierTransformₗᵢ ℝ ℂ) ∘ ⇑(extendZeroLp hΩ)
  have hT_cont : Continuous T :=
    R.continuous.comp
      ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (extendZeroLp hΩ).continuous)
  have hac : dualBandMeasure p ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
    le_zero_iff.mp ((dualBandMeasure_le_smul_volume p s).trans (by simp [hs0]))
  have hT_ae : ∀ {g : ℝ → ℂ} (hg₁ : IntegrableOn g Ω volume)
      (hg₂ : MemLp g 2 (volume.restrict Ω)),
      (T (hg₂.toLp g) : ℝ → ℂ) =ᵐ[dualBandMeasure p] 𝓕 (Ω.indicator g) := by
    intro g hg₁ hg₂
    have hg_ind1 : Integrable (Ω.indicator g) volume := (integrable_indicator_iff hΩ).mpr hg₁
    have hg_ind2 : MemLp (Ω.indicator g) 2 volume :=
      (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hg₂
    have hext : extendZeroLp hΩ (hg₂.toLp g) = hg_ind2.toLp (Ω.indicator g) := by
      apply Lp.ext
      refine (coeFn_extendZeroLp hΩ (hg₂.toLp g)).trans ?_
      have h1 : Ω.indicator ((hg₂.toLp g : ℝ → ℂ)) =ᵐ[volume] Ω.indicator g := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {x : ℝ | ¬ Ω.indicator ((hg₂.toLp g : ℝ → ℂ)) x = Ω.indicator g x} =
            {x : ℝ | ¬ (hg₂.toLp g : ℝ → ℂ) x = g x} ∩ Ω := by
          ext x; by_cases hx : x ∈ Ω <;> simp [hx]
        rw [hsub, ← Measure.restrict_apply' hΩ]; exact ae_iff.mp hg₂.coeFn_toLp
      exact h1.trans hg_ind2.coeFn_toLp.symm
    change (R (𝓕 (extendZeroLp hΩ (hg₂.toLp g))) : ℝ → ℂ) =ᵐ[_] _
    rw [hext]
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (dualBandMeasure_le_smul_volume p) _).trans
      (ae_iff.mpr (hac (ae_iff.mp (hg_ind1.coeFn_fourier_toLp hg_ind2))))
  have hfn_tend : Tendsto (fun N : ℕ ↦ (hfn_mem N).toLp (fn N)) atTop (𝓝 (hf₂.toLp f)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have htend0 : Tendsto (fun N : ℕ ↦ ∫ x in Ω, ‖f x - fn N x‖ ^ 2 ∂volume)
        atTop (𝓝 (∫ _ in Ω, (0 : ℝ) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
        (fun N ↦ ((continuous_pow 2).comp_aestronglyMeasurable
          (continuous_norm.comp_aestronglyMeasurable (hf₂.aestronglyMeasurable.sub
            (hfn_mem N).aestronglyMeasurable))))
        (hf₂.integrable_norm_pow two_ne_zero)
        (fun N ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall (0 : ℝ) (N + 1) <;> simp [fn, hx])
        (ae_of_all _ fun x ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.mem_atTop (Nat.ceil ‖x‖)] with N hN
          have hx : x ∈ Metric.closedBall (0 : ℝ) (N + 1) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (Nat.le_ceil ‖x‖).trans (by exact_mod_cast (by omega : Nat.ceil ‖x‖ ≤ N + 1))
          simp [fn, hx])
    rw [integral_zero] at htend0
    obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp htend0).2 (ε ^ 2) (sq_pos_of_pos hε)).exists
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hmono : (∫ x in Ω, ‖f x - fn N x‖ ^ 2 ∂volume) ≤
        ∫ x in Ω, ‖f x - fn N₀ x‖ ^ 2 ∂volume := by
      refine integral_mono ((hf₂.sub (hfn_mem N)).integrable_norm_pow two_ne_zero)
        ((hf₂.sub (hfn_mem N₀)).integrable_norm_pow two_ne_zero) fun x ↦ ?_
      by_cases hx₀ : x ∈ Metric.closedBall (0 : ℝ) (N₀ + 1)
      · have hxN : x ∈ Metric.closedBall (0 : ℝ) (N + 1) :=
          Metric.closedBall_subset_closedBall (by exact_mod_cast (by omega : N₀ + 1 ≤ N + 1)) hx₀
        simp [fn, hx₀, hxN]
      · by_cases hxN : x ∈ Metric.closedBall (0 : ℝ) (N + 1) <;> simp [fn, hx₀, hxN]
    have hdist_sq : dist ((hfn_mem N).toLp (fn N)) (hf₂.toLp f) ^ 2 =
        ∫ x in Ω, ‖f x - fn N x‖ ^ 2 ∂volume := by
      rw [dist_comm, dist_eq_norm, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      change Complex.reCLM (∫ x in Ω, ⟪((hf₂.toLp f - (hfn_mem N).toLp (fn N) :
        Lp ℂ 2 (volume.restrict Ω)) : ℝ → ℂ) x, _⟫_ℂ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hf₂.toLp f) ((hfn_mem N).toLp (fn N)),
        hf₂.coeFn_toLp, (hfn_mem N).coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3, Complex.reCLM_apply, RCLike.inner_apply,
        RCLike.mul_conj]; norm_cast
    nlinarith [dist_nonneg (x := (hfn_mem N).toLp (fn N)) (y := hf₂.toLp f)]
  have hsq_eq : ∀ {g : ℝ → ℂ} (hg₁ : IntegrableOn g Ω volume)
      (hg₂ : MemLp g 2 (volume.restrict Ω)),
      ‖T (hg₂.toLp g)‖ ^ 2 = ∫ t, ‖𝓕 (Ω.indicator g) t‖ ^ 2 ∂dualBandMeasure p ∧
      ‖hg₂.toLp g‖ ^ 2 = ∫ x in Ω, ‖g x‖ ^ 2 ∂volume := by
    intro g hg₁ hg₂
    refine ⟨?_, ?_⟩
    · rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      change Complex.reCLM (∫ t, ⟪(T (hg₂.toLp g) : ℝ → ℂ) t,
        (T (hg₂.toLp g) : ℝ → ℂ) t⟫_ℂ ∂dualBandMeasure p) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_; filter_upwards [hT_ae hg₁ hg₂] with t ht
      rw [ht, Complex.reCLM_apply, RCLike.inner_apply, RCLike.mul_conj]; norm_cast
    · rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      change Complex.reCLM (∫ x in Ω, ⟪(hg₂.toLp g : ℝ → ℂ) x, (hg₂.toLp g : ℝ → ℂ) x⟫_ℂ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_; filter_upwards [hg₂.coeFn_toLp] with x hx
      rw [hx, Complex.reCLM_apply, RCLike.inner_apply, RCLike.mul_conj]; norm_cast
  have hlim_L : Tendsto (fun N : ℕ ↦ ‖T ((hfn_mem N).toLp (fn N))‖ ^ 2) atTop
      (𝓝 (‖T (hf₂.toLp f)‖ ^ 2)) :=
    ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp
      (hT_cont.continuousAt.tendsto.comp hfn_tend)
  have hlim_R : Tendsto (fun N : ℕ ↦ ‖(hfn_mem N).toLp (fn N)‖ ^ 2) atTop
      (𝓝 (‖hf₂.toLp f‖ ^ 2)) :=
    ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp hfn_tend
  have hlim_eq : Tendsto (fun N : ℕ ↦ ‖T ((hfn_mem N).toLp (fn N))‖ ^ 2) atTop
      (𝓝 (‖hf₂.toLp f‖ ^ 2)) :=
    hlim_R.congr fun N ↦ by
      rw [(hsq_eq (hfn_int N) (hfn_mem N)).1, (hsq_eq (hfn_int N) (hfn_mem N)).2, hfn_pl N]
  rw [← (hsq_eq hf₁ hf₂).1, ← (hsq_eq hf₁ hf₂).2]
  exact tendsto_nhds_unique hlim_L hlim_eq

/-- **Proposition 2.8** (`\label{iso}`): if `Ω ⊆ ℝ` is open and tiles `ℝ` by `{0, 1, ..., p - 1}`
(`2 ≤ p`), then for every `f ∈ L¹(Ω) ∩ L²(Ω)`, `𝓕 (Ω.indicator f) ∈ L²(dualBandMeasure p)` and
`∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂(dualBandMeasure p) = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume`. -/
theorem prop_2_8 {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p))
    {f : ℝ → ℂ} (hf₁ : IntegrableOn f Ω volume) (hf₂ : MemLp f 2 (volume.restrict Ω)) :
    MemLp (𝓕 (Ω.indicator f)) 2 (dualBandMeasure p) ∧
      ∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂dualBandMeasure p = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume :=
  prop_2_8_measurable hopen.measurableSet hp (prop_2_5_i hopen hp htile)
    (prop_2_5_iii_tiles hopen hp htile) hf₁ hf₂

/-- **Proposition 2.8 (compactly supported smooth case)** (`\label{iso}`): for an open set
`Ω ⊆ ℝ` tiling `ℝ` by `{0, ..., p - 1}` (`2 ≤ p`) and any smooth compactly supported function
`φ : ℝ → ℂ` with `tsupport φ ⊆ Ω`, `∫ t, ‖𝓕 φ t‖ ^ 2 ∂(dualBandMeasure p) =
∫ x in Ω, ‖φ x‖ ^ 2`. -/
theorem prop_2_8_compact_smooth {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) {φ : ℝ → ℂ}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hcomp : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ω) :
    MemLp (𝓕 φ) 2 (dualBandMeasure p) ∧
      ∫ t, ‖𝓕 φ t‖ ^ 2 ∂dualBandMeasure p = ∫ x in Ω, ‖φ x‖ ^ 2 ∂volume := by
  have hind : Ω.indicator φ = φ := Set.indicator_eq_self.mpr ((subset_tsupport φ).trans hsupp)
  have h := prop_2_8 hopen hp htile
    (hsmooth.continuous.integrable_of_hasCompactSupport hcomp).integrableOn
    ((hsmooth.continuous.memLp_of_hasCompactSupport hcomp).mono_measure Measure.restrict_le_self)
  rwa [hind] at h

end DirectIsometry

end Papers.arxiv_2510_23754
