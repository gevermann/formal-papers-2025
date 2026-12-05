module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Tenenbaum, "On measure estimates
   arising from Hausdorff distance convergence", arXiv:2511.23039 (v1),
   https://arxiv.org/abs/2511.23039. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.PeriodicSchrodinger
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Connected.Clopen
public import Papers.arxiv_2511_23039.Fattening

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Periodic Schrödinger Approximations, Spectral Covers, and Limit-Periodic Witnesses

Formalization of Corollary 1.2 and Section 3 (lines 264–368) of Lior Tenenbaum, *"On measure
estimates arising from Hausdorff distance convergence"* (`HausMeasSub1.tex`,
`arXiv:2511.23039v1`), over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

- Periodicity stabilizer and band fattenings: `exists_isPeriodicWith_iff_finiteIndex`,
  `fattening_indexed_iUnion_Icc`, `fattening_spectrum_periodicSchrodinger`,
  `tendsto_measure_periodic_band_fattening`, `tendsto_measure_toReal_periodic_band_fattening`.
- Connected-component Lebesgue convergence:
  `tendsto_volume_real_of_connectedComponents_mul_hausdorffDist`,
  `tendsto_volume_of_connectedComponents_mul_hausdorffDist`,
  `volume_eq_of_tendsto_of_connectedComponents_mul_hausdorffDist`,
  `volume_real_eq_of_tendsto_of_connectedComponents_mul_hausdorffDist`.
- Krüger bandwidth bound and spectral covers: `bandMax_sub_bandMin_le_four_pi`, `IsDiamCover`,
  `isDiamCover_def`, `isDiamCover_iff`, `periodic_band_cover_of_spectrum`,
  `bloch_eigenvalue_cover_of_spectrum`.
- Strong aperiodicity and fiber eigenvalue measure approximation: `IsStronglyAperiodic`,
  `isStronglyAperiodic_def`, `isStronglyAperiodic_iff`,
  `isStronglyAperiodic_iff_potentialStabilizer_eq_bot`, `tendsto_period_atTop_of_sot`,
  `tendsto_measure_bloch_eigenvalue_fattening`,
  `tendsto_measure_toReal_bloch_eigenvalue_fattening`,
  `exists_tendsto_measure_bloch_eigenvalue_fattening`,
  `exists_tendsto_measure_toReal_bloch_eigenvalue_fattening`.
- Self-adjoint spectral Hausdorff stability and 2-adic limit-periodic ruler witness:
  `hausdorffDist_spectrum_selfAdjoint_le`, `discreteSchrodinger_sub_norm_le`, `rulerPotential`,
  `rulerPotential_def`, `rulerPotentialLp`, `rulerPotentialLp_apply`,
  `isStronglyAperiodic_rulerPotential`, `rulerApproxPotential`, `rulerApproxPotential_def`,
  `isPeriodicWith_rulerApproxPotential`, `norm_discreteSchrodinger_rulerApprox_sub_le`,
  `tendsto_measure_rulerPotential_band_fattening`,
  `tendsto_measure_rulerPotential_bloch_eigenvalue_fattening`.

## Source correspondence

`HausMeasSub1.tex` (`arXiv:2511.23039v1`): Equation (3.1)
(`exists_isPeriodicWith_iff_finiteIndex`); Equation (3.2)
(`fattening_indexed_iUnion_Icc`, `fattening_spectrum_periodicSchrodinger`); Corollary 1.2
(`tendsto_measure_periodic_band_fattening`); Corollary 3.1
(`tendsto_volume_of_connectedComponents_mul_hausdorffDist`,
`volume_eq_of_tendsto_of_connectedComponents_mul_hausdorffDist`); Proposition 3.2 and Equation
(3.4) (`bandMax_sub_bandMin_le_four_pi`); Lemma 3.3 (`IsDiamCover`,
`periodic_band_cover_of_spectrum`, `bloch_eigenvalue_cover_of_spectrum`); strong aperiodicity
(lines 352–353, `IsStronglyAperiodic`, `isStronglyAperiodic_iff_potentialStabilizer_eq_bot`);
Proposition 3.4 (`exists_tendsto_measure_bloch_eigenvalue_fattening`). See `README.md`
(`## Formalization Notes`) for minor typographical notes.
-/

@[expose] public section

namespace Papers.arxiv_2511_23039

open Filter MeasureTheory Metric PeriodicSchrodinger Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Periodicity Stabilizer and Band Fattenings -/

section BandFattening

/-- A real potential on `ℤ^d` is periodic with some positive period vector iff its translational
stabilizer has finite index in `ℤ^d`. -/
theorem exists_isPeriodicWith_iff_finiteIndex {d : ℕ} (V : (Fin d → ℤ) → ℝ) :
    (∃ p : Fin d → ℕ, IsPeriodicWith V p) ↔ (potentialStabilizer V).FiniteIndex := by
  refine ⟨fun ⟨_, hV⟩ ↦ finiteIndex_potentialStabilizer hV, fun hfin ↦ ?_⟩
  have : Finite ((Fin d → ℤ) ⧸ potentialStabilizer V) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  have hdir : ∀ j : Fin d, ∃ q : ℕ, 0 < q ∧ (q : ℤ) • coordUnit d j ∈ potentialStabilizer V := by
    intro j
    let f : ℕ → (Fin d → ℤ) ⧸ potentialStabilizer V :=
      fun k ↦ QuotientAddGroup.mk ((k : ℤ) • coordUnit d j)
    obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hdiff : ∀ {m n : ℕ}, m < n →
        f m = f n → ∃ q : ℕ, 0 < q ∧ (q : ℤ) • coordUnit d j ∈ potentialStabilizer V := by
      intro m n hmn hfeq
      refine ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
      have hmem := QuotientAddGroup.eq.mp hfeq
      have hvec : -((m : ℤ) • coordUnit d j) + (n : ℤ) • coordUnit d j =
          ((n - m : ℕ) : ℤ) • coordUnit d j := by
        rw [Nat.cast_sub hmn.le, sub_smul, neg_add_eq_sub]
      rwa [← hvec]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hdiff hlt hfab
    · exact hdiff hgt hfab.symm
  choose p hp_pos hp_mem using hdir
  exact ⟨p, (isPeriodicWith_iff_mem_potentialStabilizer V p).mpr ⟨hp_pos, hp_mem⟩⟩

private lemma fattening_Icc {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) :
    fattening δ (Set.Icc a b) = Set.Icc (a - δ) (b + δ) := by
  ext x; simp only [mem_fattening_iff, mem_Icc, Real.dist_eq]; constructor
  · rintro ⟨y, ⟨hya, hyb⟩, hxy⟩; rw [abs_le] at hxy; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hx1⟩; rcases le_total x a with hxa | hax
    · exact ⟨a, ⟨le_rfl, hab⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rcases le_total x b with hxb | hbx
      · exact ⟨x, ⟨hax, hxb⟩, by simpa using hδ⟩
      · exact ⟨b, ⟨hab, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma fattening_iUnion {X ι : Type*} [MetricSpace X] (δ : ℝ) (S : ι → Set X) :
    fattening δ (⋃ i, S i) = ⋃ i, fattening δ (S i) := by
  ext x; simp only [mem_fattening_iff, mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, ha⟩, hxa⟩ ↦ ⟨i, a, ha, hxa⟩, fun ⟨i, a, ha, hxa⟩ ↦ ⟨a, ⟨i, ha⟩, hxa⟩⟩

/-- For nonempty closed intervals `[a i, b i]` and `0 ≤ δ`, the `δ`-fattening of `⋃ i, [a i, b i]`
equals `⋃ i, [a i - δ, b i + δ]`. -/
theorem fattening_indexed_iUnion_Icc {ι : Type*} (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    fattening δ (⋃ i, Set.Icc (a i) (b i)) = ⋃ i, Set.Icc (a i - δ) (b i + δ) := by
  rw [fattening_iUnion]; exact iUnion_congr fun i ↦ fattening_Icc (hab i) hδ

/-- For `0 ≤ δ`, the `δ`-fattening of the real spectrum of a periodic discrete Schrödinger operator
is the union of the `δ`-fattened spectral bands `[bandMin i - δ, bandMax i + δ]`. -/
theorem fattening_spectrum_periodicSchrodinger {d : ℕ} {V : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ}
    (hV : IsPeriodicWith V p) {δ : ℝ} (hδ : 0 ≤ δ) :
    fattening δ (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V hV))) =
      ⋃ i : Fin (Fintype.card (Cell p)), Set.Icc (bandMin V p i - δ) (bandMax V p i + δ) := by
  rw [spectrum_real_discreteSchrodinger_eq_iUnion_bands hV]
  exact fattening_indexed_iUnion_Icc (bandMin V p) (bandMax V p) (bandMin_le_bandMax V p) hδ

/-- For any locally finite Borel measure `μ` on `ℝ`, if periodic discrete Schrödinger operators
approximate `H_V` in spectral Hausdorff distance `δ_n → 0`, then the `μ`-measures of the
`δ_n`-fattened spectral bands converge to `μ (spectrum ℝ (discreteSchrodinger V))`. -/
theorem tendsto_measure_periodic_band_fattening {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (V_seq : ℕ → (Fin d → ℤ) → ℝ)
    (p_seq : ℕ → Fin d → ℕ) (hper : ∀ n, IsPeriodicWith (V_seq n) (p_seq n))
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
        (spectrum ℝ (discreteSchrodinger V))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ (⋃ i : Fin (Fintype.card (Cell (p_seq n))),
      Set.Icc
        (bandMin (V_seq n) (p_seq n) i - Metric.hausdorffDist
          (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
          (spectrum ℝ (discreteSchrodinger V)))
        (bandMax (V_seq n) (p_seq n) i + Metric.hausdorffDist
          (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
          (spectrum ℝ (discreteSchrodinger V)))))
      atTop (𝓝 (μ (spectrum ℝ (discreteSchrodinger V)))) := by
  have hmain := tendsto_measure_fattening_set (μ := μ)
    (fun n ↦ isCompact_spectrum_real_discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)))
    (fun n ↦ spectrum_real_discreteSchrodinger_nonempty (periodicPotentialLp (V_seq n) (hper n)))
    (isCompact_spectrum_real_discreteSchrodinger V)
    (spectrum_real_discreteSchrodinger_nonempty V) h_tendsto
  exact hmain.congr fun n ↦ congrArg μ
    (fattening_spectrum_periodicSchrodinger (hper n) Metric.hausdorffDist_nonneg)

/-- Real-valued `.toReal` version of `tendsto_measure_periodic_band_fattening`. -/
theorem tendsto_measure_toReal_periodic_band_fattening {d : ℕ}
    (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (V_seq : ℕ → (Fin d → ℤ) → ℝ) (p_seq : ℕ → Fin d → ℕ)
    (hper : ∀ n, IsPeriodicWith (V_seq n) (p_seq n))
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
        (spectrum ℝ (discreteSchrodinger V))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ (⋃ i : Fin (Fintype.card (Cell (p_seq n))),
      Set.Icc
        (bandMin (V_seq n) (p_seq n) i - Metric.hausdorffDist
          (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
          (spectrum ℝ (discreteSchrodinger V)))
        (bandMax (V_seq n) (p_seq n) i + Metric.hausdorffDist
          (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
          (spectrum ℝ (discreteSchrodinger V))))).toReal)
      atTop (𝓝 (μ (spectrum ℝ (discreteSchrodinger V))).toReal) := by
  have hmain := tendsto_measure_toReal_fattening_set (μ := μ)
    (fun n ↦ isCompact_spectrum_real_discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)))
    (fun n ↦ spectrum_real_discreteSchrodinger_nonempty (periodicPotentialLp (V_seq n) (hper n)))
    (isCompact_spectrum_real_discreteSchrodinger V)
    (spectrum_real_discreteSchrodinger_nonempty V) h_tendsto
  exact hmain.congr fun n ↦ congrArg (fun s ↦ (μ s).toReal)
    (fattening_spectrum_periodicSchrodinger (hper n) Metric.hausdorffDist_nonneg)

end BandFattening

/-! ### Connected-Component Lebesgue Measure Convergence -/

section ConnectedComponentsVolume

private lemma volume_fattening_le_of_finite_connectedComponents {K : Set ℝ} (hK : IsCompact K)
    (hfin : Finite (ConnectedComponents ↥K)) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real K ≤ volume.real (fattening δ K) ∧
      volume.real (fattening δ K) ≤
        volume.real K + 2 * (Nat.card (ConnectedComponents ↥K) : ℝ) * δ := by
  let _ := Fintype.ofFinite (ConnectedComponents ↥K)
  let comp : ConnectedComponents ↥K → Set ℝ :=
    fun c ↦ Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
  let a : ConnectedComponents ↥K → ℝ := fun c ↦ sInf (comp c)
  let b : ConnectedComponents ↥K → ℝ := fun c ↦ sSup (comp c)
  have hcomp_eq : ∀ c, comp c = Set.Icc (a c) (b c) := fun c ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hpre : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x :=
      connectedComponents_preimage_singleton
    have hcl : IsClosed (comp (ConnectedComponents.mk x)) :=
      (hK.isClosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp
        (hpre ▸ isClosed_connectedComponent)
    have hconn : IsConnected (comp (ConnectedComponents.mk x)) :=
      (hpre ▸ isConnected_connectedComponent).image Subtype.val
        continuous_subtype_val.continuousOn
    have hsub : comp (ConnectedComponents.mk x) ⊆ K := Subtype.coe_image_subset K _
    exact eq_Icc_csInf_csSup_of_connected_bdd_closed hconn (hK.bddBelow.mono hsub)
      (hK.bddAbove.mono hsub) hcl
  have hcomp_le : ∀ c, a c ≤ b c := fun c ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hx : (x : ℝ) ∈ comp (ConnectedComponents.mk x) := ⟨x, rfl, rfl⟩
    have hsub : comp (ConnectedComponents.mk x) ⊆ K := Subtype.coe_image_subset K _
    exact (csInf_le (hK.bddBelow.mono hsub) hx).trans (le_csSup (hK.bddAbove.mono hsub) hx)
  have hunion : (⋃ c, comp c) = K := by
    ext x; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_, ⟨c, rfl⟩, y, _, rfl⟩; exact y.2
    · exact mem_iUnion.mpr ⟨ConnectedComponents.mk ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩
  have hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (comp c₁) (comp c₂) := fun c₁ c₂ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases hx₁ with ⟨y₁, hy₁, rfl⟩; rcases hx₂ with ⟨y₂, hy₂, heq⟩
      obtain rfl : y₂ = y₁ := Subtype.ext heq
      exact hne ((mem_singleton_iff.mp hy₁).symm.trans (mem_singleton_iff.mp hy₂))
  have hmeas : ∀ c, MeasurableSet (comp c) := fun c ↦ by
    rw [hcomp_eq c]; exact measurableSet_Icc
  have hvolK : volume K = ∑ c : ConnectedComponents ↥K, ENNReal.ofReal (b c - a c) := by
    calc volume K = volume (⋃ c, comp c) := by rw [hunion]
      _ = ∑ c : ConnectedComponents ↥K, volume (comp c) := by
        rw [measure_iUnion hdisj hmeas, tsum_fintype]
      _ = ∑ c : ConnectedComponents ↥K, ENNReal.ofReal (b c - a c) :=
        Finset.sum_congr rfl fun c _ ↦ by rw [hcomp_eq c, Real.volume_Icc]
  have hfatt_eq : fattening δ K =
      ⋃ c : ConnectedComponents ↥K, Set.Icc (a c - δ) (b c + δ) := by
    calc fattening δ K = fattening δ (⋃ c, comp c) := by rw [hunion]
      _ = ⋃ c, fattening δ (comp c) := fattening_iUnion δ comp
      _ = ⋃ c : ConnectedComponents ↥K, Set.Icc (a c - δ) (b c + δ) :=
        iUnion_congr fun c ↦ by rw [hcomp_eq c, fattening_Icc (hcomp_le c) hδ]
  have hvolF : volume (fattening δ K) ≤
      volume K + ENNReal.ofReal (2 * (Nat.card (ConnectedComponents ↥K) : ℝ) * δ) := by
    rw [hfatt_eq]
    refine (measure_iUnion_fintype_le volume _).trans_eq ?_
    have hterm : ∀ c, volume (Set.Icc (a c - δ) (b c + δ)) =
        ENNReal.ofReal (b c - a c) + ENNReal.ofReal (2 * δ) := fun c ↦ by
      rw [Real.volume_Icc, show b c + δ - (a c - δ) = (b c - a c) + 2 * δ by ring]
      exact ENNReal.ofReal_add (sub_nonneg.mpr (hcomp_le c)) (by positivity)
    simp_rw [hterm, Finset.sum_add_distrib, ← hvolK, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [show (Nat.card (ConnectedComponents ↥K) : ℝ) * (2 * δ) =
      2 * (Nat.card (ConnectedComponents ↥K) : ℝ) * δ by ring]
  have hK_fin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hF_fin : volume (fattening δ K) ≠ ⊤ := (isCompact_fattening hK hδ).measure_lt_top.ne
  refine ⟨measureReal_mono (subset_fattening hδ K) hF_fin, ?_⟩
  simpa only [measureReal_def, ENNReal.toReal_add hK_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (Nat.card (ConnectedComponents ↥K) : ℝ) * δ)]
    using ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK_fin, ENNReal.ofReal_ne_top⟩) hvolF

/-- If nonempty compact subsets `A n ⊆ ℝ` each have finitely many connected components
`q_n = Nat.card (ConnectedComponents ↥(A n))` and `q_n * d_H(A n, A_inf) → 0`, then
`volume.real (A n) → volume.real A_inf`. -/
theorem tendsto_volume_real_of_connectedComponents_mul_hausdorffDist
    {A : ℕ → Set ℝ} {A_inf : Set ℝ} (hA : ∀ n, IsCompact (A n))
    (hAne : ∀ n, (A n).Nonempty) (hA_inf : IsCompact A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Finite (ConnectedComponents ↥(A n)))
    (h_tendsto : Tendsto (fun n ↦ (Nat.card (ConnectedComponents ↥(A n)) : ℝ) *
      Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (A n)) atTop (𝓝 (volume.real A_inf)) := by
  have hcard_ge_one : ∀ n, (1 : ℝ) ≤ (Nat.card (ConnectedComponents ↥(A n)) : ℝ) := fun n ↦ by
    have _ := hfin n
    have _ : Nonempty ↥(A n) := (hAne n).to_subtype
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := ConnectedComponents ↥(A n)))
  have hd_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto
      (fun _ ↦ Metric.hausdorffDist_nonneg) fun n ↦
        le_mul_of_one_le_left Metric.hausdorffDist_nonneg (hcard_ge_one n)
  have hfatt :=
    tendsto_measure_toReal_fattening_set (μ := volume) hA hAne hA_inf hA_inf_ne hd_tendsto
  have h_two : Tendsto (fun n ↦ 2 * ((Nat.card (ConnectedComponents ↥(A n)) : ℝ) *
      Metric.hausdorffDist (A n) A_inf)) atTop (𝓝 0) := by
    simpa using h_tendsto.const_mul (2 : ℝ)
  have hdiff : Tendsto (fun n ↦ volume.real (fattening (Metric.hausdorffDist (A n) A_inf) (A n)) -
      volume.real (A n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_two
      (fun n ↦ ?_) (fun n ↦ ?_)
    · exact sub_nonneg.mpr (volume_fattening_le_of_finite_connectedComponents (hA n) (hfin n)
        (Metric.hausdorffDist_nonneg (s := A n) (t := A_inf))).1
    · have hle := (volume_fattening_le_of_finite_connectedComponents (hA n) (hfin n)
        (Metric.hausdorffDist_nonneg (s := A n) (t := A_inf))).2
      linarith
  have hsub : Tendsto (fun n ↦
      volume.real (fattening (Metric.hausdorffDist (A n) A_inf) (A n)) -
        (volume.real (fattening (Metric.hausdorffDist (A n) A_inf) (A n)) - volume.real (A n)))
      atTop (𝓝 (volume.real A_inf)) := by
    simpa only [measureReal_def, sub_zero] using hfatt.sub hdiff
  exact hsub.congr fun n ↦ by ring

/-- If nonempty compact subsets `A n ⊆ ℝ` each have finitely many connected components
`q_n = Nat.card (ConnectedComponents ↥(A n))` and `q_n * d_H(A n, A_inf) → 0`, then
`volume (A n) → volume A_inf`. -/
theorem tendsto_volume_of_connectedComponents_mul_hausdorffDist
    {A : ℕ → Set ℝ} {A_inf : Set ℝ} (hA : ∀ n, IsCompact (A n))
    (hAne : ∀ n, (A n).Nonempty) (hA_inf : IsCompact A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Finite (ConnectedComponents ↥(A n)))
    (h_tendsto : Tendsto (fun n ↦ (Nat.card (ConnectedComponents ↥(A n)) : ℝ) *
      Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume (A n)) atTop (𝓝 (volume A_inf)) := by
  have h_enn := ENNReal.tendsto_ofReal
    (tendsto_volume_real_of_connectedComponents_mul_hausdorffDist hA hAne hA_inf hA_inf_ne hfin
      h_tendsto)
  rw [measureReal_def, ENNReal.ofReal_toReal hA_inf.measure_lt_top.ne] at h_enn
  exact h_enn.congr fun n ↦ ENNReal.ofReal_toReal (hA n).measure_lt_top.ne

/-- If nonempty compact subsets `A n ⊆ ℝ` have finitely many connected components `q_n`,
`volume (A n) → L`, and `q_n * d_H(A n, A_inf) → 0`, then `volume A_inf = L`. -/
theorem volume_eq_of_tendsto_of_connectedComponents_mul_hausdorffDist
    {A : ℕ → Set ℝ} {A_inf : Set ℝ} {L : ℝ≥0∞} (hA : ∀ n, IsCompact (A n))
    (hAne : ∀ n, (A n).Nonempty) (hA_inf : IsCompact A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Finite (ConnectedComponents ↥(A n)))
    (hL : Tendsto (fun n ↦ volume (A n)) atTop (𝓝 L))
    (h_tendsto : Tendsto (fun n ↦ (Nat.card (ConnectedComponents ↥(A n)) : ℝ) *
      Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0)) :
    volume A_inf = L :=
  tendsto_nhds_unique
    (tendsto_volume_of_connectedComponents_mul_hausdorffDist hA hAne hA_inf hA_inf_ne hfin
      h_tendsto)
    hL

/-- Real-valued version of `volume_eq_of_tendsto_of_connectedComponents_mul_hausdorffDist`. -/
theorem volume_real_eq_of_tendsto_of_connectedComponents_mul_hausdorffDist
    {A : ℕ → Set ℝ} {A_inf : Set ℝ} {L : ℝ} (hA : ∀ n, IsCompact (A n))
    (hAne : ∀ n, (A n).Nonempty) (hA_inf : IsCompact A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Finite (ConnectedComponents ↥(A n)))
    (hL : Tendsto (fun n ↦ volume.real (A n)) atTop (𝓝 L))
    (h_tendsto : Tendsto (fun n ↦ (Nat.card (ConnectedComponents ↥(A n)) : ℝ) *
      Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0)) :
    volume.real A_inf = L :=
  tendsto_nhds_unique
    (tendsto_volume_real_of_connectedComponents_mul_hausdorffDist hA hAne hA_inf hA_inf_ne hfin
      h_tendsto)
    hL

end ConnectedComponentsVolume

/-! ### Krüger Bandwidth Bound and Spectral Covers -/

section SpectralCovers

/-- Krüger's periodic spectral bandwidth bound: each Floquet band width is at most
`∑ j, 4 * π / p j`. Holds for any positive period vector `p` (in particular under
`IsPeriodicWith V p`). -/
theorem bandMax_sub_bandMin_le_four_pi {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (hp : ∀ j, 0 < p j) (i : Fin (Fintype.card (Cell p))) :
    bandMax V p i - bandMin V p i ≤ ∑ j : Fin d, 4 * Real.pi / (p j : ℝ) := by
  refine (bandMax_sub_bandMin_le V p hp i).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (Nat.cast_nonneg (p j))

/-- A family `C : ι → Set X` is an `η`-diameter cover (`η`-cover) of `E` if it covers `E` and
every member has metric diameter at most `η`. -/
def IsDiamCover {X : Type*} [MetricSpace X] (E : Set X) {ι : Type*} (C : ι → Set X)
    (η : ℝ) : Prop :=
  (E ⊆ ⋃ i, C i) ∧ ∀ i, Metric.diam (C i) ≤ η

/-- Definitional unfolding of `IsDiamCover`. -/
theorem isDiamCover_def {X : Type*} [MetricSpace X] (E : Set X) {ι : Type*} (C : ι → Set X)
    (η : ℝ) :
    IsDiamCover E C η = ((E ⊆ ⋃ i, C i) ∧ ∀ i, Metric.diam (C i) ≤ η) := rfl

/-- Characterization of `IsDiamCover`. -/
@[simp, grind =]
theorem isDiamCover_iff {X : Type*} [MetricSpace X] (E : Set X) {ι : Type*} (C : ι → Set X)
    (η : ℝ) :
    IsDiamCover E C η ↔ (E ⊆ ⋃ i, C i) ∧ ∀ i, Metric.diam (C i) ≤ η := Iff.rfl

private lemma hausdorffDist_blochFloquetEigenvalue_range_le {d : ℕ} {V : (Fin d → ℤ) → ℝ}
    {p : Fin d → ℕ} (hV : IsPeriodicWith V p) {θ : Fin d → ℝ} (hθ : θ ∈ unitCubeIco d) :
    Metric.hausdorffDist
        (Set.range (blochFloquetEigenvalue V p θ))
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V hV))) ≤
      ∑ j : Fin d, 4 * Real.pi / (p j : ℝ) := by
  have hr : 0 ≤ ∑ j : Fin d, 4 * Real.pi / (p j : ℝ) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (Nat.cast_nonneg _)
  refine Metric.hausdorffDist_le_of_mem_dist hr (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨blochFloquetEigenvalue V p θ i, ?_, by simpa using hr⟩
    rw [spectrum_real_discreteSchrodinger_eq_iUnion_bands hV, mem_iUnion]
    refine ⟨i, ?_⟩
    rw [← image_blochFloquetEigenvalue_unitCubeIco_eq_Icc]
    exact ⟨θ, hθ, rfl⟩
  · rw [spectrum_real_discreteSchrodinger_eq_iUnion_bands hV, mem_iUnion] at hy
    obtain ⟨i, hyi⟩ := hy
    have hlam : blochFloquetEigenvalue V p θ i ∈ Set.Icc (bandMin V p i) (bandMax V p i) := by
      rw [← image_blochFloquetEigenvalue_unitCubeIco_eq_Icc]; exact ⟨θ, hθ, rfl⟩
    refine ⟨blochFloquetEigenvalue V p θ i, ⟨i, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_le]
    have hbw := bandMax_sub_bandMin_le_four_pi V p hV.1 i
    exact ⟨by linarith [hyi.1, hlam.2], by linarith [hyi.2, hlam.1]⟩

/-- First spectral cover: for `H := discreteSchrodinger V` and periodic approximation
`H_per := discreteSchrodinger (periodicPotentialLp V_per hV)` at distance `δ := d_H(spec H_per,
spec H)` and bandwidth bound `r := ∑ j, 4π / p j`, the `δ`-fattening of `spec H_per` equals the
union of the `δ`-fattened spectral bands and forms a `(2 * δ + r)`-diameter cover of `spec H`. -/
theorem periodic_band_cover_of_spectrum {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤)
    {V_per : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ} (hV : IsPeriodicWith V_per p) :
    fattening (Metric.hausdorffDist
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
        (spectrum ℝ (discreteSchrodinger V)))
      (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV))) =
      ⋃ i : Fin (Fintype.card (Cell p)),
        Set.Icc
          (bandMin V_per p i - Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
            (spectrum ℝ (discreteSchrodinger V)))
          (bandMax V_per p i + Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
            (spectrum ℝ (discreteSchrodinger V))) ∧
      IsDiamCover (spectrum ℝ (discreteSchrodinger V))
        (fun i : Fin (Fintype.card (Cell p)) ↦
          Set.Icc
            (bandMin V_per p i - Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
              (spectrum ℝ (discreteSchrodinger V)))
            (bandMax V_per p i + Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
              (spectrum ℝ (discreteSchrodinger V))))
        (2 * Metric.hausdorffDist
          (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
          (spectrum ℝ (discreteSchrodinger V)) + ∑ j : Fin d, 4 * Real.pi / (p j : ℝ)) := by
  set δ := Metric.hausdorffDist
    (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
    (spectrum ℝ (discreteSchrodinger V))
  have hδ : 0 ≤ δ := Metric.hausdorffDist_nonneg
  have hfatt := fattening_spectrum_periodicSchrodinger hV hδ
  refine ⟨hfatt, ?_, fun i ↦ ?_⟩
  · rw [← hfatt]
    exact subset_fattening_of_hausdorffDist_le
      (isCompact_spectrum_real_discreteSchrodinger (periodicPotentialLp V_per hV))
      (spectrum_real_discreteSchrodinger_nonempty (periodicPotentialLp V_per hV))
      (spectrum_real_discreteSchrodinger_nonempty V)
      (isCompact_spectrum_real_discreteSchrodinger V).isBounded le_rfl
  · have hle : bandMin V_per p i - δ ≤ bandMax V_per p i + δ := by
      linarith [bandMin_le_bandMax V_per p i]
    rw [Real.diam_Icc hle]
    linarith [bandMax_sub_bandMin_le_four_pi V_per p hV.1 i]

private lemma fattening_spectrum_blochFloquetMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (θ : Fin d → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    fattening η (spectrum ℝ (blochFloquetMatrix V p θ)) =
      ⋃ i : Fin (Fintype.card (Cell p)),
        Set.Icc (blochFloquetEigenvalue V p θ i - η) (blochFloquetEigenvalue V p θ i + η) := by
  have hrange : Set.range (blochFloquetEigenvalue V p θ) =
      ⋃ i : Fin (Fintype.card (Cell p)),
        Set.Icc (blochFloquetEigenvalue V p θ i) (blochFloquetEigenvalue V p θ i) := by
    ext lam; simp [eq_comm]
  rw [spectrum_real_blochFloquetMatrix_eq_range_blochFloquetEigenvalue, hrange]
  exact fattening_indexed_iUnion_Icc _ _ (fun _ ↦ le_rfl) hη

/-- Second spectral cover (fiber eigenvalue form): for `θ ∈ [0, 1)^d`, with
`δ := d_H(spec H_per, spec H)` and `r := ∑ j, 4π / p j`, the `(r + δ)`-fattening of the fiber
matrix spectrum `spectrum ℝ (blochFloquetMatrix V_per p θ)` equals the union of the intervals
`[λ_i(θ) - (δ + r), λ_i(θ) + (δ + r)]`, contains `fattening δ (spectrum ℝ H_per)`, and forms a
`2 * (δ + r)`-diameter cover of `spectrum ℝ H`. -/
theorem bloch_eigenvalue_cover_of_spectrum {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤)
    {V_per : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ} (hV : IsPeriodicWith V_per p)
    {θ : Fin d → ℝ} (hθ : θ ∈ unitCubeIco d) :
    fattening
        ((∑ j : Fin d, 4 * Real.pi / (p j : ℝ)) +
          Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
            (spectrum ℝ (discreteSchrodinger V)))
        (spectrum ℝ (blochFloquetMatrix V_per p θ)) =
      (⋃ i : Fin (Fintype.card (Cell p)),
        Set.Icc
          (blochFloquetEigenvalue V_per p θ i -
            (Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
              (spectrum ℝ (discreteSchrodinger V)) +
              ∑ j : Fin d, 4 * Real.pi / (p j : ℝ)))
          (blochFloquetEigenvalue V_per p θ i +
            (Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
              (spectrum ℝ (discreteSchrodinger V)) +
              ∑ j : Fin d, 4 * Real.pi / (p j : ℝ)))) ∧
      fattening
          (Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
            (spectrum ℝ (discreteSchrodinger V)))
          (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV))) ⊆
        fattening
          ((∑ j : Fin d, 4 * Real.pi / (p j : ℝ)) +
            Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
              (spectrum ℝ (discreteSchrodinger V)))
          (spectrum ℝ (blochFloquetMatrix V_per p θ)) ∧
      IsDiamCover (spectrum ℝ (discreteSchrodinger V))
        (fun i : Fin (Fintype.card (Cell p)) ↦
          Set.Icc
            (blochFloquetEigenvalue V_per p θ i -
              (Metric.hausdorffDist
                (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
                (spectrum ℝ (discreteSchrodinger V)) +
                ∑ j : Fin d, 4 * Real.pi / (p j : ℝ)))
            (blochFloquetEigenvalue V_per p θ i +
              (Metric.hausdorffDist
                (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
                (spectrum ℝ (discreteSchrodinger V)) +
                ∑ j : Fin d, 4 * Real.pi / (p j : ℝ))))
        (2 * (Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
            (spectrum ℝ (discreteSchrodinger V)) +
          ∑ j : Fin d, 4 * Real.pi / (p j : ℝ))) := by
  set δ := Metric.hausdorffDist
    (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV)))
    (spectrum ℝ (discreteSchrodinger V))
  set r := ∑ j : Fin d, 4 * Real.pi / (p j : ℝ)
  have hδ : 0 ≤ δ := Metric.hausdorffDist_nonneg
  have hr : 0 ≤ r := Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (Nat.cast_nonneg _)
  have hfatt_θ : fattening (r + δ) (spectrum ℝ (blochFloquetMatrix V_per p θ)) =
      ⋃ i : Fin (Fintype.card (Cell p)),
        Set.Icc (blochFloquetEigenvalue V_per p θ i - (δ + r))
          (blochFloquetEigenvalue V_per p θ i + (δ + r)) := by
    rw [add_comm r δ]
    exact fattening_spectrum_blochFloquetMatrix V_per p θ (add_nonneg hδ hr)
  have hsub : fattening δ (spectrum ℝ (discreteSchrodinger (periodicPotentialLp V_per hV))) ⊆
      fattening (r + δ) (spectrum ℝ (blochFloquetMatrix V_per p θ)) := by
    rw [fattening_spectrum_periodicSchrodinger hV hδ, hfatt_θ]
    refine iUnion_mono fun i ↦ ?_
    have hlam : blochFloquetEigenvalue V_per p θ i ∈
        Set.Icc (bandMin V_per p i) (bandMax V_per p i) := by
      rw [← image_blochFloquetEigenvalue_unitCubeIco_eq_Icc]; exact ⟨θ, hθ, rfl⟩
    have hbw : bandMax V_per p i - bandMin V_per p i ≤ r :=
      bandMax_sub_bandMin_le_four_pi V_per p hV.1 i
    exact Icc_subset_Icc (by linarith [hlam.2]) (by linarith [hlam.1])
  refine ⟨hfatt_θ, hsub, ?_, fun i ↦ ?_⟩
  · rw [← hfatt_θ]
    exact (subset_fattening_of_hausdorffDist_le
      (isCompact_spectrum_real_discreteSchrodinger (periodicPotentialLp V_per hV))
      (spectrum_real_discreteSchrodinger_nonempty (periodicPotentialLp V_per hV))
      (spectrum_real_discreteSchrodinger_nonempty V)
      (isCompact_spectrum_real_discreteSchrodinger V).isBounded le_rfl).trans hsub
  · have hle : blochFloquetEigenvalue V_per p θ i - (δ + r) ≤
        blochFloquetEigenvalue V_per p θ i + (δ + r) := by linarith
    rw [Real.diam_Icc hle]; ring_nf; rfl

end SpectralCovers

/-! ### Strong Aperiodicity and Numerical Eigenvalue Approximation -/

section StrongAperiodicity

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_frequently_eq_of_frequently_mem_finset {β : Type*} (s : Finset β)
    {f : ℕ → β} (hf : ∃ᶠ n in atTop, f n ∈ s) : ∃ q ∈ s, ∃ᶠ n in atTop, f n = q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hf
  | insert a s ha ih =>
    simp only [Finset.mem_insert, Filter.frequently_or_distrib] at hf
    rcases hf with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨q, hqs, hfq⟩ := ih h
      exact ⟨q, Finset.mem_insert_of_mem hqs, hfq⟩

/-- A potential `V : ℤ^d → ℝ` is strongly aperiodic if no nonzero lattice translation fixes `V`. -/
def IsStronglyAperiodic {d : ℕ} (V : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ m : Fin d → ℤ, m ≠ 0 → ∃ n : Fin d → ℤ, V (n + m) ≠ V n

/-- Definitional unfolding of `IsStronglyAperiodic`. -/
theorem isStronglyAperiodic_def {d : ℕ} (V : (Fin d → ℤ) → ℝ) :
    IsStronglyAperiodic V = (∀ m : Fin d → ℤ, m ≠ 0 → ∃ n : Fin d → ℤ, V (n + m) ≠ V n) := rfl

/-- Characterization of `IsStronglyAperiodic`. -/
@[simp, grind =]
theorem isStronglyAperiodic_iff {d : ℕ} (V : (Fin d → ℤ) → ℝ) :
    IsStronglyAperiodic V ↔ ∀ m : Fin d → ℤ, m ≠ 0 → ∃ n : Fin d → ℤ, V (n + m) ≠ V n := Iff.rfl

/-- A potential `V : ℤ^d → ℝ` is strongly aperiodic iff its translational stabilizer is the
trivial subgroup `{0}`. -/
theorem isStronglyAperiodic_iff_potentialStabilizer_eq_bot {d : ℕ} (V : (Fin d → ℤ) → ℝ) :
    IsStronglyAperiodic V ↔ potentialStabilizer V = ⊥ := by
  rw [isStronglyAperiodic_iff, AddSubgroup.eq_bot_iff_forall]
  refine ⟨fun h m hm ↦ by
    by_contra hm0; obtain ⟨n, hn⟩ := h m hm0
    exact hn ((mem_potentialStabilizer_iff V m).mp hm n), fun h m hm0 ↦ by
      by_contra hall; push Not at hall
      exact hm0 (h m ((mem_potentialStabilizer_iff V m).mpr hall))⟩

/-- If periodic discrete Schrödinger operators converge in the strong operator topology to a
strongly aperiodic discrete Schrödinger operator, then every period component diverges to `∞`. -/
theorem tendsto_period_atTop_of_sot {d : ℕ} {V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤}
    (hsa : IsStronglyAperiodic (fun n ↦ V n)) {V_seq : ℕ → (Fin d → ℤ) → ℝ}
    {p_seq : ℕ → Fin d → ℕ} (hper : ∀ n, IsPeriodicWith (V_seq n) (p_seq n))
    (hsot : ∀ ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2,
      Tendsto (fun n ↦ discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)) ψ)
        atTop (𝓝 (discreteSchrodinger V ψ))) (j : Fin d) :
    Tendsto (fun n ↦ p_seq n j) atTop atTop := by
  have hV_lim : ∀ k : Fin d → ℤ, Tendsto (fun n ↦ V_seq n k) atTop (𝓝 (V k)) := fun k ↦ by
    let ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := lp.single 2 k (1 : ℂ)
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp (hsot ψ)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hdiff : ((discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)) ψ -
        discreteSchrodinger V ψ) k) = ((V_seq n k - V k : ℝ) : ℂ) := by
      simp only [lp.coeFn_sub, Pi.sub_apply, discreteSchrodinger_apply, periodicPotentialLp_apply,
        ψ, lp.single_apply_self, mul_one]
      push_cast; ring
    have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)) ψ -
        discreteSchrodinger V ψ) k
    simpa only [hdiff, Complex.norm_real] using hle
  rw [tendsto_atTop_atTop]
  by_contra hnot; push Not at hnot; obtain ⟨B, hB⟩ := hnot
  have hfreq : ∃ᶠ n in atTop, p_seq n j ∈ Finset.range B :=
    Filter.frequently_atTop.mpr fun N ↦
      let ⟨n, hnN, hnB⟩ := hB N; ⟨n, hnN, Finset.mem_range.mpr hnB⟩
  obtain ⟨q, -, hfq⟩ := exists_frequently_eq_of_frequently_mem_finset (Finset.range B) hfreq
  obtain ⟨n₀, hn₀⟩ := hfq.exists
  have hq_pos : 0 < q := hn₀ ▸ (hper n₀).1 j
  have hm0 : (q : ℤ) • coordUnit d j ≠ 0 := fun h ↦ by
    have hj := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul, coordUnit_apply, ↓reduceIte, mul_one,
      Pi.zero_apply] at hj
    omega
  obtain ⟨k, hk⟩ := (isStronglyAperiodic_iff _).mp hsa _ hm0
  let k' : Fin d → ℤ := k + (q : ℤ) • coordUnit d j
  have hε : 0 < dist (V k') (V k) / 2 := half_pos (dist_pos.mpr hk)
  have hev : ∀ᶠ n in atTop, dist (V_seq n k') (V k') < dist (V k') (V k) / 2 ∧
      dist (V_seq n k) (V k) < dist (V k') (V k) / 2 :=
    ((hV_lim k').eventually (Metric.ball_mem_nhds _ hε)).and
      ((hV_lim k).eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨n, hnq, hk'n, hkn⟩ := (hfq.and_eventually hev).exists
  have hper_eq : V_seq n k' = V_seq n k := by
    have h := (hper n).2 k j
    rwa [hnq] at h
  have htri : dist (V k') (V k) ≤ dist (V k') (V_seq n k') + dist (V_seq n k) (V k) := by
    simpa [hper_eq] using dist_triangle (V k') (V_seq n k') (V k)
  rw [dist_comm (V k') (V_seq n k')] at htri
  linarith

/-- Explicit-`r_n` form of the numerical Bloch–Floquet measure approximation for strongly aperiodic
operators: with `r n := ∑ j, 4 * π / p_seq n j`, if `H_n → H` in SOT and `δ_n := d_H(spec H_n,
spec H) → 0`, then for every `θ ∈ [0, 1)^d`, `μ(⋃ i, [λ_i^{(n)}(θ) - (δ_n + r_n),
λ_i^{(n)}(θ) + (δ_n + r_n)]) → μ(spec H)`. -/
theorem tendsto_measure_bloch_eigenvalue_fattening {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤)
    (hsa : IsStronglyAperiodic (fun n ↦ V n)) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (V_seq : ℕ → (Fin d → ℤ) → ℝ) (p_seq : ℕ → Fin d → ℕ)
    (hper : ∀ n, IsPeriodicWith (V_seq n) (p_seq n))
    (hsot : ∀ ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2,
      Tendsto (fun n ↦ discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)) ψ)
        atTop (𝓝 (discreteSchrodinger V ψ)))
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
        (spectrum ℝ (discreteSchrodinger V))) atTop (𝓝 0))
    {θ : Fin d → ℝ} (hθ : θ ∈ unitCubeIco d) :
    Tendsto (fun n ↦ μ (⋃ i : Fin (Fintype.card (Cell (p_seq n))),
      Set.Icc
        (blochFloquetEigenvalue (V_seq n) (p_seq n) θ i -
          (Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
            (spectrum ℝ (discreteSchrodinger V)) +
            ∑ j : Fin d, 4 * Real.pi / (p_seq n j : ℝ)))
        (blochFloquetEigenvalue (V_seq n) (p_seq n) θ i +
          (Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
            (spectrum ℝ (discreteSchrodinger V)) +
            ∑ j : Fin d, 4 * Real.pi / (p_seq n j : ℝ)))))
      atTop (𝓝 (μ (spectrum ℝ (discreteSchrodinger V)))) := by
  let r : ℕ → ℝ := fun n ↦ ∑ j : Fin d, 4 * Real.pi / (p_seq n j : ℝ)
  let δ : ℕ → ℝ := fun n ↦ Metric.hausdorffDist
    (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
    (spectrum ℝ (discreteSchrodinger V))
  have hr_nn : ∀ n, 0 ≤ r n := fun n ↦
    Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (Nat.cast_nonneg _)
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ (fun j n ↦ 4 * Real.pi / (p_seq n j : ℝ))
      fun j _ ↦ tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_period_atTop_of_sot hsa hper hsot j))
  have hη_tendsto : Tendsto (fun n ↦ δ n + r n) atTop (𝓝 0) := by
    simpa using h_tendsto.add hr_tendsto
  let E_seq : ℕ → Set ℝ := fun n ↦ spectrum ℝ (blochFloquetMatrix (V_seq n) (p_seq n) θ)
  have hE_eq : ∀ n, E_seq n = Set.range (blochFloquetEigenvalue (V_seq n) (p_seq n) θ) :=
    fun n ↦ spectrum_real_blochFloquetMatrix_eq_range_blochFloquetEigenvalue (V_seq n) (p_seq n) θ
  have hE_cpct : ∀ n, IsCompact (E_seq n) := fun n ↦ by
    rw [hE_eq n]; exact (Set.finite_range _).isCompact
  have hE_ne : ∀ n, (E_seq n).Nonempty := fun n ↦ by
    rw [hE_eq n]
    have : Nonempty (Cell (p_seq n)) := ⟨fun j ↦ ⟨0, (hper n).1 j⟩⟩
    exact ⟨blochFloquetEigenvalue (V_seq n) (p_seq n) θ ⟨0, Fintype.card_pos⟩,
      ⟨⟨0, Fintype.card_pos⟩, rfl⟩⟩
  have hη_ge : ∀ n, Metric.hausdorffDist (E_seq n) (spectrum ℝ (discreteSchrodinger V)) ≤
      δ n + r n := fun n ↦ by
    have hfin : Metric.hausdorffEDist (E_seq n)
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)))) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hE_ne n)
        (spectrum_real_discreteSchrodinger_nonempty (periodicPotentialLp (V_seq n) (hper n)))
        (hE_cpct n).isBounded
        (isCompact_spectrum_real_discreteSchrodinger
          (periodicPotentialLp (V_seq n) (hper n))).isBounded
    have h1 : Metric.hausdorffDist (E_seq n)
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)))) ≤ r n := by
      rw [hE_eq n]; exact hausdorffDist_blochFloquetEigenvalue_range_le (hper n) hθ
    exact (Metric.hausdorffDist_triangle hfin).trans (by linarith)
  have hd_E : Tendsto (fun n ↦ Metric.hausdorffDist (E_seq n)
      (spectrum ℝ (discreteSchrodinger V))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη_tendsto
      (fun _ ↦ Metric.hausdorffDist_nonneg) hη_ge
  have hmain := tendsto_measure_fattening_set_of_ge (μ := μ) hE_cpct hE_ne
    (isCompact_spectrum_real_discreteSchrodinger V)
    (spectrum_real_discreteSchrodinger_nonempty V) hd_E hη_ge hη_tendsto
  exact hmain.congr fun n ↦ congrArg μ
    (fattening_spectrum_blochFloquetMatrix (V_seq n) (p_seq n) θ
      (add_nonneg Metric.hausdorffDist_nonneg (hr_nn n)))

/-- Real-valued `.toReal` version of `tendsto_measure_bloch_eigenvalue_fattening`. -/
theorem tendsto_measure_toReal_bloch_eigenvalue_fattening {d : ℕ}
    (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) (hsa : IsStronglyAperiodic (fun n ↦ V n))
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (V_seq : ℕ → (Fin d → ℤ) → ℝ)
    (p_seq : ℕ → Fin d → ℕ) (hper : ∀ n, IsPeriodicWith (V_seq n) (p_seq n))
    (hsot : ∀ ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2,
      Tendsto (fun n ↦ discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)) ψ)
        atTop (𝓝 (discreteSchrodinger V ψ)))
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
        (spectrum ℝ (discreteSchrodinger V))) atTop (𝓝 0))
    {θ : Fin d → ℝ} (hθ : θ ∈ unitCubeIco d) :
    Tendsto (fun n ↦ (μ (⋃ i : Fin (Fintype.card (Cell (p_seq n))),
      Set.Icc
        (blochFloquetEigenvalue (V_seq n) (p_seq n) θ i -
          (Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
            (spectrum ℝ (discreteSchrodinger V)) +
            ∑ j : Fin d, 4 * Real.pi / (p_seq n j : ℝ)))
        (blochFloquetEigenvalue (V_seq n) (p_seq n) θ i +
          (Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
            (spectrum ℝ (discreteSchrodinger V)) +
            ∑ j : Fin d, 4 * Real.pi / (p_seq n j : ℝ))))).toReal)
      atTop (𝓝 (μ (spectrum ℝ (discreteSchrodinger V))).toReal) := by
  have hlim := tendsto_measure_bloch_eigenvalue_fattening V hsa (μ := μ) V_seq p_seq hper hsot
    h_tendsto hθ
  have hfin := (isCompact_spectrum_real_discreteSchrodinger V).measure_lt_top (μ := μ)
  exact (ENNReal.tendsto_toReal hfin.ne).comp hlim

/-- Numerical Bloch–Floquet measure approximation for strongly aperiodic operators: if `H_n → H`
in the strong operator topology and `δ_n := d_H(spec H_n, spec H) → 0`, then there exists
`r_n ≥ 0` with `r_n → 0` such that for all `θ ∈ [0, 1)^d`, `μ(⋃ i, [λ_i^{(n)}(θ) -
(δ_n + r_n), λ_i^{(n)}(θ) + (δ_n + r_n)]) → μ(spec H)`. -/
theorem exists_tendsto_measure_bloch_eigenvalue_fattening {d : ℕ}
    (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) (hsa : IsStronglyAperiodic (fun n ↦ V n))
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (V_seq : ℕ → (Fin d → ℤ) → ℝ)
    (p_seq : ℕ → Fin d → ℕ) (hper : ∀ n, IsPeriodicWith (V_seq n) (p_seq n))
    (hsot : ∀ ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2,
      Tendsto (fun n ↦ discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)) ψ)
        atTop (𝓝 (discreteSchrodinger V ψ)))
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
        (spectrum ℝ (discreteSchrodinger V))) atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ θ ∈ unitCubeIco d, Tendsto (fun n ↦ μ (⋃ i : Fin (Fintype.card (Cell (p_seq n))),
        Set.Icc
          (blochFloquetEigenvalue (V_seq n) (p_seq n) θ i -
            (Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
              (spectrum ℝ (discreteSchrodinger V)) + r n))
          (blochFloquetEigenvalue (V_seq n) (p_seq n) θ i +
            (Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
              (spectrum ℝ (discreteSchrodinger V)) + r n))))
        atTop (𝓝 (μ (spectrum ℝ (discreteSchrodinger V)))) := by
  let r : ℕ → ℝ := fun n ↦ ∑ j : Fin d, 4 * Real.pi / (p_seq n j : ℝ)
  refine ⟨r, fun n ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (Nat.cast_nonneg _),
    ?_, fun θ hθ ↦ tendsto_measure_bloch_eigenvalue_fattening V hsa V_seq p_seq hper hsot
      h_tendsto hθ⟩
  exact tendsto_finset_sum_zero Finset.univ (fun j n ↦ 4 * Real.pi / (p_seq n j : ℝ))
    fun j _ ↦ tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_period_atTop_of_sot hsa hper hsot j))

/-- Real-valued `.toReal` version of `exists_tendsto_measure_bloch_eigenvalue_fattening`. -/
theorem exists_tendsto_measure_toReal_bloch_eigenvalue_fattening {d : ℕ}
    (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) (hsa : IsStronglyAperiodic (fun n ↦ V n))
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (V_seq : ℕ → (Fin d → ℤ) → ℝ)
    (p_seq : ℕ → Fin d → ℕ) (hper : ∀ n, IsPeriodicWith (V_seq n) (p_seq n))
    (hsot : ∀ ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2,
      Tendsto (fun n ↦ discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n)) ψ)
        atTop (𝓝 (discreteSchrodinger V ψ)))
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
        (spectrum ℝ (discreteSchrodinger V))) atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ θ ∈ unitCubeIco d, Tendsto (fun n ↦ (μ (⋃ i : Fin (Fintype.card (Cell (p_seq n))),
        Set.Icc
          (blochFloquetEigenvalue (V_seq n) (p_seq n) θ i -
            (Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
              (spectrum ℝ (discreteSchrodinger V)) + r n))
          (blochFloquetEigenvalue (V_seq n) (p_seq n) θ i +
            (Metric.hausdorffDist
              (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (V_seq n) (hper n))))
              (spectrum ℝ (discreteSchrodinger V)) + r n)))).toReal)
        atTop (𝓝 (μ (spectrum ℝ (discreteSchrodinger V))).toReal) := by
  obtain ⟨r, hr_nn, hr_lim, hr_conv⟩ :=
    exists_tendsto_measure_bloch_eigenvalue_fattening V hsa (μ := μ) V_seq p_seq hper hsot
      h_tendsto
  have hfin := (isCompact_spectrum_real_discreteSchrodinger V).measure_lt_top (μ := μ)
  exact ⟨r, hr_nn, hr_lim, fun θ hθ ↦ (ENNReal.tendsto_toReal hfin.ne).comp (hr_conv θ hθ)⟩

end StrongAperiodicity

/-! ### Spectral Stability and 2-Adic Limit-Periodic Non-Vacuity Witness -/

section SpectralStabilityAndWitness

private lemma infDist_spectrum_selfAdjoint_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E] {S T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) {lam : ℝ} (hlam : lam ∈ spectrum ℝ S) :
    Metric.infDist lam (spectrum ℝ T) ≤ ‖S - T‖ := by
  by_cases hmem : lam ∈ spectrum ℝ T
  · rw [Metric.infDist_zero_of_mem hmem]; exact norm_nonneg _
  · set distSpec : ℝ := Metric.infDist lam (spectrum ℝ T)
    have hcl : IsClosed (spectrum ℝ T) :=
      (ContinuousFunctionalCalculus.isCompact_spectrum T).isClosed
    have hne : (spectrum ℝ T).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty T hT
    have hpos : 0 < distSpec := (hcl.notMem_iff_infDist_pos hne).mp hmem
    by_contra! hlt
    have hR : IsUnit (algebraMap ℝ (E →L[ℂ] E) lam - T) := spectrum.notMem_iff.mp hmem
    let u : (E →L[ℂ] E)ˣ := hR.unit
    have hcont_sub : ContinuousOn (fun x : ℝ ↦ lam - x) (spectrum ℝ T) :=
      continuousOn_const.sub continuousOn_id
    have hcont : ContinuousOn (fun x : ℝ ↦ (lam - x)⁻¹) (spectrum ℝ T) :=
      hcont_sub.inv₀ fun x hx ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem hx hmem).symm
    let invR : E →L[ℂ] E := cfc (fun x : ℝ ↦ (lam - x)⁻¹) T
    have hmul : (u : E →L[ℂ] E) * invR = 1 := by
      change (algebraMap ℝ (E →L[ℂ] E) lam - T) * cfc (fun x : ℝ ↦ (lam - x)⁻¹) T = 1
      have hsub_cfc : algebraMap ℝ (E →L[ℂ] E) lam - T = cfc (fun x : ℝ ↦ lam - x) T := by
        rw [cfc_sub (fun _ ↦ lam) (fun x : ℝ ↦ x) T continuousOn_const continuousOn_id,
          cfc_const lam T, cfc_id' ℝ T]
      rw [hsub_cfc, ← cfc_mul (fun x : ℝ ↦ lam - x) (fun x : ℝ ↦ (lam - x)⁻¹) T hcont_sub hcont]
      refine (cfc_congr fun x hx ↦ mul_inv_cancel₀
        (sub_ne_zero.mpr (ne_of_mem_of_not_mem hx hmem).symm)).trans (cfc_const_one ℝ T)
    have hinv_eq : (↑(u⁻¹) : E →L[ℂ] E) = invR := by
      calc (↑(u⁻¹) : E →L[ℂ] E) = ↑(u⁻¹) * ((u : E →L[ℂ] E) * invR) := by rw [hmul, mul_one]
        _ = (↑(u⁻¹) * u) * invR := by rw [mul_assoc]
        _ = invR := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hinv_norm : ‖(↑(u⁻¹) : E →L[ℂ] E)‖ ≤ distSpec⁻¹ := by
      rw [hinv_eq]
      refine norm_cfc_le (inv_nonneg.mpr hpos.le) fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hpos ((Metric.infDist_le_dist_of_mem hx).trans_eq (Real.dist_eq lam x))
    have hpert : ‖T - S‖ < ‖(↑(u⁻¹) : E →L[ℂ] E)‖⁻¹ := by
      rw [norm_sub_rev]
      exact hlt.trans_le ((le_inv_comm₀ (Units.norm_pos u⁻¹) hpos).mp hinv_norm)
    have hunitS : IsUnit (algebraMap ℝ (E →L[ℂ] E) lam - S) := by
      simpa [u, sub_eq_add_neg, add_assoc] using (u.add (T - S) hpert).isUnit
    exact spectrum.notMem_iff.mpr hunitS hlam

/-- Hausdorff stability of the real spectrum of bounded self-adjoint operators on a complex
Hilbert space: `d_H(spectrum ℝ S, spectrum ℝ T) ≤ ‖S - T‖`. -/
theorem hausdorffDist_spectrum_selfAdjoint_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {S T : E →L[ℂ] E}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    Metric.hausdorffDist (spectrum ℝ S) (spectrum ℝ T) ≤ ‖S - T‖ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim S T, Metric.hausdorffDist_self_zero]; exact norm_nonneg _
  · refine Metric.hausdorffDist_le_of_infDist (norm_nonneg _)
      (fun _ hx ↦ infDist_spectrum_selfAdjoint_le hT hx)
      (fun _ hy ↦ (infDist_spectrum_selfAdjoint_le hS hy).trans_eq (norm_sub_rev T S))

/-- Operator-norm Lipschitz bound `‖H_{V₁} - H_{V₂}‖ ≤ ‖V₁ - V₂‖` for discrete Schrödinger
operators. -/
theorem discreteSchrodinger_sub_norm_le {d : ℕ} (V₁ V₂ : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    ‖discreteSchrodinger V₁ - discreteSchrodinger V₂‖ ≤ ‖V₁ - V₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (V₁ - V₂)) fun ψ ↦ ?_
  refine lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s ↦ ?_
  have hterm : ∀ n : Fin d → ℤ,
      ‖(discreteSchrodinger V₁ - discreteSchrodinger V₂) ψ n‖ ^ (2 : ℝ≥0∞).toReal ≤
        ‖V₁ - V₂‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
    have hpt : (discreteSchrodinger V₁ - discreteSchrodinger V₂) ψ n =
        (((V₁ - V₂) n : ℝ) : ℂ) * ψ n := by
      simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, discreteSchrodinger_apply]
      push_cast; ring
    have hle : ‖(discreteSchrodinger V₁ - discreteSchrodinger V₂) ψ n‖ ≤ ‖V₁ - V₂‖ * ‖ψ n‖ := by
      rw [hpt, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (V₁ - V₂) n) (norm_nonneg _)
    calc ‖(discreteSchrodinger V₁ - discreteSchrodinger V₂) ψ n‖ ^ (2 : ℝ≥0∞).toReal
        ≤ (‖V₁ - V₂‖ * ‖ψ n‖) ^ (2 : ℝ≥0∞).toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
      _ = ‖V₁ - V₂‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal :=
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  have hsum : ∑ i ∈ s, ‖ψ i‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖ψ‖ ^ (2 : ℝ≥0∞).toReal :=
    (Summable.sum_le_tsum s (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by simpa using (lp.memℓp ψ).summable (by norm_num))).trans_eq
        (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ).symm
  calc ∑ i ∈ s, ‖(discreteSchrodinger V₁ - discreteSchrodinger V₂) ψ i‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ i ∈ s, ‖V₁ - V₂‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ i‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ‖V₁ - V₂‖ ^ (2 : ℝ≥0∞).toReal * ∑ i ∈ s, ‖ψ i‖ ^ (2 : ℝ≥0∞).toReal :=
        (Finset.mul_sum ..).symm
    _ ≤ ‖V₁ - V₂‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ‖ ^ (2 : ℝ≥0∞).toReal :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (‖V₁ - V₂‖ * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal :=
        (Real.mul_rpow (norm_nonneg _) (norm_nonneg _)).symm

private def rulerTerm (k : ℤ) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (m + 1) * (if ((2 : ℤ) ^ (m + 1)) ∣ k then 1 else 0)

private lemma summable_half_pow_succ : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective Nat.succ_injective

private lemma tsum_half_pow_succ : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
  have hsum : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
    simp_rw [pow_succ', tsum_mul_left]
  rw [hsum, tsum_geometric_two]; norm_num

private lemma rulerTerm_nonneg (k : ℤ) (m : ℕ) : 0 ≤ rulerTerm k m := by
  dsimp only [rulerTerm]; split_ifs <;> positivity

private lemma rulerTerm_le (k : ℤ) (m : ℕ) : rulerTerm k m ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  dsimp only [rulerTerm]; split_ifs <;> simp

private lemma summable_rulerTerm (k : ℤ) : Summable (rulerTerm k) :=
  Summable.of_nonneg_of_le (rulerTerm_nonneg k) (rulerTerm_le k) summable_half_pow_succ

/-- The 2-adic limit-periodic ruler potential on `ℤ¹`, defined by
`V(k) = ∑' m, 2^{-(m + 1)} * 1_{2^{m + 1} ∣ k 0}`. -/
def rulerPotential (k : Fin 1 → ℤ) : ℝ :=
  ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * (if ((2 : ℤ) ^ (m + 1)) ∣ k 0 then 1 else 0)

/-- Definitional unfolding of `rulerPotential`. -/
theorem rulerPotential_def (k : Fin 1 → ℤ) :
    rulerPotential k =
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * (if ((2 : ℤ) ^ (m + 1)) ∣ k 0 then 1 else 0) := rfl

private lemma rulerPotential_eq_tsum_rulerTerm (k : Fin 1 → ℤ) :
    rulerPotential k = ∑' m : ℕ, rulerTerm (k 0) m := rfl

/-- `rulerPotential` takes values in `[0, 1]`. -/
theorem rulerPotential_nonneg (k : Fin 1 → ℤ) : 0 ≤ rulerPotential k :=
  tsum_nonneg (rulerTerm_nonneg (k 0))

/-- Upper bound `rulerPotential k ≤ 1`. -/
theorem rulerPotential_le_one (k : Fin 1 → ℤ) : rulerPotential k ≤ 1 :=
  (Summable.tsum_le_tsum (rulerTerm_le (k 0)) (summable_rulerTerm (k 0))
    summable_half_pow_succ).trans_eq tsum_half_pow_succ

/-- Value at the origin `rulerPotential 0 = 1`. -/
theorem rulerPotential_zero : rulerPotential 0 = 1 := by
  have heq : (fun m : ℕ ↦
        (1 / 2 : ℝ) ^ (m + 1) * (if ((2 : ℤ) ^ (m + 1)) ∣ (0 : ℤ) then 1 else 0)) =
      fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) := funext fun m ↦ by simp
  rw [rulerPotential_def, Pi.zero_apply, heq]
  exact tsum_half_pow_succ

/-- Canonical lift of `rulerPotential` to `ℓ^∞(ℤ¹; ℝ)`. -/
def rulerPotentialLp : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤ :=
  ⟨rulerPotential, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (rulerPotential_nonneg k)]
    exact rulerPotential_le_one k⟩⟩

/-- Coordinate evaluation of `rulerPotentialLp`. -/
@[simp, grind =]
theorem rulerPotentialLp_apply (k : Fin 1 → ℤ) : rulerPotentialLp k = rulerPotential k := rfl

/-- The 2-adic ruler potential is strongly aperiodic. -/
theorem isStronglyAperiodic_rulerPotential : IsStronglyAperiodic rulerPotential := by
  intro m hm0
  have hm_ne : m 0 ≠ 0 := fun h ↦ hm0 (funext fun j ↦ by fin_cases j; exact h)
  refine ⟨0, ?_⟩
  rw [zero_add, rulerPotential_zero]
  let k₀ : ℕ := (m 0).natAbs
  have hnot_dvd : ¬ ((2 : ℤ) ^ (k₀ + 1)) ∣ m 0 := fun hdvd ↦ by
    have hle : ((2 : ℤ) ^ (k₀ + 1)).natAbs ≤ (m 0).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero hdvd hm_ne
    have hpow : (2 : ℕ) ^ (k₀ + 1) ≤ k₀ := by simpa [k₀] using hle
    have hlt : k₀ < 2 ^ (k₀ + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k₀))
    omega
  have hlt_term : rulerTerm (m 0) k₀ < (1 / 2 : ℝ) ^ (k₀ + 1) := by
    simp only [rulerTerm, hnot_dvd, ↓reduceIte, mul_zero]; positivity
  have hlt : rulerPotential m < 1 :=
    tsum_half_pow_succ ▸ (summable_rulerTerm (m 0)).tsum_lt_tsum (rulerTerm_le (m 0))
      hlt_term summable_half_pow_succ
  exact hlt.ne

/-- The `2^{N+1}`-periodic truncation `rulerApproxPotential N` of `rulerPotential`. -/
def rulerApproxPotential (N : ℕ) (k : Fin 1 → ℤ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1),
    (1 / 2 : ℝ) ^ (m + 1) * (if ((2 : ℤ) ^ (m + 1)) ∣ k 0 then 1 else 0)

/-- Definitional unfolding of `rulerApproxPotential`. -/
theorem rulerApproxPotential_def (N : ℕ) (k : Fin 1 → ℤ) :
    rulerApproxPotential N k =
      ∑ m ∈ Finset.range (N + 1),
        (1 / 2 : ℝ) ^ (m + 1) * (if ((2 : ℤ) ^ (m + 1)) ∣ k 0 then 1 else 0) := rfl

/-- `rulerApproxPotential N` is periodic with period `2 ^ (N + 1)`. -/
theorem isPeriodicWith_rulerApproxPotential (N : ℕ) :
    IsPeriodicWith (rulerApproxPotential N) (fun _ ↦ 2 ^ (N + 1)) := by
  refine ⟨fun _ ↦ by positivity, fun n j ↦ ?_⟩
  fin_cases j
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m + 1 ≤ N + 1 := Finset.mem_range.mp hm
  have hdvd : ((2 : ℤ) ^ (m + 1)) ∣ ((2 : ℤ) ^ (N + 1)) := pow_dvd_pow (2 : ℤ) hm_le
  have hshift : (n + ((2 ^ (N + 1) : ℕ) : ℤ) • coordUnit 1 (⟨0, Nat.zero_lt_one⟩ : Fin 1)) 0 =
      n 0 + (2 : ℤ) ^ (N + 1) := by
    simp [coordUnit_apply]
  simp only [hshift, Int.dvd_add_left hdvd]

/-- Operator-norm error bound `‖H_N - H‖ ≤ (1 / 2) ^ (N + 1)` for the periodic approximations of
the 2-adic ruler operator. -/
theorem norm_discreteSchrodinger_rulerApprox_sub_le (N : ℕ) :
    ‖discreteSchrodinger (periodicPotentialLp (rulerApproxPotential N)
        (isPeriodicWith_rulerApproxPotential N)) -
      discreteSchrodinger rulerPotentialLp‖ ≤ (1 / 2 : ℝ) ^ (N + 1) := by
  refine (discreteSchrodinger_sub_norm_le _ _).trans (lp.norm_le_of_forall_le (by positivity) ?_)
  intro k
  rw [lp.coeFn_sub, Pi.sub_apply, periodicPotentialLp_apply, rulerPotentialLp_apply,
    rulerApproxPotential_def, rulerPotential_eq_tsum_rulerTerm]
  have hsum := ((summable_rulerTerm (k 0)).sum_add_tsum_nat_add (N + 1)).symm
  have hdiff : ∑ m ∈ Finset.range (N + 1), rulerTerm (k 0) m - ∑' m, rulerTerm (k 0) m =
      -(∑' m : ℕ, rulerTerm (k 0) (m + (N + 1))) := by linarith
  change |∑ m ∈ Finset.range (N + 1), rulerTerm (k 0) m - ∑' m, rulerTerm (k 0) m| ≤ _
  rw [hdiff, abs_neg, abs_of_nonneg (tsum_nonneg fun m ↦ rulerTerm_nonneg (k 0) (m + (N + 1)))]
  have htail_sum : Summable (fun m : ℕ ↦ rulerTerm (k 0) (m + (N + 1))) :=
    (summable_rulerTerm (k 0)).comp_injective (add_left_injective (N + 1))
  have htail_half : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + (N + 1) + 1)) :=
    summable_half_pow_succ.comp_injective (add_left_injective (N + 1))
  calc ∑' m : ℕ, rulerTerm (k 0) (m + (N + 1))
      ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + (N + 1) + 1) :=
        Summable.tsum_le_tsum (fun m ↦ rulerTerm_le (k 0) (m + (N + 1))) htail_sum htail_half
    _ = (1 / 2 : ℝ) ^ (N + 1) * ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by
          rw [show m + (N + 1) + 1 = (N + 1) + (m + 1) by ring, pow_add]
    _ = (1 / 2 : ℝ) ^ (N + 1) := by rw [tsum_half_pow_succ, mul_one]

/-- Strong operator topology convergence of the periodic approximations to the 2-adic ruler
Schrödinger operator. -/
theorem tendsto_sot_discreteSchrodinger_rulerApprox (ψ : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) :
    Tendsto (fun N ↦ discreteSchrodinger (periodicPotentialLp (rulerApproxPotential N)
        (isPeriodicWith_rulerApproxPotential N)) ψ)
      atTop (𝓝 (discreteSchrodinger rulerPotentialLp ψ)) := by
  have hgeom : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1) * ‖ψ‖) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using hpow.mul_const ‖ψ‖
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_)
  exact ((ContinuousLinearMap.le_opNorm _ ψ).trans
    (mul_le_mul_of_nonneg_right (norm_discreteSchrodinger_rulerApprox_sub_le N) (norm_nonneg _)))

/-- Hausdorff convergence of the periodic spectra to the spectrum of the 2-adic ruler
Schrödinger operator. -/
theorem tendsto_hausdorffDist_spectrum_rulerApprox :
    Tendsto (fun N ↦ Metric.hausdorffDist
        (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (rulerApproxPotential N)
          (isPeriodicWith_rulerApproxPotential N))))
        (spectrum ℝ (discreteSchrodinger rulerPotentialLp)))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ Metric.hausdorffDist_nonneg) fun N ↦ ?_
  exact (hausdorffDist_spectrum_selfAdjoint_le
    (isSelfAdjoint_discreteSchrodinger _)
    (isSelfAdjoint_discreteSchrodinger _)).trans
    (norm_discreteSchrodinger_rulerApprox_sub_le N)

/-- Non-vacuity witness instantiating periodic spectral band measure convergence for the strongly
aperiodic 2-adic ruler Schrödinger operator. -/
theorem tendsto_measure_rulerPotential_band_fattening {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] :
    Tendsto (fun N ↦ μ (⋃ i : Fin (Fintype.card (Cell (fun _ : Fin 1 ↦ 2 ^ (N + 1)))),
      Set.Icc
        (bandMin (rulerApproxPotential N) (fun _ ↦ 2 ^ (N + 1)) i - Metric.hausdorffDist
          (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (rulerApproxPotential N)
            (isPeriodicWith_rulerApproxPotential N))))
          (spectrum ℝ (discreteSchrodinger rulerPotentialLp)))
        (bandMax (rulerApproxPotential N) (fun _ ↦ 2 ^ (N + 1)) i + Metric.hausdorffDist
          (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (rulerApproxPotential N)
            (isPeriodicWith_rulerApproxPotential N))))
          (spectrum ℝ (discreteSchrodinger rulerPotentialLp)))))
      atTop (𝓝 (μ (spectrum ℝ (discreteSchrodinger rulerPotentialLp)))) :=
  tendsto_measure_periodic_band_fattening rulerPotentialLp rulerApproxPotential
    (fun N _ ↦ 2 ^ (N + 1)) isPeriodicWith_rulerApproxPotential
    tendsto_hausdorffDist_spectrum_rulerApprox

/-- Non-vacuity witness instantiating the numerical Bloch–Floquet eigenvalue measure approximation
for the strongly aperiodic 2-adic ruler Schrödinger operator. -/
theorem tendsto_measure_rulerPotential_bloch_eigenvalue_fattening {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {θ : Fin 1 → ℝ} (hθ : θ ∈ unitCubeIco 1) :
    Tendsto (fun N ↦ μ (⋃ i : Fin (Fintype.card (Cell (fun _ : Fin 1 ↦ 2 ^ (N + 1)))),
      Set.Icc
        (blochFloquetEigenvalue (rulerApproxPotential N) (fun _ ↦ 2 ^ (N + 1)) θ i -
          (Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (rulerApproxPotential N)
              (isPeriodicWith_rulerApproxPotential N))))
            (spectrum ℝ (discreteSchrodinger rulerPotentialLp)) +
            ∑ _j : Fin 1, 4 * Real.pi / ((2 ^ (N + 1) : ℕ) : ℝ)))
        (blochFloquetEigenvalue (rulerApproxPotential N) (fun _ ↦ 2 ^ (N + 1)) θ i +
          (Metric.hausdorffDist
            (spectrum ℝ (discreteSchrodinger (periodicPotentialLp (rulerApproxPotential N)
              (isPeriodicWith_rulerApproxPotential N))))
            (spectrum ℝ (discreteSchrodinger rulerPotentialLp)) +
            ∑ _j : Fin 1, 4 * Real.pi / ((2 ^ (N + 1) : ℕ) : ℝ)))))
      atTop (𝓝 (μ (spectrum ℝ (discreteSchrodinger rulerPotentialLp)))) :=
  tendsto_measure_bloch_eigenvalue_fattening rulerPotentialLp
    (by simpa only [rulerPotentialLp_apply] using isStronglyAperiodic_rulerPotential)
    rulerApproxPotential (fun N _ ↦ 2 ^ (N + 1)) isPeriodicWith_rulerApproxPotential
    tendsto_sot_discreteSchrodinger_rulerApprox tendsto_hausdorffDist_spectrum_rulerApprox hθ

end SpectralStabilityAndWitness

end

end Papers.arxiv_2511_23039
