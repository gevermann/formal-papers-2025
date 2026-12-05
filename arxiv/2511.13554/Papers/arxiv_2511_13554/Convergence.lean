module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.LimitMartingale
public import Papers.arxiv_2511_13554.HawkesUniqueness

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.SkorokhodSpace.Compactness
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Weak Convergence of the Hawkes iVi Scheme (`Theorem \ref{theorem:convergence}`)

This module combines the tightness (`Tightness.lean`), accumulation-point characterization
(`LimitCharacterization.lean`, `LimitMartingale.lean`), and finite-horizon Hawkes uniqueness in
law (`HawkesUniqueness.lean`) to prove the main convergence theorem (`\label{theorem:convergence}`,
`main.tex` L337–347) of Abi Jaber, Attal, and Sotnikov (`arXiv:2511.13554`) under standard Lean
axioms, for arbitrary `T > 0` and nonnegative `L¹([0, T])` kernels `g₀, K` (without assuming
`n₀ = 1` or `∫_0^T K(s) ds < 1`).

## Main declarations

* `Papers.arxiv_2511_13554.isHawkesProcessOnIcc_of_tendsto_schemePairD01Law`: every weak
  accumulation point `μ_lim` of `(Λ^{ν_k}, N^{ν_k})` induces a finite-horizon Hawkes process
  `(volterraMap T hT g₀ K _ _ p.2, p.2)` with joint law `μ_lim` itself.
* `Papers.arxiv_2511_13554.exists_isHawkesProcessOnIcc`: existence of a finite-horizon Hawkes
  process law `μ_hawkes` on `SkorokhodD01 × SkorokhodD01` via Prokhorov compactness of the
  canonical Hawkes iVi scheme.
* `Papers.arxiv_2511_13554.tendsto_schemePairD01Law_of_isHawkesProcessOnIcc`: weak convergence
  `(Λ^{ν_k}, N^{ν_k}) ⇒ (Λ, N)` in `SkorokhodD01 × SkorokhodD01` toward the law of any
  `IsHawkesProcessOnIcc` realization.
* `Papers.arxiv_2511_13554.theorem_convergence`: main convergence theorem
  (`\label{theorem:convergence}`) combining existence, uniqueness in law, and weak convergence of
  both general and canonical Hawkes iVi simulation schemes as the number of grid steps tends to
  infinity.
* `Papers.arxiv_2511_13554.tendsto_canonicalHawkesIviScheme`: specialization of
  `theorem_convergence` to the canonical Ionescu–Tulcea scheme for `n ≥ n₀`.

## Source correspondence

* Section `\ref{sect:convergence}`, Theorem `\label{theorem:convergence}` (`main.tex` L337–347):
  `isHawkesProcessOnIcc_of_tendsto_schemePairD01Law`, `exists_isHawkesProcessOnIcc`,
  `tendsto_schemePairD01Law_of_isHawkesProcessOnIcc`, `theorem_convergence`,
  `tendsto_canonicalHawkesIviScheme`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_13554

local notation "I" => Set.Icc (0 : ℝ) 1

private lemma clampUnit_eq_rescaleI {T : ℝ} (hT : 0 < T) (s : ℝ) :
    clampUnit T s = rescaleI T hT s :=
  Subtype.ext <| (clampUnit_coe T s).trans (rescaleI_apply T hT s).symm

private lemma volterraMap_snd_apply_rescaleI {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_int : IntegrableOn g₀ (Icc 0 T)) (hK_int : IntegrableOn K (Icc 0 T))
    (t : I) (p : SkorokhodD01 × SkorokhodD01) :
    volterraMap T hT g₀ K hg₀_int hK_int p.2 t = volterraComp T g₀ K t p := by
  rw [volterraMap_apply, volterraComp_def]
  simp_rw [clampUnit_eq_rescaleI hT]

private lemma naturalFiltrationOfD01_snd_eq_countFiltration01 {T : ℝ} (hT : 0 < T)
    (t : Icc (0 : ℝ) T) :
    naturalFiltrationOfD01 T hT Prod.snd measurable_snd t.1 =
      countFiltration01 (rescaleI T hT t.1) := by
  rw [naturalFiltrationOfD01_apply, countFiltration01_apply]
  have hiff (u : I) : (u : ℝ) * T ≤ t.1 ↔ u ≤ rescaleI T hT t.1 := by
    change (u : ℝ) * T ≤ t.1 ↔ (u : ℝ) ≤ (rescaleI T hT t.1 : ℝ)
    rw [rescaleI_eq_div hT t.2.1 t.2.2, le_div_iff₀ hT]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun u hu ↦ le_iSup_of_le u (le_iSup_of_le ((hiff u).mp hu) le_rfl)
  · exact iSup₂_le fun u hu ↦ le_iSup_of_le u (le_iSup_of_le ((hiff u).mpr hu) le_rfl)

/-! ### 1. Accumulation Points as Finite-Horizon Hawkes Processes -/

section AccumulationPoint

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {T : ℝ} {g₀ K : ℝ → ℝ} {ν : ℕ → ℕ}
  (hν : Tendsto ν atTop atTop) (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k))
  {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
  {μ_lim : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01)}
  (hlim : Tendsto (fun j ↦ (S (φ j)).schemePairD01Law) atTop (𝓝 μ_lim))
include hν S hφ hlim

/-- Any weak accumulation point `μ_lim` of `(Λ^{ν_k}, N^{ν_k})` induces a finite-horizon Hawkes
process `(volterraMap ... p.2, p.2)` on `(SkorokhodD01 × SkorokhodD01, μ_lim)` whose joint law
equals `μ_lim`. -/
theorem isHawkesProcessOnIcc_of_tendsto_schemePairD01Law :
    IsHawkesProcessOnIcc (μ_lim : Measure (SkorokhodD01 × SkorokhodD01))
        T (S 0).hT g₀ K (fun p ↦ volterraMap T (S 0).hT g₀ K (S 0).hg₀_int (S 0).hK_int p.2)
        Prod.snd ∧
      ((μ_lim : Measure (SkorokhodD01 × SkorokhodD01)).map
          (fun p ↦ (volterraMap T (S 0).hT g₀ K (S 0).hg₀_int (S 0).hK_int p.2, p.2)) =
        (μ_lim : Measure (SkorokhodD01 × SkorokhodD01))) := by
  have hT := (S 0).hT
  have hg₀_int := (S 0).hg₀_int
  have hK_int := (S 0).hK_int
  let Λ_v : SkorokhodD01 × SkorokhodD01 → SkorokhodD01 :=
    fun p ↦ volterraMap T hT g₀ K hg₀_int hK_int p.2
  have hae_eq : (fun p : SkorokhodD01 × SkorokhodD01 ↦ Λ_v p) =ᵐ[(μ_lim : Measure _)]
      Prod.fst := by
    filter_upwards [ae_limit_volterra hν S hφ hlim] with p hp
    refine SkorokhodD01.ext fun u ↦ ?_
    dsimp only [Λ_v]
    rw [volterraMap_apply, hp u]
    simp_rw [clampUnit_eq_rescaleI hT]
  have h_isHawkes : IsHawkesProcessOnIcc (μ_lim : Measure (SkorokhodD01 × SkorokhodD01))
      T hT g₀ K Λ_v Prod.snd := by
    refine
      { measurable_Lambda := (measurable_volterraMap T hT g₀ K hg₀_int hK_int).comp measurable_snd
        measurable_N := measurable_snd
        ae_Lambda_props := by
          filter_upwards [ae_limit_Lambda_props hν S hφ hlim, hae_eq] with p hpL hpeq
          rwa [hpeq]
        ae_N_counting := by
          filter_upwards [ae_limit_count_props hν S hφ hlim] with p ⟨h0, hm, hn, hj⟩
          refine isCountingPathOnIcc_iff.mpr ⟨h0, hm, hn, fun u hu ↦
            ⟨leftLimAt p.2 u, tendsto_nhdsLT_leftLimAt p.2 hu, ?_⟩⟩
          have habs := (abs_jumpAt_le_maxJumpFunctional p.2 u).trans hj
          rw [jumpAt_def] at habs
          exact (le_abs_self _).trans habs
        ae_volterra := ae_of_all _ fun p u ↦ volterraMap_apply T hT g₀ K hg₀_int hK_int p.2 u
        martingale_compensated := ?_ }
    have hmg := martingale_limit_compensated_volterra hν S hφ hlim
    refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · rw [naturalFiltrationOfD01_snd_eq_countFiltration01 hT t]
      have hsm := hmg.stronglyAdapted (rescaleI T hT t.1)
      simpa only [Λ_v, volterraMap_snd_apply_rescaleI hT hg₀_int hK_int] using hsm
    · rw [naturalFiltrationOfD01_snd_eq_countFiltration01 hT s]
      have hce := hmg.condExp_ae_eq (monotone_rescaleI T hT hst)
      simpa only [Λ_v, volterraMap_snd_apply_rescaleI hT hg₀_int hK_int] using hce
  refine ⟨h_isHawkes, ?_⟩
  have hpair_ae : (fun p : SkorokhodD01 × SkorokhodD01 ↦ (Λ_v p, p.2)) =ᵐ[(μ_lim : Measure _)]
      id := hae_eq.mono fun p hp ↦ Prod.ext hp rfl
  rw [Measure.map_congr hpair_ae, Measure.map_id]

end AccumulationPoint

/-! ### 2. Existence and Weak Convergence (`Theorem \ref{theorem:convergence}`) -/

section ConvergenceTheorem

/-- Existence of a finite-horizon Hawkes process on `[0, T]` for arbitrary `0 < T` and
nonnegative `L¹([0, T])` kernels `g₀, K` (obtained as a weak accumulation point of the canonical
Hawkes iVi simulation scheme via Prokhorov's theorem). -/
theorem exists_isHawkesProcessOnIcc {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ μ_hawkes : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01),
      IsHawkesProcessOnIcc (μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01))
          T hT g₀ K (fun p ↦ volterraMap T hT g₀ K hg₀_int hK_int p.2) Prod.snd ∧
        ((μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01)).map
            (fun p ↦ (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2)) =
          (μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01))) := by
  obtain ⟨n₀, hn₀_pos, hn₀⟩ := exists_n0_kernelWeight_zero_lt_one hT hK_int
  let ν : ℕ → ℕ := fun k ↦ n₀ + k
  have hν : Tendsto ν atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_left k n₀) tendsto_id
  let S : ∀ k : ℕ, HawkesIviScheme (canonicalSchemeMeasure T g₀ K (ν k)
      (hn₀ (ν k) (Nat.le_add_right n₀ k))) T g₀ K (ν k) := fun k ↦
    canonicalHawkesIviScheme T g₀ K (ν k) hT hg₀_nn hg₀_int hK_nn hK_int
      (hn₀_pos.trans (Nat.le_add_right n₀ k)) (hn₀ (ν k) (Nat.le_add_right n₀ k))
  let μs : ℕ → ProbabilityMeasure (SkorokhodD01 × SkorokhodD01) :=
    fun k ↦ (S k).schemePairD01Law
  have hTight : IsTightMeasureSet
      (Set.range fun k ↦ (μs k : Measure (SkorokhodD01 × SkorokhodD01))) := by
    simpa only [μs, HawkesIviScheme.coe_schemePairD01Law] using
      isTightMeasureSet_schemePairD01 hν S
  have hcomp : IsCompact (closure (Set.range μs)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    refine hTight.subset ?_
    rintro - ⟨ν', ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨μ_lim, -, φ, hφ_mono, hlim⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self k)
  exact ⟨μ_lim, isHawkesProcessOnIcc_of_tendsto_schemePairD01Law hν S hφ_mono.tendsto_atTop hlim⟩

/-- **Weak convergence to any finite-horizon Hawkes process** (`\label{theorem:convergence}`,
`main.tex` L337–347): for any sequence of Hawkes iVi schemes `S k` with step counts `ν k → ∞`
and any finite-horizon Hawkes process `(Λ, N)` on `[0, T]`, the joint laws `(Λ^{ν_k}, N^{ν_k})`
converge weakly in `SkorokhodD01 × SkorokhodD01` to the law of `(Λ, N)`. -/
theorem tendsto_schemePairD01Law_of_isHawkesProcessOnIcc
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k))
    {Λ N : Ω' → SkorokhodD01} (hH : IsHawkesProcessOnIcc P' T hT g₀ K Λ N) :
    let μ_target : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01) :=
      (P'.map fun ω ↦ (Λ ω, N ω)).toProbabilityMeasure
    Tendsto (fun k ↦ (S k).schemePairD01Law) atTop (𝓝 μ_target) := by
  intro μ_target
  have _ : IsProbabilityMeasure (P'.map fun ω ↦ (Λ ω, N ω)) :=
    (Measure.isProbabilityMeasure_map_iff
      (hH.measurable_Lambda.prodMk hH.measurable_N).aemeasurable).mpr inferInstance
  have hTight : IsTightMeasureSet
      (Set.range fun k ↦ ((S k).schemePairD01Law : Measure (SkorokhodD01 × SkorokhodD01))) := by
    simpa only [HawkesIviScheme.coe_schemePairD01Law] using isTightMeasureSet_schemePairD01 hν S
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight
    fun φ μ_lim hφ_mono hlim ↦ ?_
  obtain ⟨hH_lim, hmap_lim⟩ :=
    isHawkesProcessOnIcc_of_tendsto_schemePairD01Law hν S hφ_mono.tendsto_atTop hlim
  have huniq := hawkesProcessOnIcc_uniqueness_in_law hT hg₀_nn hg₀_int hK_nn hK_int hH_lim hH
  rw [hmap_lim] at huniq
  exact ProbabilityMeasure.toMeasure_injective <| by
    simpa only [μ_target, Measure.coe_toProbabilityMeasure] using huniq

/-- **Theorem `\ref{theorem:convergence}` (`main.tex` L337–347)**: for arbitrary `0 < T` and
nonnegative `L¹([0, T])` kernels `g₀, K`, there exists a unique finite-horizon Hawkes process law
`μ_hawkes` on `SkorokhodD01 × SkorokhodD01` (with `Λ = G₀ + K * N` via `volterraMap`), every
`IsHawkesProcessOnIcc` realization has joint law `μ_hawkes`, and every sequence of Hawkes iVi
schemes `(Λ^{ν_k}, N^{ν_k})` with `ν_k → ∞` (in particular the canonical Ionescu–Tulcea scheme
for `n ≥ n₀`) converges weakly to `μ_hawkes` in `SkorokhodD01 × SkorokhodD01`. -/
theorem theorem_convergence {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ μ_hawkes : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01),
      IsHawkesProcessOnIcc (μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01))
          T hT g₀ K (fun p ↦ volterraMap T hT g₀ K hg₀_int hK_int p.2) Prod.snd ∧
        ((μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01)).map
            (fun p ↦ (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2)) =
          (μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01))) ∧
        (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          {Λ N : Ω' → SkorokhodD01},
          IsHawkesProcessOnIcc P' T hT g₀ K Λ N →
            (μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01)) =
              P'.map (fun ω ↦ (Λ ω, N ω))) ∧
        (∀ {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
          [∀ k, IsProbabilityMeasure (P k)] {ν : ℕ → ℕ},
          Tendsto ν atTop atTop →
          (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k)) →
            Tendsto (fun k ↦ (S k).schemePairD01Law) atTop (𝓝 μ_hawkes)) := by
  obtain ⟨μ_hawkes, hH_hawkes, hmap_hawkes⟩ :=
    exists_isHawkesProcessOnIcc hT hg₀_nn hg₀_int hK_nn hK_int
  refine ⟨μ_hawkes, hH_hawkes, hmap_hawkes, fun {Ω'} _ {P'} _ {Λ} {N} hH' ↦ ?_, ?_⟩
  · have h := hawkesProcessOnIcc_uniqueness_in_law hT hg₀_nn hg₀_int hK_nn hK_int hH_hawkes hH'
    rwa [hmap_hawkes] at h
  · intro Ω _ P _ ν hν S
    have htend := tendsto_schemePairD01Law_of_isHawkesProcessOnIcc hT hg₀_nn hg₀_int hK_nn hK_int
      hν S hH_hawkes
    have hμ_eq : ((μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01)).map
        (fun p ↦ (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2))).toProbabilityMeasure =
        μ_hawkes :=
      ProbabilityMeasure.toMeasure_injective <| by
        simpa only [Measure.coe_toProbabilityMeasure] using hmap_hawkes
    rwa [hμ_eq] at htend

/-- **Canonical Hawkes iVi convergence corollary**: for the canonical Ionescu–Tulcea schemes
`canonicalHawkesIviScheme` at step counts `n ≥ n₀` (where `n₀ ≥ 1` ensures `k_0^n < 1`), the joint
laws converge weakly in `SkorokhodD01 × SkorokhodD01` as `n → ∞` to the unique finite-horizon
Hawkes process law `μ_hawkes`. -/
theorem tendsto_canonicalHawkesIviScheme {T : ℝ} (hT : 0 < T) {g₀ K : ℝ → ℝ}
    (hg₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nn : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ (n₀ : ℕ) (hn₀_pos : 1 ≤ n₀) (hn₀ : ∀ n ≥ n₀, kernelWeight K T n 0 < 1)
      (μ_hawkes : ProbabilityMeasure (SkorokhodD01 × SkorokhodD01)),
      IsHawkesProcessOnIcc (μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01))
          T hT g₀ K (fun p ↦ volterraMap T hT g₀ K hg₀_int hK_int p.2) Prod.snd ∧
        Tendsto (fun k : ℕ ↦ (canonicalHawkesIviScheme T g₀ K (n₀ + k) hT hg₀_nn hg₀_int
          hK_nn hK_int (hn₀_pos.trans (Nat.le_add_right n₀ k))
          (hn₀ (n₀ + k) (Nat.le_add_right n₀ k))).schemePairD01Law) atTop (𝓝 μ_hawkes) := by
  obtain ⟨n₀, hn₀_pos, hn₀⟩ := exists_n0_kernelWeight_zero_lt_one hT hK_int
  obtain ⟨μ_hawkes, hH_hawkes, hmap_hawkes⟩ :=
    exists_isHawkesProcessOnIcc hT hg₀_nn hg₀_int hK_nn hK_int
  have hμ_eq : ((μ_hawkes : Measure (SkorokhodD01 × SkorokhodD01)).map
      (fun p ↦ (volterraMap T hT g₀ K hg₀_int hK_int p.2, p.2))).toProbabilityMeasure =
      μ_hawkes :=
    ProbabilityMeasure.toMeasure_injective <| by
      simpa only [Measure.coe_toProbabilityMeasure] using hmap_hawkes
  refine ⟨n₀, hn₀_pos, hn₀, μ_hawkes, hH_hawkes, ?_⟩
  simpa only [hμ_eq] using tendsto_schemePairD01Law_of_isHawkesProcessOnIcc hT hg₀_nn hg₀_int
    hK_nn hK_int (tendsto_atTop_mono (fun k ↦ Nat.le_add_left k n₀) tendsto_id)
    (fun k ↦ canonicalHawkesIviScheme T g₀ K (n₀ + k) hT hg₀_nn hg₀_int hK_nn hK_int
      (hn₀_pos.trans (Nat.le_add_right n₀ k)) (hn₀ (n₀ + k) (Nat.le_add_right n₀ k)))
    hH_hawkes

end ConvergenceTheorem

end Papers.arxiv_2511_13554
