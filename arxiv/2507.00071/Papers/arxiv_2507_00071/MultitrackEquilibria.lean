module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez Aíza, "The Ising model and
   random fields of scales", arXiv:2507.00071 (v1), https://arxiv.org/abs/2507.00071v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00071.ScaleEquilibria

/-!
# First-Symbol-Rule and Multitrack Equilibria (Examples 8 and 9)

Formalization of `arXiv:2507.00071v1` (`RFS.tex`, §4 Examples 8–9, lines 2134–2219, plus
`FigBalance` `(d)`, line 1348), proved under standard Lean axioms:
- Example 8 (`ex:firstSymbolRule`): pressing `First Symbol Rule` and `Freeze` sets `F` to the First
  Symbol Rule scales (`18` for 12-TET Thue–Morse prefixes of length `N ≥ 43`), and activating the
  magnetic field (`mag = true`) with the `≥` modes track concentrates `restrictedBoltzmann` and
  `boltzmannDist` as `β → +∞` onto the orbit closure `F.biUnion modeOrbit` (`49` scales in 12-TET).
- Example 9 (`ex:multitrack`):
  - Exact 12-TET minor/major third counts (`282` both, `528` neither, `1238` exclusive, `1520`
    at least one, `transversalDim` `52` and `259`).
  - Multiplicative minor/major third mixes: unique `282`-scale Dirac concentration as `β → +∞`
    for all positive track parameters (`βVol, βPlus, βMinus > 0`) and positive equalizer weights
    (`eqW > 0`), including equal sliders (`βPlus = βMinus`).
  - Additive minor/major third mixes: exact `Bernoulli(1/2)` mixed sites, uniform `β → +∞`
    concentration onto intended Conditions 1 and 2, `Subspace`/`Freeze` extraction of `282`/`1520`
    scales, and the literal Condition 1 discrepancy (`¬ P3 ∨ ¬ P4 → Off`).
  - Mutual unsatisfiability of Conditions 2 and 3 in 12-TET (`[3, 4, 5]` and `[4, 5, 3]`).
  - Three-track mixes adding `modesTrack ... 1 .le false` multiplicatively (uniform over
    Conditions 1 & 3 with `1` `On` per `P3 ∧ P4` orbit, yielding `Freeze`/`Release Freeze`
    transversals of `{s ∈ X | P3 s ∨ P4 s}` of cardinality `259` in 12-TET) or additively
    (for all positive parameters `0 < βVol, βPlus, βMinus`, uniform over mode transversals of
    `{s ∈ X | P3 s ∧ P4 s}`, of cardinality `52` in 12-TET).
- `FigBalance` `(d)` discrepancy (`RFS.tex`, L1348): `s = (2, 2, 8)` has `scaleBalance s = 2 / 3`,
  so `balanceBinPred .lt 7 s` holds while `balanceBinPred .le 6 s` fails.

## Source correspondence
- `RFS.tex`, §3.5.2 `FigBalance` `(d)` (L1348), §4 Example 8 (`ex:firstSymbolRule`, L2134–2155),
  and Example 9 (`ex:multitrack`, L2157–2219).
-/

public section
namespace Papers.arxiv_2507_00071
open ProbabilityTheory

/-! ### Example 8: First Symbol Rule Modes Orbit Equilibrium (`ex:firstSymbolRule`) -/

/-- Pressing `First Symbol Rule` followed by `Freeze` from `F = ∅` sets the frozen region to
`X ∩ firstSymbolRuleScales hn w`. -/
theorem freezeStep_empty_firstSymbolRuleConfig {α : Type*} [DecidableEq α] {n N : ℕ}
    (hn : 1 ≤ n) (X : Finset (Composition n)) (w : Fin N → α) :
    freezeStep X ∅ (firstSymbolRuleConfig hn X ∅ w) = X ∩ firstSymbolRuleScales hn w := by
  ext s
  simp only [mem_freezeStep_iff, Finset.notMem_empty, false_or, Finset.mem_inter,
    firstSymbolRuleConfig_eq_true_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh⟩, fun ⟨hX, hw⟩ ↦ ⟨hX, hw⟩⟩

/-- Example 8 general equilibrium (`ex:firstSymbolRule`, `L2139–2154`): with frozen region
`F = X ∩ firstSymbolRuleScales hn w` (`⊆ X`) and external magnetic field (`mag = true`), a single
modes track (`j = 1, R = .ge`) with positive parameters concentrates both `restrictedBoltzmann` and
`boltzmannDist` as `β → +∞` onto the unique Dirac configuration marking `F.biUnion modeOrbit`. -/
theorem tendsto_modesTrack_ge_mag_firstSymbolRule_atTop {α : Type*} [DecidableEq α]
    {n N K : ℕ} (hn : 1 ≤ n) (isAdd : Bool) (k₀ : Fin K) (X : Finset (Composition n))
    (w : Fin N → α) {βVol βPlus βMinus : ℝ} (hVol : 0 < βVol) (hPlus : 0 < βPlus)
    (hMinus : 0 < βMinus) {eqWeights : Fin n → ℝ} (hw : ∀ k, 0 < eqWeights k) :
    let F : Finset (Composition n) := X ∩ firstSymbolRuleScales hn w
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlus n 1 .ge true X F) (modesTrackMinus n 1 .ge true X F)
    let mix := mixConsoleInteraction true (fun k ↦ decide (k = k₀)) (fun _ ↦ isAdd)
      (fun _ ↦ track)
    let ω₀ : X → Bool := fun s ↦ decide (s.1 ∈ F.biUnion modeOrbit)
    (hmem : ω₀ ∈ restrictedConfigs X F) →
    (∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F},
      Filter.Tendsto (fun β ↦ restrictedBoltzmann X F (-interactionHamiltonian mix) β ω)
        Filter.atTop (nhds (if ω = ⟨ω₀, hmem⟩ then 1 else 0))) ∧
    (∀ ω : X → Bool,
      Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian mix) β ω)
        Filter.atTop (nhds (if ω = ω₀ then 1 else 0))) := by
  classical
  intro F track mix ω₀ _
  have hmix : mix = track := by
    cases isAdd
    · exact mixConsoleInteraction_single_mult k₀ _
    · exact mixConsoleInteraction_single_add k₀ _
  let wt : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if 1 ≤ ((orbitIn X s.1).filter fun y ↦ y.1 ∈ F).card then βPlus else -βMinus)
  have hE : interactionHamiltonian mix = spinLinearEnergy wt := by
    ext ω'; rw [hmix, interactionHamiltonian_modesTrack_ge_mag hn, spinLinearEnergy_def]
  have hiff : ∀ s : X,
      1 ≤ ((orbitIn X s.1).filter fun y ↦ y.1 ∈ F).card ↔ s.1 ∈ F.biUnion modeOrbit := fun s ↦ by
    rw [Finset.one_le_card]
    simp only [Finset.Nonempty, Finset.mem_filter, mem_orbitIn_iff, Finset.mem_biUnion]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, hy.2, mem_modeOrbit_comm.mp hy.1⟩, fun ⟨y, hyF, hsy⟩ ↦ ?_⟩
    have hyX : y ∈ X := (Finset.mem_inter.mp hyF).1
    exact ⟨⟨y, hyX⟩, mem_modeOrbit_comm.mp hsy, hyF⟩
  have hne : ∀ s : X, wt s ≠ 0 := fun s ↦ by
    dsimp only [wt]; split_ifs
    · exact (mul_pos (mul_pos hVol (hw _)) hPlus).ne'
    · exact mul_ne_zero (mul_ne_zero hVol.ne' (hw _).ne') (neg_ne_zero.mpr hMinus.ne')
  have hsign : ∀ s : X, (0 < wt s → ω₀ s = true) ∧ (wt s < 0 → ω₀ s = false) := fun s ↦ by
    dsimp only [wt, ω₀]; by_cases hC : s.1 ∈ F.biUnion modeOrbit
    · have hc : 1 ≤ ((orbitIn X s.1).filter fun y ↦ y.1 ∈ F).card := (hiff s).mpr hC
      have hp : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          βPlus := mul_pos (mul_pos hVol (hw _)) hPlus
      simp only [hc, ↓reduceIte, decide_eq_true_eq]
      exact ⟨fun _ ↦ hC, fun hlt ↦ absurd hlt (not_lt_of_gt hp)⟩
    · have hnc : ¬ 1 ≤ ((orbitIn X s.1).filter fun y ↦ y.1 ∈ F).card := mt (hiff s).mp hC
      have hn' : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (-βMinus) < 0 := mul_neg_of_pos_of_neg (mul_pos hVol (hw _)) (neg_lt_zero.mpr hMinus)
      simp only [hnc, ↓reduceIte, decide_eq_false_iff_not]
      exact ⟨fun hgt ↦ absurd hgt (not_lt_of_gt hn'), fun _ ↦ hC⟩
  have hmax : ∀ ω' : X → Bool, ω' ≠ ω₀ →
      interactionHamiltonian mix ω' < interactionHamiltonian mix ω₀ := by
    rw [hE]; exact spinLinearEnergy_lt_of_ne wt hne hsign
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩
  · refine tendsto_restrictedBoltzmann_neg_atTop_of_unique_max X F _
      (fun ω' hne' ↦ hmax ω'.1 fun heq ↦ hne' (Subtype.ext heq)) ω
  · rw [hE]; exact tendsto_boltzmannDist_neg_spinLinearEnergy_atTop wt hne hsign ω

/-- Example 8 Thue–Morse 12-TET specialization (`ex:firstSymbolRule`, `L2140–2150`): for every
Thue–Morse prefix length `N ≥ 43`, the First Symbol Rule produces `18` scales whose mode orbits
cover `49` scales, and `restrictedBoltzmann` concentrates as `β → +∞` on that `49`-scale Dirac
state. -/
theorem tendsto_firstSymbolRule_thueMorse_12_atTop {N K : ℕ} (hN : 43 ≤ N) (isAdd : Bool)
    (k₀ : Fin K) {βVol βPlus βMinus : ℝ} (hVol : 0 < βVol) (hPlus : 0 < βPlus)
    (hMinus : 0 < βMinus) {eqWeights : Fin 12 → ℝ} (hw : ∀ k, 0 < eqWeights k) :
    let w : Fin N → Bool := fun i ↦ TauCeti.thueMorse i.1
    let X : Finset (Composition 12) := Finset.univ
    let F : Finset (Composition 12) := freezeStep X ∅ (firstSymbolRuleConfig (by omega) X ∅ w)
    let track := genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlus 12 1 .ge true X F) (modesTrackMinus 12 1 .ge true X F)
    let mix := mixConsoleInteraction true (fun k ↦ decide (k = k₀)) (fun _ ↦ isAdd)
      (fun _ ↦ track)
    let ω₀ : X → Bool := fun s ↦ decide (s.1 ∈ F.biUnion modeOrbit)
    F.card = 18 ∧
    (F.biUnion modeOrbit).card = 49 ∧
    ∃ hmem : ω₀ ∈ restrictedConfigs X F,
      ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F},
        Filter.Tendsto (fun β ↦ restrictedBoltzmann X F (-interactionHamiltonian mix) β ω)
          Filter.atTop (nhds (if ω = ⟨ω₀, hmem⟩ then 1 else 0)) := by
  intro w X F track mix ω₀
  have hFeq : F = firstSymbolRuleScales (by omega : 1 ≤ 12) w := by
    rw [show F = freezeStep X ∅ (firstSymbolRuleConfig (by omega) X ∅ w) from rfl,
      freezeStep_empty_firstSymbolRuleConfig]
    simp [X]
  have hmem : ω₀ ∈ restrictedConfigs X F := by
    rw [mem_restrictedConfigs_iff]; intro s hs
    simp only [ω₀, decide_eq_true_eq, Finset.mem_biUnion]
    exact ⟨s.1, hs, self_mem_modeOrbit s.1⟩
  have hFeq' : X ∩ firstSymbolRuleScales (by omega : 1 ≤ 12) w = F := by
    rw [hFeq]; simp [X]
  have hmem' : (fun s : X ↦
      decide (s.1 ∈ (X ∩ firstSymbolRuleScales (by omega : 1 ≤ 12) w).biUnion modeOrbit)) ∈
      restrictedConfigs X (X ∩ firstSymbolRuleScales (by omega : 1 ≤ 12) w) := by
    rw [hFeq']; exact hmem
  have ht := (tendsto_modesTrack_ge_mag_firstSymbolRule_atTop (by omega : 1 ≤ 12) isAdd k₀
    X w hVol hPlus hMinus hw hmem').1
  have htrans : ∀ (F' : Finset (Composition 12)), F' = F →
      ∀ (hm' : (fun s : X ↦ decide (s.1 ∈ F'.biUnion modeOrbit)) ∈ restrictedConfigs X F'),
      (∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F'},
        Filter.Tendsto (fun β ↦ restrictedBoltzmann X F' (-interactionHamiltonian
          (mixConsoleInteraction true (fun k ↦ decide (k = k₀)) (fun _ ↦ isAdd)
            (fun _ ↦ genericTrackInteraction X βVol βPlus βMinus eqWeights
              (modesTrackPlus 12 1 .ge true X F')
              (modesTrackMinus 12 1 .ge true X F')))) β ω)
          Filter.atTop (nhds (if ω = ⟨fun s : X ↦ decide (s.1 ∈ F'.biUnion modeOrbit), hm'⟩
            then 1 else 0))) →
      ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F},
        Filter.Tendsto (fun β ↦ restrictedBoltzmann X F (-interactionHamiltonian mix) β ω)
          Filter.atTop (nhds (if ω = ⟨ω₀, hmem⟩ then 1 else 0)) := by
    rintro _ rfl _ h _; exact h _
  exact ⟨hFeq ▸ card_firstSymbolRuleScales_thueMorse_12 hN,
    hFeq ▸ card_biUnion_modeOrbit_thueMorse_12 hN, hmem, htrans _ hFeq' hmem' ht⟩

/-! ### Example 9: Multitrack Minor/Major Thirds and Modes Transversals (`ex:multitrack`) -/

/-- Exact 12-TET counts for compositions with minor (`3`) and/or major (`4`) thirds (`L2163`,
`L2187`, `L2213–2218`): `282` with both (`transversalDim = 52`), `528` with neither, `1238`
with exclusively one (`P3 ≠ P4`), and `1520` with at least one (`transversalDim = 259`). -/
theorem card_thirds_partitions_12 :
    let P3 : Composition 12 → Prop := fun s ↦ 1 ≤ intervalCount 3 s
    let P4 : Composition 12 → Prop := fun s ↦ 1 ≤ intervalCount 4 s
    (Finset.univ.filter fun s ↦ P3 s ∧ P4 s).card = 282 ∧
    (Finset.univ.filter fun s ↦ ¬ P3 s ∧ ¬ P4 s).card = 528 ∧
    (Finset.univ.filter fun s ↦ P3 s ≠ P4 s).card = 1238 ∧
    (Finset.univ.filter fun s ↦ P3 s ∨ P4 s).card = 1520 ∧
    transversalDim (Finset.univ.filter fun s ↦ P3 s ∧ P4 s) = 52 ∧
    transversalDim (Finset.univ.filter fun s ↦ P3 s ∨ P4 s) = 259 := by
  classical
  intro P3 P4
  obtain ⟨h282, h52, h1520, h259⟩ := counts_minor_major_thirds_12
  let A_and := Finset.univ.filter fun s : Composition 12 ↦ P3 s ∧ P4 s
  let A_or := Finset.univ.filter fun s : Composition 12 ↦ P3 s ∨ P4 s
  let A_nor := Finset.univ.filter fun s : Composition 12 ↦ ¬ P3 s ∧ ¬ P4 s
  let A_xor := Finset.univ.filter fun s : Composition 12 ↦ P3 s ≠ P4 s
  have hcompl : A_orᶜ = A_nor := by
    ext s; simp only [A_or, A_nor, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h528 : A_nor.card = 528 := by
    have hc := Finset.card_add_card_compl A_or
    have hcard : Fintype.card (Composition 12) = 2048 := by
      rw [composition_card]; decide
    rw [hcompl, h1520, hcard] at hc
    omega
  have hpart : A_and ∪ A_xor = A_or := by
    ext s; simp only [A_and, A_xor, A_or, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq, eq_iff_iff]
    tauto
  have hdisj : Disjoint A_and A_xor := Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
    simp only [A_and, A_xor, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, eq_iff_iff]
      at hs1 hs2
    exact hs2 ⟨fun _ ↦ hs1.2, fun _ ↦ hs1.1⟩
  have h1238 : A_xor.card = 1238 := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hpart, h1520, h282] at hc; omega
  exact ⟨h282, h528, h1238, h1520, h52, h259⟩

private lemma mixConsoleInteraction_two_tracks {S : Type*} [Fintype S] (isAdd : Bool)
    (T₀ T₁ : LocalInteraction S) (A : Finset S) (ω : S → Bool) :
    mixConsoleInteraction true (fun _ : Fin 2 ↦ true) (fun _ ↦ isAdd)
        (fun k ↦ if k.1 = 0 then T₀ else T₁) A ω =
      if isAdd then T₀ A ω + T₁ A ω else min (T₀ A ω) (T₁ A ω) := by
  cases isAdd
  · have hm : (Finset.univ.filter fun k : Fin 2 ↦ true = true ∧ false = false).Nonempty :=
      ⟨0, by decide⟩
    rw [mixConsoleInteraction_eq_mult_of_add_zero _ _ _ _ _ hm (fun _ _ h ↦ by cases h)]
    simp [Finset.univ_fin2, Finset.inf'_insert, Finset.inf'_singleton]
  · rw [mixConsoleInteraction_eq_add_of_mult_zero _ _ _ _ _ (fun _ _ h ↦ by cases h)]
    simp [Fin.sum_univ_two]

private lemma isSingleSiteInteraction_mix_two {S : Type*} [Fintype S] (isAdd : Bool)
    {T₀ T₁ : LocalInteraction S} (h₀ : IsSingleSiteInteraction T₀)
    (h₁ : IsSingleSiteInteraction T₁) :
    IsSingleSiteInteraction (mixConsoleInteraction true (fun _ : Fin 2 ↦ true) (fun _ ↦ isAdd)
      (fun k ↦ if k.1 = 0 then T₀ else T₁)) :=
  isSingleSiteInteraction_mixConsoleInteraction true _ _ fun k ↦ by
    fin_cases k <;> assumption

private lemma interactionHamiltonian_thirds_two {n : ℕ} (isAdd : Bool)
    (X : Finset (Composition n)) (βVol3 βPlus3 βMinus3 βVol4 βPlus4 βMinus4 : ℝ)
    (eqW3 eqW4 : Fin n → ℝ) (ω : X → Bool) :
    let T3 := genericTrackInteraction X βVol3 βPlus3 βMinus3 eqW3
      (intervalTrackPlus n 3 1 .ge X) (intervalTrackMinus n 3 1 .ge X)
    let T4 := genericTrackInteraction X βVol4 βPlus4 βMinus4 eqW4
      (intervalTrackPlus n 4 1 .ge X) (intervalTrackMinus n 4 1 .ge X)
    let mix := mixConsoleInteraction true (fun _ : Fin 2 ↦ true) (fun _ ↦ isAdd)
      (fun k ↦ if k.1 = 0 then T3 else T4)
    interactionHamiltonian mix ω = ∑ s : X, mix {s} ω := by
  intro T3 T4 mix
  have hsingle : IsSingleSiteInteraction mix := isSingleSiteInteraction_mix_two isAdd
    (isSingleSiteInteraction_genericTrackInteraction _ _ _ _ _
      (fun _ ↦ isSingleSiteInteraction_intervalTrackPlus _ _ _ _ _ _)
      (fun _ ↦ isSingleSiteInteraction_intervalTrackMinus _ _ _ _ _ _))
    (isSingleSiteInteraction_genericTrackInteraction _ _ _ _ _
      (fun _ ↦ isSingleSiteInteraction_intervalTrackPlus _ _ _ _ _ _)
      (fun _ ↦ isSingleSiteInteraction_intervalTrackMinus _ _ _ _ _ _))
  rw [interactionHamiltonian_eq_sum_singletons hsingle]
  refine Finset.sum_congr rfl fun s _ ↦ mix.isLocal {s} _ ω fun y hy ↦ ?_
  rw [Finset.mem_singleton.mp hy]

private lemma intervalTrack_ge_singleton_eval {n : ℕ} (hn : 1 ≤ n) (X : Finset (Composition n))
    (m : ℕ) (βVol βPlus βMinus : ℝ) (eqW : Fin n → ℝ) (s : X) (ω : X → Bool) :
    genericTrackInteraction X βVol βPlus βMinus eqW
        (intervalTrackPlus n m 1 .ge X) (intervalTrackMinus n m 1 .ge X) {s} ω =
      iverson (ω s = true) * (βVol * eqW ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
        (if 1 ≤ intervalCount m s.1 then βPlus else -βMinus)) := by
  have hs_pos : 0 < s.1.length := s.1.length_pos_iff.mpr hn
  let k₀ : Fin n := ⟨s.1.length - 1, by have := s.1.length_le; omega⟩
  rw [genericTrackInteraction_apply]
  have hsum : (∑ k : Fin n, eqW k *
      (βPlus * intervalTrackPlus n m 1 .ge X k {s} ω -
        βMinus * intervalTrackMinus n m 1 .ge X k {s} ω)) =
      eqW k₀ * (βPlus * intervalTrackPlus n m 1 .ge X k₀ {s} ω -
        βMinus * intervalTrackMinus n m 1 .ge X k₀ {s} ω) := by
    refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k₀) h)
    have hne : s.1.length ≠ k.1 + 1 := fun heq ↦ hk (Fin.ext (by dsimp [k₀]; omega))
    simp [intervalTrackPlus_singleton, intervalTrackMinus_singleton, hne]
  rw [hsum, intervalTrackPlus_singleton, intervalTrackMinus_singleton]
  simp only [k₀, Nat.sub_add_cancel hs_pos, iverson_true_prop, mul_one]
  change _ = iverson (ω s = true) *
    (βVol * eqW k₀ * (if 1 ≤ intervalCount m s.1 then βPlus else -βMinus))
  have hiff : CompRel.ge.eval (intervalCount m s.1) 1 ↔ 1 ≤ intervalCount m s.1 :=
    CompRel.eval_ge _ _
  by_cases hP : 1 ≤ intervalCount m s.1
  · have hE : CompRel.ge.eval (intervalCount m s.1) 1 := hiff.mpr hP
    simp [hE, hP]; ring
  · have hE : ¬ CompRel.ge.eval (intervalCount m s.1) 1 := mt hiff.mp hP
    simp [hE, hP]; ring

/-- Example 9, multiplicative minor/major thirds (`ex:multitrack`, `L2160–2164`): for all positive
parameters `0 < βVol3, βPlus3, βMinus3, βVol4, βPlus4, βMinus4` and positive equalizer weights
`eqW3, eqW4 > 0` (including equal sliders `βPlus = βMinus`), mixing both `j = 1, ≥` interval tracks
multiplicatively concentrates `boltzmannDist` as `β → +∞` onto the unique Dirac state marking
`{s | 1 ≤ intervalCount 3 s ∧ 1 ≤ intervalCount 4 s}` (`282` scales in 12-TET). -/
theorem tendsto_multitrack_thirds_mult_atTop {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) {βVol3 βPlus3 βMinus3 βVol4 βPlus4 βMinus4 : ℝ}
    (hVol3 : 0 < βVol3) (hPlus3 : 0 < βPlus3) (hMinus3 : 0 < βMinus3)
    (hVol4 : 0 < βVol4) (hPlus4 : 0 < βPlus4) (hMinus4 : 0 < βMinus4)
    {eqW3 eqW4 : Fin n → ℝ} (hw3 : ∀ k, 0 < eqW3 k) (hw4 : ∀ k, 0 < eqW4 k)
    (ω : X → Bool) :
    let T3 := genericTrackInteraction X βVol3 βPlus3 βMinus3 eqW3
      (intervalTrackPlus n 3 1 .ge X) (intervalTrackMinus n 3 1 .ge X)
    let T4 := genericTrackInteraction X βVol4 βPlus4 βMinus4 eqW4
      (intervalTrackPlus n 4 1 .ge X) (intervalTrackMinus n 4 1 .ge X)
    let mix := mixConsoleInteraction true (fun _ : Fin 2 ↦ true) (fun _ ↦ false)
      (fun k ↦ if k.1 = 0 then T3 else T4)
    let ω₀ : X → Bool := fun s ↦ decide (1 ≤ intervalCount 3 s.1 ∧ 1 ≤ intervalCount 4 s.1)
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian mix) β ω)
      Filter.atTop (nhds (if ω = ω₀ then 1 else 0)) := by
  intro T3 T4 mix ω₀
  refine tendsto_boltzmannDist_neg_atTop_of_unique_max (interactionHamiltonian mix)
    (fun ω' hne ↦ ?_) ω
  rw [interactionHamiltonian_thirds_two false, interactionHamiltonian_thirds_two false]
  have hterm : ∀ s : X, (ω' s ≠ ω₀ s → mix {s} ω' < mix {s} ω₀) ∧
      mix {s} ω' ≤ mix {s} ω₀ := fun s ↦ by
    simp only [mix, mixConsoleInteraction_two_tracks, Bool.false_eq_true, ↓reduceIte,
      T3, T4, intervalTrack_ge_singleton_eval hn]
    let w3 : ℝ := βVol3 * eqW3 ⟨s.1.length - 1, by have := s.1.length_le; omega⟩
    let w4 : ℝ := βVol4 * eqW4 ⟨s.1.length - 1, by have := s.1.length_le; omega⟩
    have hw3_pos : 0 < w3 := mul_pos hVol3 (hw3 _)
    have hw4_pos : 0 < w4 := mul_pos hVol4 (hw4 _)
    have ha3 : 0 < w3 * βPlus3 := mul_pos hw3_pos hPlus3
    have ha4 : 0 < w4 * βPlus4 := mul_pos hw4_pos hPlus4
    have hm3 : 0 < w3 * βMinus3 := mul_pos hw3_pos hMinus3
    have hm4 : 0 < w4 * βMinus4 := mul_pos hw4_pos hMinus4
    by_cases hp3 : 1 ≤ intervalCount 3 s.1 <;> by_cases hp4 : 1 ≤ intervalCount 4 s.1
    · have h0 : ω₀ s = true := decide_eq_true ⟨hp3, hp4⟩
      cases ω' s <;> simp only [h0, hp3, hp4, ↓reduceIte, iverson_true_prop,
        Bool.false_eq_true, iverson_false_prop, zero_mul, one_mul, min_self]
      · have hlt : (0 : ℝ) < min (w3 * βPlus3) (w4 * βPlus4) := lt_min ha3 ha4
        exact ⟨fun _ ↦ hlt, hlt.le⟩
      · exact ⟨fun h ↦ absurd rfl h, le_rfl⟩
    · have h0 : ω₀ s = false := decide_eq_false (by simp [hp4])
      cases ω' s <;> simp only [h0, hp3, hp4, ↓reduceIte, iverson_true_prop,
        Bool.false_eq_true, iverson_false_prop, zero_mul, one_mul, mul_neg, neg_zero, min_self]
      · exact ⟨fun h ↦ absurd rfl h, le_rfl⟩
      · have hlt : min (w3 * βPlus3) (-(w4 * βMinus4)) < 0 :=
          (min_le_right _ _).trans_lt (by linarith)
        exact ⟨fun _ ↦ hlt, hlt.le⟩
    · have h0 : ω₀ s = false := decide_eq_false (by simp [hp3])
      cases ω' s <;> simp only [h0, hp3, hp4, ↓reduceIte, iverson_true_prop,
        Bool.false_eq_true, iverson_false_prop, zero_mul, one_mul, mul_neg, neg_zero, min_self]
      · exact ⟨fun h ↦ absurd rfl h, le_rfl⟩
      · have hlt : min (-(w3 * βMinus3)) (w4 * βPlus4) < 0 :=
          (min_le_left _ _).trans_lt (by linarith)
        exact ⟨fun _ ↦ hlt, hlt.le⟩
    · have h0 : ω₀ s = false := decide_eq_false (by simp [hp3])
      cases ω' s <;> simp only [h0, hp3, hp4, ↓reduceIte, iverson_true_prop,
        Bool.false_eq_true, iverson_false_prop, zero_mul, one_mul, mul_neg, neg_zero, min_self]
      · exact ⟨fun h ↦ absurd rfl h, le_rfl⟩
      · have hlt : min (-(w3 * βMinus3)) (-(w4 * βMinus4)) < 0 :=
          (min_le_left _ _).trans_lt (by linarith)
        exact ⟨fun _ ↦ hlt, hlt.le⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : X, ω' s₀ ≠ ω₀ s₀ := by
    by_contra hno; push Not at hno; exact hne (funext hno)
  exact Finset.sum_lt_sum (fun s _ ↦ (hterm s).2) ⟨s₀, Finset.mem_univ s₀, (hterm s₀).1 hs₀⟩

/-- Example 9, additive minor/major thirds (`ex:multitrack`, `L2165–2192`): when both `j = 1, ≥`
third tracks are combined additively with equal parameters `βVol, eqW, βPlus = βMinus = βP > 0`,
every mixed site `s` (`P3 s.1 ≠ P4 s.1`) has exact `Bernoulli(1/2)` marginal for all `β`, and
`boltzmannDist` concentrates uniformly (`2^(-mixedCount)`, i.e. `2^(-1238)` in 12-TET) onto
configurations satisfying Condition 2 (`P3 ∧ P4 → On`) and intended Condition 1
(`¬P3 ∧ ¬P4 → Off`). -/
theorem tendsto_multitrack_thirds_add_atTop {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) {βVol βP : ℝ} (hVol : 0 < βVol) (hP : 0 < βP)
    {eqW : Fin n → ℝ} (hw : ∀ k, 0 < eqW k) :
    let P3 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 3 s
    let P4 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 4 s
    let T3 := genericTrackInteraction X βVol βP βP eqW
      (intervalTrackPlus n 3 1 .ge X) (intervalTrackMinus n 3 1 .ge X)
    let T4 := genericTrackInteraction X βVol βP βP eqW
      (intervalTrackPlus n 4 1 .ge X) (intervalTrackMinus n 4 1 .ge X)
    let mix := mixConsoleInteraction true (fun _ : Fin 2 ↦ true) (fun _ ↦ true)
      (fun k ↦ if k.1 = 0 then T3 else T4)
    let mixedCount : ℕ := (Finset.univ.filter fun s : X ↦ P3 s.1 ≠ P4 s.1).card
    (∀ (β : ℝ) (s : X) (b : Bool), P3 s.1 ≠ P4 s.1 →
      singleSiteBernoulli (-mix) β s b = 1 / 2) ∧
    (∀ ω : X → Bool, Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian mix) β ω)
      Filter.atTop (nhds (if ∀ s : X, (P3 s.1 ∧ P4 s.1 → ω s = true) ∧
        (¬ P3 s.1 ∧ ¬ P4 s.1 → ω s = false) then ((2 ^ mixedCount : ℕ) : ℝ)⁻¹ else 0))) := by
  classical
  intro P3 P4 T3 T4 mix mixedCount
  let w : X → ℝ := fun s ↦
    let c := βVol * eqW ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP
    if P3 s.1 ∧ P4 s.1 then 2 * c else if ¬ P3 s.1 ∧ ¬ P4 s.1 then -(2 * c) else 0
  have hmix_eval : ∀ (s : X) (ω' : X → Bool),
      mix {s} ω' = iverson (ω' s = true) * w s := fun s ω' ↦ by
    simp only [mix, mixConsoleInteraction_two_tracks, ↓reduceIte, T3, T4,
      intervalTrack_ge_singleton_eval hn, w]
    by_cases h3 : P3 s.1 <;> by_cases h4 : P4 s.1 <;> dsimp only [P3, P4] at h3 h4 ⊢ <;>
      simp [h3, h4] <;> ring
  let C : ℝ := (∑ s : X, w s) / 2
  have hiv : ∀ b : Bool, iverson (b = true) = (1 + isingSpin b) / 2 := fun b ↦ by
    cases b <;> norm_num [iverson_def, isingSpin_def]
  have hE : ∀ ω' : X → Bool,
      interactionHamiltonian mix ω' = spinLinearEnergy (fun s ↦ w s / 2) ω' + C := fun ω' ↦ by
    dsimp only [C]
    rw [interactionHamiltonian_thirds_two true,
      Finset.sum_congr rfl fun s _ ↦ hmix_eval s ω', spinLinearEnergy_def, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hiv (ω' s)]; ring
  have hw_pos : ∀ s : X, 0 < w s / 2 ↔ P3 s.1 ∧ P4 s.1 := fun s ↦ by
    dsimp only [w]
    have hc : 0 < βVol * eqW ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP :=
      mul_pos (mul_pos hVol (hw _)) hP
    by_cases h3 : P3 s.1 <;> by_cases h4 : P4 s.1 <;> simp [h3, h4] <;> linarith
  have hw_neg : ∀ s : X, w s / 2 < 0 ↔ ¬ P3 s.1 ∧ ¬ P4 s.1 := fun s ↦ by
    dsimp only [w]
    have hc : 0 < βVol * eqW ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP :=
      mul_pos (mul_pos hVol (hw _)) hP
    by_cases h3 : P3 s.1 <;> by_cases h4 : P4 s.1 <;> simp [h3, h4] <;> linarith
  have hw_zero : ∀ s : X, w s / 2 = 0 ↔ P3 s.1 ≠ P4 s.1 := fun s ↦ by
    have hp := hw_pos s; have hn' := hw_neg s
    constructor
    · intro h0 heq; have h := eq_iff_iff.mp heq
      by_cases h3 : P3 s.1
      · exact absurd (hp.mpr ⟨h3, h.mp h3⟩) (by linarith)
      · exact absurd (hn'.mpr ⟨h3, mt h.mpr h3⟩) (by linarith)
    · intro hne; by_contra h0
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact hne (eq_iff_iff.mpr ⟨fun h3 ↦ absurd h3 (hn'.mp hlt).1,
          fun h4 ↦ absurd h4 (hn'.mp hlt).2⟩)
      · exact hne (eq_iff_iff.mpr ⟨fun _ ↦ (hp.mp hgt).2, fun _ ↦ (hp.mp hgt).1⟩)
  refine ⟨fun β s b hmix_s ↦ ?_, fun ω ↦ ?_⟩
  · refine singleSiteBernoulli_eq_half (-mix) β s ?_ b
    have h0 : w s = 0 := by have := (hw_zero s).mpr hmix_s; linarith
    simp [hmix_eval s _, h0]
  · have hshift : ∀ β, boltzmannDist (-interactionHamiltonian mix) β ω =
        boltzmannDist (-spinLinearEnergy (fun s ↦ w s / 2)) β ω := fun β ↦ by
      rw [boltzmannDist_apply, boltzmannDist_apply, partitionFunction_def, partitionFunction_def]
      have harg : ∀ ω', -β * (-interactionHamiltonian mix ω') =
          -β * (-spinLinearEnergy (fun s ↦ w s / 2) ω') + β * C := fun ω' ↦ by rw [hE ω']; ring
      simp only [Pi.neg_apply]
      simp_rw [harg, Real.exp_add, ← Finset.sum_mul]
      rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
    simp_rw [hshift]
    have ht := tendsto_boltzmannDist_neg_spinLinearEnergy_degenerate_atTop (fun s ↦ w s / 2) ω
    have hc_eq : (Finset.univ.filter fun s : X ↦ w s / 2 = 0).card = mixedCount :=
      congrArg Finset.card (Finset.filter_congr fun s _ ↦ hw_zero s)
    have hp_eq : (∀ s : X, (0 < w s / 2 → ω s = true) ∧ (w s / 2 < 0 → ω s = false)) ↔
        (∀ s : X, (P3 s.1 ∧ P4 s.1 → ω s = true) ∧ (¬ P3 s.1 ∧ ¬ P4 s.1 → ω s = false)) := by
      simp only [hw_pos, hw_neg]
    dsimp only at ht; rw [hc_eq] at ht; simp only [hp_eq] at ht; exact ht

/-- Literal vs. intended Condition 1 (`ex:multitrack`, `L2172` vs. `L2167, L2187, L2213`):
reading Condition 1 literally ("no 3 or no 4 → Off") together with Condition 2 ("both 3 and 4 →
On") forces the unique deterministic `282`-scale configuration instead of random configurations on
`1238` mixed sites or the `1520`-scale `Freeze` set (`transversalDim = 259`). -/
theorem cond1Strict_and_cond2_iff {n : ℕ} (X : Finset (Composition n)) (ω : X → Bool) :
    ((∀ s : X, (¬ 1 ≤ intervalCount 3 s.1 ∨ ¬ 1 ≤ intervalCount 4 s.1) → ω s = false) ∧
      (∀ s : X, (1 ≤ intervalCount 3 s.1 ∧ 1 ≤ intervalCount 4 s.1) → ω s = true)) ↔
    ω = fun s : X ↦ decide (1 ≤ intervalCount 3 s.1 ∧ 1 ≤ intervalCount 4 s.1) := by
  constructor
  · rintro ⟨h1, h2⟩; ext s
    by_cases h : 1 ≤ intervalCount 3 s.1 ∧ 1 ≤ intervalCount 4 s.1
    · rw [h2 s h, decide_eq_true h]
    · have hor : ¬ 1 ≤ intervalCount 3 s.1 ∨ ¬ 1 ≤ intervalCount 4 s.1 := not_and_or.mp h
      rw [h1 s hor, decide_eq_false h]
  · rintro rfl; refine ⟨fun s hor ↦ decide_eq_false ?_, fun s hand ↦ decide_eq_true hand⟩
    exact not_and_or.mpr hor

/-- `Subspace` and `Freeze` extraction on the additive thirds equilibrium (`L2177–2192`):
starting from `X₀ = Finset.univ`, any `Subspace` chain over equilibrium samples (`P3 ∧ P4 → On`,
`¬P3 ∧ ¬P4 → Off`) where every mixed site hits `false` stabilizes at the `282` `P3 ∧ P4` scales,
and any `Freeze` chain where every mixed/both site hits `true` stabilizes at the `1520` `P3 ∨ P4`
scales. -/
theorem subspace_and_freeze_thirds_chains {n : ℕ} (X₀ : Finset (Composition n)) :
    let P3 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 3 s
    let P4 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 4 s
    (∀ (X : ℕ → Finset (Composition n)) (ω : ∀ j, X j → Bool),
      (∀ j, X (j + 1) = subspaceStep (X j) (ω j)) → X 0 = X₀ →
      (∀ j (s : X j), P3 s.1 ∧ P4 s.1 → ω j s = true) →
      (∀ s ∈ X₀, ¬ (P3 s ∧ P4 s) → ∃ j, ∃ h : s ∈ X j, ω j ⟨s, h⟩ = false) →
      ∃ M₀ : ℕ, (∀ k, X (M₀ + k) = X M₀) ∧ X M₀ = X₀.filter fun s ↦ P3 s ∧ P4 s) ∧
    (∀ (F : ℕ → Finset (Composition n)) (ω : ℕ → X₀ → Bool),
      F 0 = ∅ → (∀ j, F (j + 1) = freezeStep X₀ (F j) (ω j)) →
      (∀ j (s : X₀), ¬ (P3 s.1 ∨ P4 s.1) → ω j s = false) →
      (∀ s : X₀, P3 s.1 ∨ P4 s.1 → ∃ j, ω j s = true) →
      ∃ M₀ : ℕ, (∀ k, F (M₀ + k) = F M₀) ∧ F M₀ = X₀.filter fun s ↦ P3 s ∨ P4 s) := by
  classical
  intro P3 P4
  have h1 := (subspace_and_freeze_chain_interval X₀ (fun s ↦ P3 s ∧ P4 s)).1
  have h2 := (subspace_and_freeze_chain_interval X₀ (fun s ↦ ¬ (P3 s ∨ P4 s))).2
  refine ⟨h1, fun F ω h0 hc hfalse htrue ↦ ?_⟩
  obtain ⟨M₀, hstab, heq⟩ := h2 F ω h0 hc hfalse (fun s hs ↦ htrue s (not_not.mp hs))
  refine ⟨M₀, hstab, heq.trans ?_⟩
  congr 1; ext s; simp only [not_not]

/-- Refutation of simultaneous satisfaction of Conditions 2 and 3 in 12-TET (`ex:multitrack`,
`L2206–2207`): the distinct cyclic shifts `[3, 4, 5]` and `[4, 5, 3]` lie in the same mode orbit
and both contain a `3` and a `4`, so no configuration on `𝒞₁₂` can set all `P3 ∧ P4` sites `On`
while keeping `≤ 1` `On` site per mode orbit. -/
theorem not_exists_cond2_and_cond3_12 :
    let X : Finset (Composition 12) := Finset.univ
    ¬ ∃ ω : X → Bool,
      (∀ s : X, 1 ≤ intervalCount 3 s.1 ∧ 1 ≤ intervalCount 4 s.1 → ω s = true) ∧
      (∀ A ∈ orbitRegions X, onCount A ω ≤ 1) := by
  intro X ⟨ω, h2, h3⟩
  let s₁ : Composition 12 := ⟨[3, 4, 5], by decide, by decide⟩
  let s₂ : Composition 12 := ⟨[4, 5, 3], by decide, by decide⟩
  let x₁ : X := ⟨s₁, Finset.mem_univ s₁⟩
  let x₂ : X := ⟨s₂, Finset.mem_univ s₂⟩
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have := congrArg (fun x : X ↦ x.1.blocks) h; simp [x₁, x₂, s₁, s₂] at this
  have hx₁_on : ω x₁ = true :=
    h2 x₁ ⟨by rw [intervalCount_def]; decide, by rw [intervalCount_def]; decide⟩
  have hx₂_on : ω x₂ = true :=
    h2 x₂ ⟨by rw [intervalCount_def]; decide, by rw [intervalCount_def]; decide⟩
  have hx₂_orb : x₂ ∈ orbitIn X s₁ := mem_orbitIn_iff.mpr
    (mem_modeOrbit_iff_exists_nat.mpr ⟨1, Composition.ext (by simp [x₂, s₁, s₂])⟩)
  have hle := h3 (orbitIn X s₁) (mem_orbitRegions_iff.mpr (isOrbitRegion_iff.mpr ⟨x₁, rfl⟩))
  have hge2 : 2 ≤ ((orbitIn X s₁).filter (fun y ↦ ω y = true)).card := by
    have hsub : {x₁, x₂} ⊆ (orbitIn X s₁).filter (fun y ↦ ω y = true) := by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_filter.mpr ⟨mem_orbitIn_iff.mpr (self_mem_modeOrbit s₁), hx₁_on⟩
      · rw [Finset.mem_singleton.mp hy']
        exact Finset.mem_filter.mpr ⟨hx₂_orb, hx₂_on⟩
    exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
  rw [onCount_eq_card_filter] at hle
  have : (2 : ℝ) ≤ ((orbitIn X s₁).filter fun y ↦ ω y = true).card := by exact_mod_cast hge2
  linarith

private lemma modesTrack_le_one_singleton_eq_zero {n : ℕ} (X F : Finset (Composition n))
    (k : Fin n) (s : X) (ω : X → Bool) :
    modesTrackPlus n 1 .le false X F k {s} ω = 0 ∧
    modesTrackMinus n 1 .le false X F k {s} ω = 0 := by
  refine ⟨by simp [modesTrackPlus_def], ?_⟩
  rw [modesTrackMinus_def]; dsimp only; split_ifs
  · have hle : onCount ({s} : Finset X) ω ≤ 1 := by
      rw [onCount_singleton]; by_cases h : ω s = true <;> simp [h]
    rw [effectiveOnCount_false, Nat.cast_one, iverson_false _ (not_lt.mpr hle)]
  · rfl

private lemma mixConsoleInteraction_three_addThirds_multModes {S : Type*} [Fintype S]
    (T₀ T₁ T₂ : LocalInteraction S) (A : Finset S) (ω : S → Bool)
    (hT₂ : ∀ ω' : S → Bool, T₂ A ω' = 0) :
    mixConsoleInteraction true (fun _ : Fin 3 ↦ true) (fun k ↦ decide (k.1 < 2))
        (fun k ↦ if k.1 = 0 then T₀ else if k.1 = 1 then T₁ else T₂) A ω =
      T₀ A ω + T₁ A ω := by
  have ha : (Finset.univ.filter fun k : Fin 3 ↦ true = true ∧ decide (k.1 < 2) = true) =
      {0, 1} := by ext k; fin_cases k <;> decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [mixConsoleInteraction_eq_add_of_mult_zero]
  · rw [ha, Finset.sum_pair h01]; rfl
  · intro k _ hk ω'; fin_cases k <;> first | exact absurd hk (by decide) | exact hT₂ ω'

private lemma mixConsoleInteraction_three_multThirds_addModes {S : Type*} [Fintype S]
    (T₀ T₁ T₂ : LocalInteraction S) (A : Finset S) (ω : S → Bool)
    (hT₂ : ∀ ω' : S → Bool, T₂ A ω' = 0) :
    mixConsoleInteraction true (fun _ : Fin 3 ↦ true) (fun k ↦ decide (k.1 = 2))
        (fun k ↦ if k.1 = 0 then T₀ else if k.1 = 1 then T₁ else T₂) A ω =
      min (T₀ A ω) (T₁ A ω) := by
  have hm_ne : (Finset.univ.filter fun k : Fin 3 ↦
      true = true ∧ decide (k.1 = 2) = false).Nonempty := ⟨0, by decide⟩
  rw [mixConsoleInteraction_eq_mult_of_add_zero _ _ _ _ _ hm_ne]
  · refine le_antisymm
      (le_min (Finset.inf'_le (b := (0 : Fin 3)) _ (by decide))
        (Finset.inf'_le (b := (1 : Fin 3)) _ (by decide)))
      (Finset.le_inf' _ _ fun k hk ↦ ?_)
    rw [Finset.mem_filter] at hk
    fin_cases k <;> first
      | exact min_le_left _ _ | exact min_le_right _ _ | exact absurd hk.2 (by decide)
  · intro k _ hk ω'; fin_cases k <;> first | exact absurd hk (by decide) | exact hT₂ ω'

private lemma modesTrack_le_one_eval_of_mem_orbitRegions {n : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) (βVolM βPlusM βMinusM : ℝ) (eqWM : Fin n → ℝ)
    {A : Finset X} (hA : A ∈ orbitRegions X) (ω : X → Bool) :
    genericTrackInteraction X βVolM βPlusM βMinusM eqWM
        (modesTrackPlus n 1 .le false X F) (modesTrackMinus n 1 .le false X F) A ω =
      -(βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
        iverson ((1 : ℝ) < onCount A ω)) := by
  rcases isOrbitRegion_iff.mp (mem_orbitRegions_iff.mp hA) with ⟨s₀, rfl⟩
  have hs₀_pos : 0 < s₀.1.length := s₀.1.length_pos_iff.mpr hn
  let k₀ : Fin n := ⟨s₀.1.length - 1, by have := s₀.1.length_le; omega⟩
  have hlen_k₀ : ∀ y ∈ orbitIn X s₀.1, y.1.length = k₀.1 + 1 := fun y hy ↦ by
    rw [orbitIn_length_eq X s₀.1 hy]; dsimp [k₀]; omega
  rw [genericTrackInteraction_apply, Finset.sum_eq_single k₀]
  · rw [modesTrackPlus_def, modesTrackMinus_def]; dsimp only
    rw [ite_self,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨isOrbitRegion_iff.mpr ⟨s₀, rfl⟩, hlen_k₀⟩ h),
      effectiveOnCount_false, Nat.cast_one]
    have hk₀ : (⟨orbitLength X (orbitIn X s₀.1) - 1,
        by have := orbitLength_le X (orbitIn X s₀.1); omega⟩ : Fin n) = k₀ :=
      Fin.ext (by simp [orbitLength_orbitIn, k₀])
    rw [hk₀]; ring
  · intro k _ hk
    have hnot : ¬ (IsOrbitRegion X (orbitIn X s₀.1) ∧ ∀ y ∈ orbitIn X s₀.1,
        y.1.length = k.1 + 1) := fun ⟨_, hall⟩ ↦ hk (Fin.ext (by
      have := hall s₀ (mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1))
      dsimp [k₀]; omega))
    rw [modesTrackPlus_def, modesTrackMinus_def]; dsimp only
    rw [ite_self, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]; ring
  · exact fun hk ↦ absurd (Finset.mem_univ k₀) hk

private lemma card_orbitIn_le {n : ℕ} (hn : 1 ≤ n) (X : Finset (Composition n)) (s₀ : X) :
    (orbitIn X s₀.1).card ≤ n := by
  have himg : (orbitIn X s₀.1).image Subtype.val ⊆ modeOrbit s₀.1 := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    exact mem_orbitIn_iff.mp hz
  have hsub := (Finset.card_image_of_injective (orbitIn X s₀.1) Subtype.val_injective).symm.trans_le
    (Finset.card_le_card himg)
  have hdvd : (modeOrbit s₀.1).card ∣ s₀.1.length := card_modeOrbit_dvd_length hn s₀.1
  have hpos : 0 < s₀.1.length := s₀.1.length_pos_iff.mpr hn
  exact hsub.trans ((Nat.le_of_dvd hpos hdvd).trans s₀.1.length_le)

private lemma genericTrack_modesLe_singleton_eq_zero {n : ℕ}
    (X F : Finset (Composition n)) (βVolM βPlusM βMinusM : ℝ) (eqWM : Fin n → ℝ)
    (s : X) (ω : X → Bool) :
    genericTrackInteraction X βVolM βPlusM βMinusM eqWM
      (modesTrackPlus n 1 .le false X F) (modesTrackMinus n 1 .le false X F) {s} ω = 0 := by
  rw [genericTrackInteraction_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
  have hm := modesTrack_le_one_singleton_eq_zero X F k s ω; rw [hm.1, hm.2]; ring

private lemma isSingleSite_intervalTrack_ge {n : ℕ} (m : ℕ) (X : Finset (Composition n))
    (βVol βPlus βMinus : ℝ) (eqW : Fin n → ℝ) :
    IsSingleSiteInteraction (genericTrackInteraction X βVol βPlus βMinus eqW
      (intervalTrackPlus n m 1 .ge X) (intervalTrackMinus n m 1 .ge X)) :=
  isSingleSiteInteraction_genericTrackInteraction _ _ _ _ _
    (fun _ ↦ isSingleSiteInteraction_intervalTrackPlus _ _ _ _ _ _)
    (fun _ ↦ isSingleSiteInteraction_intervalTrackMinus _ _ _ _ _ _)

private lemma interactionHamiltonian_thirds_plus_modes_eq_sum_orbitRegions {n : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) (βVol βP βMinus3 βMinus4 : ℝ) (eqW : Fin n → ℝ)
    (βVolM βPlusM βMinusM : ℝ) (eqWM : Fin n → ℝ) (isAddThirds : Bool) (ω : X → Bool) :
    let T3 := genericTrackInteraction X βVol βP βMinus3 eqW
      (intervalTrackPlus n 3 1 .ge X) (intervalTrackMinus n 3 1 .ge X)
    let T4 := genericTrackInteraction X βVol βP βMinus4 eqW
      (intervalTrackPlus n 4 1 .ge X) (intervalTrackMinus n 4 1 .ge X)
    let Mle := genericTrackInteraction X βVolM βPlusM βMinusM eqWM
      (modesTrackPlus n 1 .le false X F) (modesTrackMinus n 1 .le false X F)
    let isAdd : Fin 3 → Bool :=
      if isAddThirds then (fun k ↦ decide (k.1 < 2)) else (fun k ↦ decide (k.1 = 2))
    let mix := mixConsoleInteraction true (fun _ : Fin 3 ↦ true) isAdd
      (fun k ↦ if k.1 = 0 then T3 else if k.1 = 1 then T4 else Mle)
    interactionHamiltonian mix ω =
      ∑ A ∈ orbitRegions X,
        ((∑ s ∈ A, mix {s} ω) -
          βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
            iverson ((1 : ℝ) < onCount A ω)) := by
  classical
  intro T3 T4 Mle isAdd mix
  have hT3_ns : ∀ (A : Finset X) (ω' : X → Bool), A.card ≠ 1 → T3 A ω' = 0 := fun A ω' hA ↦
    (isSingleSiteInteraction_iff.mp (isSingleSite_intervalTrack_ge 3 X _ _ _ _)) A
      (fun ⟨x, hx⟩ ↦ hA (hx ▸ Finset.card_singleton x)) ω'
  have hT4_ns : ∀ (A : Finset X) (ω' : X → Bool), A.card ≠ 1 → T4 A ω' = 0 := fun A ω' hA ↦
    (isSingleSiteInteraction_iff.mp (isSingleSite_intervalTrack_ge 4 X _ _ _ _)) A
      (fun ⟨x, hx⟩ ↦ hA (hx ▸ Finset.card_singleton x)) ω'
  have hM_norb : ∀ (A : Finset X) (ω' : X → Bool), ¬ IsOrbitRegion X A → Mle A ω' = 0 :=
    fun A ω' hA ↦ by
      rw [genericTrackInteraction_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      have hp : modesTrackPlus n 1 .le false X F k A ω' = 0 := by simp [modesTrackPlus_def]
      have hm : modesTrackMinus n 1 .le false X F k A ω' = 0 := by
        rw [modesTrackMinus_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hA]
      rw [hp, hm]; ring
  have hmix_zero : ∀ A : Finset X, (∀ ω', T3 A ω' = 0) → (∀ ω', T4 A ω' = 0) →
      (∀ ω', Mle A ω' = 0) → mix A ω = 0 := fun A h3 h4 hm ↦ by
    rw [mixConsoleInteraction_eq_add_of_mult_zero]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      fin_cases k
      · exact h3 ω
      · exact h4 ω
      · exact hm ω
    · intro k _ _ ω'; fin_cases k
      · exact h3 ω'
      · exact h4 ω'
      · exact hm ω'
  let S_sing : Finset (Finset X) := Finset.univ.image fun s : X ↦ ({s} : Finset X)
  let S_orb2 : Finset (Finset X) := (orbitRegions X).filter fun A ↦ 2 ≤ A.card
  have hdisj : Disjoint S_sing S_orb2 := Finset.disjoint_left.mpr fun A h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    have := (Finset.mem_filter.mp h2).2; simp at this
  have hsupp : ∀ A : Finset X, A ∉ S_sing ∪ S_orb2 → mix A ω = 0 := fun A hA ↦ by
    rw [Finset.mem_union, not_or] at hA
    have hcard : A.card ≠ 1 := fun h1 ↦ by
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
      exact hA.1 (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    have hM0 : ∀ ω', Mle A ω' = 0 := fun ω' ↦ by
      by_cases horb : IsOrbitRegion X A
      · have hlt2 : ¬ 2 ≤ A.card := fun h2 ↦
          hA.2 (Finset.mem_filter.mpr ⟨mem_orbitRegions_iff.mpr horb, h2⟩)
        rcases isOrbitRegion_iff.mp horb with ⟨s₀, rfl⟩
        have := Finset.card_pos.mpr ⟨s₀, mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)⟩
        omega
      · exact hM_norb A ω' horb
    exact hmix_zero A (fun ω' ↦ hT3_ns A ω' hcard) (fun ω' ↦ hT4_ns A ω' hcard) hM0
  rw [interactionHamiltonian_def, ← Finset.sum_subset (Finset.subset_univ (S_sing ∪ S_orb2))
      (fun A _ h ↦ hsupp A h), Finset.sum_union hdisj]
  have h1 : (∑ A ∈ S_sing, mix A ω) = ∑ A ∈ orbitRegions X, ∑ s ∈ A, mix {s} ω := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h), sum_orbitRegions]
  have h2 : (∑ A ∈ S_orb2, mix A ω) = ∑ A ∈ orbitRegions X,
      -(βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
        iverson ((1 : ℝ) < onCount A ω)) := by
    have hM_orb : ∀ A ∈ orbitRegions X, mix A ω = if 2 ≤ A.card then
        -(βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
          iverson ((1 : ℝ) < onCount A ω)) else mix A ω := fun A hA ↦ by
      split_ifs with h2
      · have hcard : A.card ≠ 1 := by omega
        have hm := modesTrack_le_one_eval_of_mem_orbitRegions hn X F βVolM βPlusM βMinusM eqWM hA ω
        have heq : mix A ω = Mle A ω := by
          cases isAddThirds
          · have ha' : (Finset.univ.filter fun k : Fin 3 ↦
                true = true ∧ decide (k.1 = 2) = true) = {2} := by
              ext k; fin_cases k <;> decide
            dsimp only [mix, isAdd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [mixConsoleInteraction_eq_add_of_mult_zero]
            · rw [ha', Finset.sum_singleton]; rfl
            · intro k _ hk ω'; fin_cases k <;> first
                | exact hT3_ns A ω' hcard | exact hT4_ns A ω' hcard | exact absurd hk (by decide)
          · have hm_ne : (Finset.univ.filter fun k : Fin 3 ↦
                true = true ∧ decide (k.1 < 2) = false).Nonempty := ⟨2, by decide⟩
            dsimp only [mix, isAdd]; simp only [↓reduceIte]
            rw [mixConsoleInteraction_eq_mult_of_add_zero _ _ _ _ _ hm_ne]
            · refine le_antisymm (Finset.inf'_le (b := (2 : Fin 3)) _ (by decide))
                (Finset.le_inf' _ _ fun k hk ↦ ?_)
              rw [Finset.mem_filter] at hk
              fin_cases k <;> first | exact absurd hk.2 (by decide) | exact le_rfl
            · intro k _ hk ω'; fin_cases k <;> first
                | exact hT3_ns A ω' hcard | exact hT4_ns A ω' hcard | exact absurd hk (by decide)
        exact heq.trans hm
      · rfl
    rw [Finset.sum_congr rfl fun A hA ↦ (hM_orb A (Finset.mem_filter.mp hA).1).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hA).2 h)]
    rw [← Finset.sum_filter_add_sum_filter_not (orbitRegions X) (fun A ↦ 2 ≤ A.card)]
    have hzero : (∑ A ∈ (orbitRegions X).filter (fun A ↦ ¬ 2 ≤ A.card),
        -(βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
          iverson ((1 : ℝ) < onCount A ω))) = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hA
        rcases isOrbitRegion_iff.mp (mem_orbitRegions_iff.mp hmem) with ⟨s₀, rfl⟩
        have hpos : 0 < (orbitIn X s₀.1).card :=
          Finset.card_pos.mpr ⟨s₀, mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (orbitIn X s₀.1).card = 1)
        have hon : onCount (orbitIn X s₀.1) ω ≤ 1 := by
          rw [hx, onCount_singleton]; by_cases h : ω x = true <;> simp [h]
        rw [iverson_false _ (not_lt.mpr hon), mul_zero, neg_zero]
    rw [hzero, add_zero]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ by ring

private lemma bool_filter_card_le {S : Type*} (A : Finset S) (ω : S → Bool) :
    (A.filter fun y ↦ ω y = true).card ≤ A.card := Finset.card_filter_le A _

private lemma bool_filter_card_eq_zero_iff {S : Type*} (A : Finset S) (ω : S → Bool) :
    (A.filter fun y ↦ ω y = true).card = 0 ↔ ∀ y ∈ A, ω y = false := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h y hy ↦ Bool.eq_false_iff.mpr (h hy),
    fun h y hy ht ↦ by rw [h y hy] at ht; cases ht⟩

private lemma thirds_orbit_trichotomy {n : ℕ} {X : Finset (Composition n)}
    {A : Finset X} (hA : A ∈ orbitRegions X) :
    (∀ y ∈ A, 1 ≤ intervalCount 3 y.1 ∧ 1 ≤ intervalCount 4 y.1) ∨
    (∀ y ∈ A, ¬ 1 ≤ intervalCount 3 y.1 ∧ ¬ 1 ≤ intervalCount 4 y.1) ∨
    (∀ y ∈ A, (1 ≤ intervalCount 3 y.1) ≠ (1 ≤ intervalCount 4 y.1)) := by
  rcases isOrbitRegion_iff.mp (mem_orbitRegions_iff.mp hA) with ⟨s₀, rfl⟩
  have hinv : ∀ y ∈ orbitIn X s₀.1,
      (1 ≤ intervalCount 3 y.1 ↔ 1 ≤ intervalCount 3 s₀.1) ∧
      (1 ≤ intervalCount 4 y.1 ↔ 1 ≤ intervalCount 4 s₀.1) := fun y hy ↦ by
    have hm := mem_orbitIn_iff.mp hy
    simp only [intervalCount_eq_of_mem_modeOrbit 3 hm,
      intervalCount_eq_of_mem_modeOrbit 4 hm, and_self]
  by_cases h3 : 1 ≤ intervalCount 3 s₀.1 <;> by_cases h4 : 1 ≤ intervalCount 4 s₀.1
  · exact .inl fun y hy ↦ ⟨(hinv y hy).1.mpr h3, (hinv y hy).2.mpr h4⟩
  · exact .inr <| .inr fun y hy ↦ by simp [(hinv y hy).1.mpr h3, mt (hinv y hy).2.mp h4]
  · exact .inr <| .inr fun y hy ↦ by simp [mt (hinv y hy).1.mp h3, (hinv y hy).2.mpr h4]
  · exact .inr <| .inl fun y hy ↦ ⟨mt (hinv y hy).1.mp h3, mt (hinv y hy).2.mp h4⟩

private lemma onCount_le_one_of_modeTransversal {n : ℕ} {X S T : Finset (Composition n)}
    (hTS : T ⊆ S) (hT : IsModeTransversal S T) (ω : X → Bool)
    (hω : ∀ s : X, ω s = true ↔ s.1 ∈ T) {A : Finset X} (hA : A ∈ orbitRegions X) :
    onCount A ω ≤ 1 := by
  classical
  rcases isOrbitRegion_iff.mp (mem_orbitRegions_iff.mp hA) with ⟨s₀, rfl⟩
  rw [onCount_eq_card_filter, Nat.cast_le_one]
  refine Finset.card_le_one.mpr fun x hx y hy ↦ Subtype.ext ?_
  obtain ⟨hxA, hxt⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyA, hyt⟩ := Finset.mem_filter.mp hy
  have hxT : x.1 ∈ T := (hω x).mp hxt
  have hyT : y.1 ∈ T := (hω y).mp hyt
  have hy_orb : y.1 ∈ modeOrbit x.1 := by
    rw [modeOrbit_eq_of_mem (mem_orbitIn_iff.mp hxA)]; exact mem_orbitIn_iff.mp hyA
  obtain ⟨t, _, huniq⟩ := (isModeTransversal_iff.mp hT).2 x.1 (hTS hxT)
  exact (huniq x.1 ⟨hxT, self_mem_modeOrbit x.1⟩).trans (huniq y.1 ⟨hyT, hy_orb⟩).symm

private lemma filter_card_eq_one_of_modeTransversal {n : ℕ} {X S T : Finset (Composition n)}
    (hTS : T ⊆ S) (hSX : S ⊆ X) (hT : IsModeTransversal S T) (ω : X → Bool)
    (hω : ∀ s : X, ω s = true ↔ s.1 ∈ T) {A : Finset X} (hA : A ∈ orbitRegions X)
    (hS : ∀ y ∈ A, y.1 ∈ S) :
    (A.filter fun y ↦ ω y = true).card = 1 := by
  classical
  rcases isOrbitRegion_iff.mp (mem_orbitRegions_iff.mp hA) with ⟨s₀, rfl⟩
  have hs₀S : s₀.1 ∈ S := hS s₀ (mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1))
  obtain ⟨t, ⟨htT, hts⟩, huniq⟩ := (isModeTransversal_iff.mp hT).2 s₀.1 hs₀S
  have htX : t ∈ X := hSX (hTS htT)
  have hfilt : (orbitIn X s₀.1).filter (fun y ↦ ω y = true) = {⟨t, htX⟩} := by
    ext y; simp only [Finset.mem_filter, mem_orbitIn_iff, Finset.mem_singleton, hω]
    exact ⟨fun ⟨hy, hyT⟩ ↦ Subtype.ext (huniq y.1 ⟨hyT, hy⟩), fun heq ↦ heq ▸ ⟨hts, htT⟩⟩
  rw [hfilt, Finset.card_singleton]

private lemma isModeTransversal_of_orbit_card_eq_one {n : ℕ} (X : Finset (Composition n))
    (P : Composition n → Prop) [DecidablePred P] (ω : X → Bool)
    (hinv : ∀ ⦃x y : Composition n⦄, y ∈ modeOrbit x → P x → P y)
    (hoff : ∀ s : X, ¬ P s.1 → ω s = false)
    (horb : ∀ A ∈ orbitRegions X, (∀ y ∈ A, P y.1) → (A.filter fun y ↦ ω y = true).card = 1) :
    let S : Finset (Composition n) := X.filter P
    let T : Finset (Composition n) := Finset.univ.filter fun s ↦ ∃ h : s ∈ X, ω ⟨s, h⟩ = true
    IsModeTransversal S T ∧ T.card = transversalDim S := by
  classical
  intro S T
  have hT_tr : IsModeTransversal S T := by
    rw [isModeTransversal_iff]
    refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨htX, ht_on⟩ := by simpa [T] using ht
      have hP : P t := by
        by_contra hnot
        have := hoff ⟨t, htX⟩ hnot
        rw [this] at ht_on; cases ht_on
      exact ⟨t, Finset.mem_filter.mpr ⟨htX, hP⟩, self_mem_modeOrbit t⟩
    · obtain ⟨hsX, hsP⟩ := Finset.mem_filter.mp hs
      let A := orbitIn X s
      have hA : A ∈ orbitRegions X :=
        mem_orbitRegions_iff.mpr (isOrbitRegion_iff.mpr ⟨⟨s, hsX⟩, rfl⟩)
      have hP : ∀ y ∈ A, P y.1 := fun y hy ↦ hinv (mem_orbitIn_iff.mp hy) hsP
      obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp (horb A hA hP)
      obtain ⟨hy₀A, hy₀_on⟩ := Finset.mem_filter.mp (hy₀ ▸ Finset.mem_singleton_self y₀)
      refine ⟨y₀.1, ⟨by simp [T, hy₀_on], mem_orbitIn_iff.mp hy₀A⟩, ?_⟩
      rintro t ⟨htT, hts⟩
      obtain ⟨htX, ht_on⟩ := by simpa [T] using htT
      have hmem : (⟨t, htX⟩ : X) ∈ A.filter (fun y ↦ ω y = true) :=
        Finset.mem_filter.mpr ⟨mem_orbitIn_iff.mpr hts, ht_on⟩
      rw [hy₀, Finset.mem_singleton] at hmem
      exact congrArg Subtype.val hmem
  exact ⟨hT_tr, hT_tr.card_eq_transversalDim⟩

private lemma orbit_both_bound (r : ℕ) {m : ℕ} (hm : 1 ≤ m) (hr : r ≤ m) {K CM : ℝ}
    (hK : 0 < K) (hstr : ((m - 1 : ℕ) : ℝ) * K < CM) :
    (r : ℝ) * K - CM * iverson ((1 : ℝ) < r) ≤ K ∧
    ((r : ℝ) * K - CM * iverson ((1 : ℝ) < r) = K ↔ r = 1) := by
  have hlt_iff : (1 : ℝ) < r ↔ 1 < r := by exact_mod_cast Iff.rfl
  have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
  have hle : (r : ℝ) * K - CM * iverson ((1 : ℝ) < r) ≤ K := by
    rcases lt_trichotomy r 1 with hr0 | hr1 | hr2
    · have hr0' : r = 0 := by omega
      rw [iverson_false _ (mt hlt_iff.mp (by omega)), hr0']; simp [hK.le]
    · rw [iverson_false _ (mt hlt_iff.mp (by omega)), hr1]; simp
    · rw [iverson_true _ (hlt_iff.mpr hr2)]; nlinarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hr1 ↦ ?_⟩⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hr0 | hr2
    · have hr0' : r = 0 := by omega
      rw [iverson_false _ (mt hlt_iff.mp (by omega)), hr0'] at heq; simp at heq; linarith
    · rw [iverson_true _ (hlt_iff.mpr hr2)] at heq; nlinarith
  · rw [iverson_false _ (mt hlt_iff.mp (by omega)), hr1]; simp

private lemma orbit_nor_bound (r : ℕ) {K CM : ℝ} (hK : 0 < K) (hCM : 0 < CM) :
    -((r : ℝ) * K) - CM * iverson ((1 : ℝ) < r) ≤ 0 ∧
    (-((r : ℝ) * K) - CM * iverson ((1 : ℝ) < r) = 0 ↔ r = 0) := by
  have h1 : (0 : ℝ) ≤ (r : ℝ) * K := by positivity
  have h2 : (0 : ℝ) ≤ CM * iverson ((1 : ℝ) < r) := mul_nonneg hCM.le (iverson_nonneg _)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hr0 ↦ ?_⟩⟩
  · have hr0' : (r : ℝ) * K = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp hr0').resolve_right hK.ne'
  · have hlt : ¬ (1 : ℝ) < (r : ℝ) := by simp [hr0]
    rw [iverson_false _ hlt, hr0]; simp

private lemma tendsto_boltzmannDist_neg_atTop_of_max_set {S : Type*} [Fintype S]
    [DecidableEq S] (H : (S → Bool) → ℝ) (M : Set (S → Bool)) (W : ℝ)
    (hne : M.Nonempty) (hmax : ∀ ω, H ω = W ↔ ω ∈ M) (hle : ∀ ω, H ω ≤ W)
    (ω : S → Bool) [Decidable (ω ∈ M)] :
    Filter.Tendsto (fun β ↦ boltzmannDist (-H) β ω) Filter.atTop
      (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0)) := by
  obtain ⟨ω_ex, hω_ex⟩ := hne
  have hinf : (Finset.univ : Finset (S → Bool)).inf' Finset.univ_nonempty (-H) = -W :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ω_ex)).trans_eq
      (by rw [Pi.neg_apply, (hmax ω_ex).mpr hω_ex]))
      (Finset.le_inf' _ _ fun ω' _ ↦ neg_le_neg (hle ω'))
  have hset : {ω' : S → Bool | (-H) ω' = -W} = M := by
    ext ω'; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_inj]; exact hmax ω'
  have ht := tendsto_boltzmannDist_atTop_of_set (-H) ω
  dsimp only at ht; rw [hinf, hset] at ht
  have hcond : ((-H) ω = -W) ↔ ω ∈ M := by
    simp only [Pi.neg_apply, neg_inj]; exact hmax ω
  simpa only [hcond] using ht

private lemma exists_thirds_transversal_config {n : ℕ} (X : Finset (Composition n)) :
    let P3 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 3 s
    let P4 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 4 s
    ∃ ω : X → Bool,
      (∀ s : X, ¬ (P3 s.1 ∧ P4 s.1) → ω s = false) ∧
      (∀ A ∈ orbitRegions X, onCount A ω ≤ 1) ∧
      (∀ A ∈ orbitRegions X, (∀ y ∈ A, P3 y.1 ∧ P4 y.1) →
        (A.filter fun y ↦ ω y = true).card = 1) := by
  classical
  intro P3 P4
  let S : Finset (Composition n) := X.filter fun s ↦ P3 s ∧ P4 s
  obtain ⟨T, hTS, hT⟩ := exists_modeTransversal_subset S
  let ω : X → Bool := fun s ↦ decide (s.1 ∈ T)
  have hω : ∀ s : X, ω s = true ↔ s.1 ∈ T := fun _ ↦ decide_eq_true_iff
  refine ⟨ω, fun s hns ↦ decide_eq_false fun hT_s ↦ hns (Finset.mem_filter.mp (hTS hT_s)).2,
    fun A hA ↦ onCount_le_one_of_modeTransversal hTS hT ω hω hA,
    fun A hA hP ↦ filter_card_eq_one_of_modeTransversal hTS (Finset.filter_subset _ X) hT
      ω hω hA fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, hP y hy⟩⟩

/-- Example 9, three-track additive thirds + multiplicative `M_le` (`ex:multitrack`,
`L2193–2213`): under `βPlus = βMinus = βP > 0` for the two additive third tracks and strong
modes penalty `∀ k, 2 * (n - 1) * (βVol * eqW k * βP) < βVolM * eqWM k * βMinusM` (`22 * c < C_M`
in 12-TET), `boltzmannDist` concentrates uniformly onto configurations satisfying intended
Condition 1 (`¬P3 ∧ ¬P4 → Off`), Condition 3 (`≤ 1` `On` per orbit), and `1` `On` per `P3 ∧ P4`
orbit. -/
theorem tendsto_multitrack_addThirds_multModes_atTop {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) (F : Finset (Composition n)) {βVol βP : ℝ}
    (hVol : 0 < βVol) (hP : 0 < βP) {eqW : Fin n → ℝ} (hw : ∀ k, 0 < eqW k)
    {βVolM βPlusM βMinusM : ℝ} (hVolM : 0 < βVolM) (hMinusM : 0 < βMinusM)
    {eqWM : Fin n → ℝ} (hwM : ∀ k, 0 < eqWM k)
    (hstrong : ∀ k : Fin n, 2 * ((n - 1 : ℕ) : ℝ) * (βVol * eqW k * βP) <
      βVolM * eqWM k * βMinusM) :
    let P3 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 3 s
    let P4 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 4 s
    let T3 := genericTrackInteraction X βVol βP βP eqW
      (intervalTrackPlus n 3 1 .ge X) (intervalTrackMinus n 3 1 .ge X)
    let T4 := genericTrackInteraction X βVol βP βP eqW
      (intervalTrackPlus n 4 1 .ge X) (intervalTrackMinus n 4 1 .ge X)
    let Mle := genericTrackInteraction X βVolM βPlusM βMinusM eqWM
      (modesTrackPlus n 1 .le false X F) (modesTrackMinus n 1 .le false X F)
    let mix := mixConsoleInteraction true (fun _ : Fin 3 ↦ true) (fun k ↦ decide (k.1 < 2))
      (fun k ↦ if k.1 = 0 then T3 else if k.1 = 1 then T4 else Mle)
    let M : Set (X → Bool) := {ω |
      (∀ s : X, ¬ P3 s.1 ∧ ¬ P4 s.1 → ω s = false) ∧
      (∀ A ∈ orbitRegions X, onCount A ω ≤ 1) ∧
      (∀ A ∈ orbitRegions X, (∀ y ∈ A, P3 y.1 ∧ P4 y.1) →
        (A.filter fun y ↦ ω y = true).card = 1)}
    M.Nonempty ∧
    ∀ ω : X → Bool,
      Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian mix) β ω)
        Filter.atTop (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0)) := by
  classical
  intro P3 P4 T3 T4 Mle mix M
  have hsing : ∀ (s : X) (ω : X → Bool), mix {s} ω =
      if P3 s.1 ∧ P4 s.1 then (if ω s then 2 * (βVol * eqW ⟨s.1.length - 1,
          by have := s.1.length_le; omega⟩ * βP) else 0)
      else if ¬ P3 s.1 ∧ ¬ P4 s.1 then (if ω s then -(2 * (βVol * eqW ⟨s.1.length - 1,
          by have := s.1.length_le; omega⟩ * βP)) else 0)
      else 0 := fun s ω ↦ by
    rw [show mix {s} ω = T3 {s} ω + T4 {s} ω from
      mixConsoleInteraction_three_addThirds_multModes T3 T4 Mle {s} ω
        (fun ω' ↦ genericTrack_modesLe_singleton_eq_zero X F βVolM βPlusM βMinusM eqWM s ω')]
    simp only [T3, T4, intervalTrack_ge_singleton_eval hn]
    by_cases h3 : P3 s.1 <;> by_cases h4 : P4 s.1 <;> cases hb : ω s <;>
      dsimp only [P3, P4] at h3 h4 ⊢ <;> simp [h3, h4] <;> ring
  let W_orb : Finset X → ℝ := fun A ↦
    if ∀ y ∈ A, P3 y.1 ∧ P4 y.1 then
      2 * (βVol * eqW ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βP)
    else 0
  let W : ℝ := ∑ A ∈ orbitRegions X, W_orb A
  have horb_term : ∀ (ω : X → Bool) (A : Finset X), A ∈ orbitRegions X →
      ((∑ s ∈ A, mix {s} ω) -
        βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
          iverson ((1 : ℝ) < onCount A ω)) ≤ W_orb A ∧
      (((∑ s ∈ A, mix {s} ω) -
        βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
          iverson ((1 : ℝ) < onCount A ω)) = W_orb A ↔
        ((∀ y ∈ A, ¬ P3 y.1 ∧ ¬ P4 y.1 → ω y = false) ∧ onCount A ω ≤ 1 ∧
          ((∀ y ∈ A, P3 y.1 ∧ P4 y.1) → (A.filter fun y ↦ ω y = true).card = 1))) := by
    intro ω A hA
    rcases isOrbitRegion_iff.mp (mem_orbitRegions_iff.mp hA) with ⟨s₀, rfl⟩
    let k₀ : Fin n := ⟨s₀.1.length - 1, by have := s₀.1.length_le; omega⟩
    let c : ℝ := βVol * eqW k₀ * βP
    let CM : ℝ := βVolM * eqWM k₀ * βMinusM
    have hc : 0 < c := mul_pos (mul_pos hVol (hw k₀)) hP
    have hCM : 0 < CM := mul_pos (mul_pos hVolM (hwM k₀)) hMinusM
    have hlen_eq : ∀ y ∈ orbitIn X s₀.1,
        (⟨y.1.length - 1, by have := y.1.length_le; omega⟩ : Fin n) = k₀ := fun y hy ↦
      Fin.ext (congrArg (· - 1) (orbitIn_length_eq X s₀.1 hy))
    have horb_len : (⟨orbitLength X (orbitIn X s₀.1) - 1,
        by have := orbitLength_le X (orbitIn X s₀.1); omega⟩ : Fin n) = k₀ :=
      Fin.ext (by simp [orbitLength_orbitIn, k₀])
    set r : ℕ := ((orbitIn X s₀.1).filter fun y ↦ ω y = true).card
    set m : ℕ := (orbitIn X s₀.1).card
    have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨s₀, mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)⟩
    have hm_le : m ≤ n := card_orbitIn_le hn X s₀
    have hr_le : r ≤ m := bool_filter_card_le _ ω
    have hon_r : onCount (orbitIn X s₀.1) ω = (r : ℝ) := onCount_eq_card_filter _ ω
    rw [horb_len]
    rcases thirds_orbit_trichotomy hA with hboth | hnor | hxor
    · have hW : W_orb (orbitIn X s₀.1) = 2 * c := by
        dsimp [W_orb]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hboth h), horb_len]
      have hsum : (∑ s ∈ orbitIn X s₀.1, mix {s} ω) = (r : ℝ) * (2 * c) := by
        have hs_eq : ∀ s ∈ orbitIn X s₀.1, mix {s} ω = if ω s then 2 * c else 0 := fun s hs ↦ by
          rw [hsing s ω, hlen_eq s hs, ite_eq_left_iff.mpr fun h ↦ absurd (hboth s hs) h]
        rw [Finset.sum_congr rfl hs_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      rw [hW, hsum, hon_r]
      have hstr : ((m - 1 : ℕ) : ℝ) * (2 * c) < CM := by
        have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hm_le 1
        have := hstrong k₀; nlinarith
      have hbd := orbit_both_bound r hm_pos hr_le (by positivity : 0 < 2 * c) hstr
      refine ⟨hbd.1, ⟨fun heq ↦ ?_, fun ⟨_, _, hr1⟩ ↦ hbd.2.mpr (hr1 hboth)⟩⟩
      exact ⟨fun y hy hno ↦ absurd (hboth y hy) (fun hp ↦ hno.1 hp.1),
        by exact_mod_cast (hbd.2.mp heq).le, fun _ ↦ hbd.2.mp heq⟩
    · have hW : W_orb (orbitIn X s₀.1) = 0 := by
        dsimp [W_orb]; rw [ite_eq_right_iff.mpr (fun h ↦ by
          have hs₀ := mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)
          exact absurd (h s₀ hs₀).1 (hnor s₀ hs₀).1)]
      have hsum : (∑ s ∈ orbitIn X s₀.1, mix {s} ω) = -((r : ℝ) * (2 * c)) := by
        have hs_eq : ∀ s ∈ orbitIn X s₀.1, mix {s} ω = if ω s then -(2 * c) else 0 := fun s hs ↦ by
          have hno := hnor s hs
          rw [hsing s ω, hlen_eq s hs, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hno.1),
            ite_eq_left_iff.mpr (fun h ↦ absurd hno h)]
        rw [Finset.sum_congr rfl hs_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        change (r : ℝ) * -(2 * c) = -((r : ℝ) * (2 * c)); ring
      rw [hW, hsum, hon_r]
      have hbd := orbit_nor_bound r (by positivity : 0 < 2 * c) hCM
      refine ⟨hbd.1, ⟨fun heq ↦ ?_, fun ⟨hfalse, _, _⟩ ↦ hbd.2.mpr ?_⟩⟩
      · have hr0 : r = 0 := hbd.2.mp heq
        exact ⟨fun y hy _ ↦ (bool_filter_card_eq_zero_iff _ ω).mp hr0 y hy,
          by exact_mod_cast (by omega : r ≤ 1), fun h ↦ absurd (h s₀ (mem_orbitIn_iff.mpr
            (self_mem_modeOrbit s₀.1))).1 (hnor s₀ (mem_orbitIn_iff.mpr
              (self_mem_modeOrbit s₀.1))).1⟩
      · exact (bool_filter_card_eq_zero_iff _ ω).mpr fun y hy ↦ hfalse y hy (hnor y hy)
    · have hW : W_orb (orbitIn X s₀.1) = 0 := by
        dsimp [W_orb]; rw [ite_eq_right_iff.mpr (fun h ↦ by
          have hs₀ := mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)
          have hb := h s₀ hs₀
          exact absurd (eq_iff_iff.mpr ⟨fun _ ↦ hb.2, fun _ ↦ hb.1⟩) (hxor s₀ hs₀))]
      have hsum : (∑ s ∈ orbitIn X s₀.1, mix {s} ω) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hx := hxor s hs
          rw [hsing s ω,
            ite_eq_right_iff.mpr (fun h ↦ absurd (eq_iff_iff.mpr ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩) hx),
            ite_eq_right_iff.mpr (fun h ↦ absurd (eq_iff_iff.mpr
              ⟨fun hp ↦ absurd hp h.1, fun hp ↦ absurd hp h.2⟩) hx)]
      rw [hW, hsum, zero_sub]
      have hle_case : -(CM * iverson ((1 : ℝ) < onCount (orbitIn X s₀.1) ω)) ≤ 0 := by
        have := mul_nonneg hCM.le (iverson_nonneg ((1 : ℝ) < onCount (orbitIn X s₀.1) ω))
        linarith
      refine ⟨hle_case, ⟨fun heq ↦ ?_, fun ⟨_, hle1, _⟩ ↦ ?_⟩⟩
      · have h0 : iverson ((1 : ℝ) < onCount (orbitIn X s₀.1) ω) = 0 := by nlinarith
        have hle1 : onCount (orbitIn X s₀.1) ω ≤ 1 := not_lt.mp ((iverson_eq_zero_iff _).mp h0)
        refine ⟨fun y hy hno ↦ absurd (hxor y hy) (by simp [P3, P4, hno.1, hno.2]), hle1,
          fun h ↦ absurd (h s₀ (mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)))
            (fun hb ↦ hxor s₀ (mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1))
              (eq_iff_iff.mpr ⟨fun _ ↦ hb.2, fun _ ↦ hb.1⟩))⟩
      · rw [iverson_false _ (not_lt.mpr hle1), mul_zero, neg_zero]
  have hmax_iff : ∀ ω : X → Bool, interactionHamiltonian mix ω = W ↔ ω ∈ M := fun ω ↦ by
    have hham := interactionHamiltonian_thirds_plus_modes_eq_sum_orbitRegions hn X F βVol βP βP βP
      eqW βVolM βPlusM βMinusM eqWM true ω
    simp only [↓reduceIte] at hham; rw [hham]
    dsimp [W]
    rw [Finset.sum_eq_sum_iff_of_le (fun A hA ↦ (horb_term ω A hA).1)]
    refine ⟨fun h ↦ ⟨fun s hs ↦ ?_, fun A hA ↦ ?_, fun A hA hboth ↦ ?_⟩, fun hM A hA ↦ ?_⟩
    · have ha := ((horb_term ω (orbitIn X s.1)
          (mem_orbitRegions_iff.mpr (isOrbitRegion_iff.mpr ⟨s, rfl⟩))).2).mp
        (h _ (mem_orbitRegions_iff.mpr (isOrbitRegion_iff.mpr ⟨s, rfl⟩)))
      exact ha.1 s (mem_orbitIn_iff.mpr (self_mem_modeOrbit s.1)) hs
    · exact (((horb_term ω A hA).2).mp (h A hA)).2.1
    · exact (((horb_term ω A hA).2).mp (h A hA)).2.2 hboth
    · exact ((horb_term ω A hA).2).mpr ⟨fun y _ hy ↦ hM.1 y hy, hM.2.1 A hA, hM.2.2 A hA⟩
  obtain ⟨ω_ex, hω_ex1, hω_ex2, hω_ex3⟩ := exists_thirds_transversal_config X
  have hω_ex : ω_ex ∈ M := ⟨fun s h ↦ hω_ex1 s (fun hp ↦ h.1 hp.1), hω_ex2, hω_ex3⟩
  have hle : ∀ ω : X → Bool, interactionHamiltonian mix ω ≤ W := fun ω ↦ by
    have hham := interactionHamiltonian_thirds_plus_modes_eq_sum_orbitRegions hn X F βVol βP βP βP
      eqW βVolM βPlusM βMinusM eqWM true ω
    simp only [↓reduceIte] at hham; rw [hham]
    exact Finset.sum_le_sum fun A hA ↦ (horb_term ω A hA).1
  exact ⟨⟨ω_ex, hω_ex⟩, fun ω ↦ by
    convert tendsto_boltzmannDist_neg_atTop_of_max_set _ M W ⟨ω_ex, hω_ex⟩ hmax_iff hle ω⟩

/-- Example 9, three-track multiplicative thirds + additive `M_le` (`ex:multitrack`,
`L2214–2218`): for all positive parameters `0 < βVol, βPlus, βMinus`, `0 < βVolM, βMinusM`,
`0 < eqW, eqWM`, and
`∀ k, ((n - 1 : ℕ) : ℝ) * (βVol * eqW k * βPlus) < βVolM * eqWM k * βMinusM`,
`boltzmannDist (-interactionHamiltonian mix) β` concentrates as `β → +∞` uniformly onto the
nonempty set of configurations whose `On` sets are precisely the mode transversals of
`{s ∈ X | 1 ≤ intervalCount 3 s ∧ 1 ≤ intervalCount 4 s}` (of cardinality `52` in 12-TET). -/
theorem tendsto_multitrack_multThirds_addModes_atTop {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) (F : Finset (Composition n)) {βVol βPlus βMinus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) {eqW : Fin n → ℝ}
    (hw : ∀ k, 0 < eqW k) {βVolM βPlusM βMinusM : ℝ} (hVolM : 0 < βVolM)
    (hMinusM : 0 < βMinusM) {eqWM : Fin n → ℝ} (hwM : ∀ k, 0 < eqWM k)
    (hstrong : ∀ k : Fin n, ((n - 1 : ℕ) : ℝ) * (βVol * eqW k * βPlus) <
      βVolM * eqWM k * βMinusM) :
    let P3 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 3 s
    let P4 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 4 s
    let T3 := genericTrackInteraction X βVol βPlus βMinus eqW
      (intervalTrackPlus n 3 1 .ge X) (intervalTrackMinus n 3 1 .ge X)
    let T4 := genericTrackInteraction X βVol βPlus βMinus eqW
      (intervalTrackPlus n 4 1 .ge X) (intervalTrackMinus n 4 1 .ge X)
    let Mle := genericTrackInteraction X βVolM βPlusM βMinusM eqWM
      (modesTrackPlus n 1 .le false X F) (modesTrackMinus n 1 .le false X F)
    let mix := mixConsoleInteraction true (fun _ : Fin 3 ↦ true) (fun k ↦ decide (k.1 = 2))
      (fun k ↦ if k.1 = 0 then T3 else if k.1 = 1 then T4 else Mle)
    let M : Set (X → Bool) := {ω |
      (∀ s : X, ¬ (P3 s.1 ∧ P4 s.1) → ω s = false) ∧
      (∀ A ∈ orbitRegions X, (∀ y ∈ A, P3 y.1 ∧ P4 y.1) →
        (A.filter fun y ↦ ω y = true).card = 1)}
    M.Nonempty ∧
    (∀ ω ∈ M,
      let S := X.filter fun s ↦ P3 s ∧ P4 s
      let T := Finset.univ.filter fun s ↦ ∃ h : s ∈ X, ω ⟨s, h⟩ = true
      IsModeTransversal S T ∧ T.card = transversalDim S) ∧
    (∀ ω : X → Bool,
      Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian mix) β ω)
        Filter.atTop (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0))) := by
  classical
  intro P3 P4 T3 T4 Mle mix M
  have hsing : ∀ (s : X) (ω : X → Bool), mix {s} ω =
      let w := βVol * eqW ⟨s.1.length - 1, by have := s.1.length_le; omega⟩
      if P3 s.1 ∧ P4 s.1 then (if ω s then w * βPlus else 0)
      else (if ω s then -(w * βMinus) else 0) := fun s ω ↦ by
    rw [show mix {s} ω = min (T3 {s} ω) (T4 {s} ω) from
      mixConsoleInteraction_three_multThirds_addModes T3 T4 Mle {s} ω
        (fun ω' ↦ genericTrack_modesLe_singleton_eq_zero X F βVolM βPlusM βMinusM eqWM s ω')]
    simp only [T3, T4, intervalTrack_ge_singleton_eval hn]
    set w : ℝ := βVol * eqW ⟨s.1.length - 1, by have := s.1.length_le; omega⟩
    have hw_pos : 0 < w := mul_pos hVol (hw _)
    have hwp : 0 < w * βPlus := mul_pos hw_pos hPlus
    have hwm : 0 < w * βMinus := mul_pos hw_pos hMinus
    have hmin1 : min (w * βPlus) (-(w * βMinus)) = -(w * βMinus) := min_eq_right (by linarith)
    have hmin2 : min (-(w * βMinus)) (w * βPlus) = -(w * βMinus) := min_eq_left (by linarith)
    by_cases h3 : P3 s.1 <;> by_cases h4 : P4 s.1 <;> cases hb : ω s <;>
      dsimp only [P3, P4] at h3 h4 ⊢ <;> simp [h3, h4, hmin1, hmin2]
  let W_orb : Finset X → ℝ := fun A ↦
    let w := βVol * eqW ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩
    if ∀ y ∈ A, P3 y.1 ∧ P4 y.1 then w * βPlus else 0
  let W : ℝ := ∑ A ∈ orbitRegions X, W_orb A
  have horb_term : ∀ (ω : X → Bool) (A : Finset X), A ∈ orbitRegions X →
      ((∑ s ∈ A, mix {s} ω) -
        βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
          iverson ((1 : ℝ) < onCount A ω)) ≤ W_orb A ∧
      (((∑ s ∈ A, mix {s} ω) -
        βVolM * eqWM ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ * βMinusM *
          iverson ((1 : ℝ) < onCount A ω)) = W_orb A ↔
        ((∀ y ∈ A, ¬ (P3 y.1 ∧ P4 y.1) → ω y = false) ∧
          ((∀ y ∈ A, P3 y.1 ∧ P4 y.1) → (A.filter fun y ↦ ω y = true).card = 1))) := by
    intro ω A hA
    rcases isOrbitRegion_iff.mp (mem_orbitRegions_iff.mp hA) with ⟨s₀, rfl⟩
    let k₀ : Fin n := ⟨s₀.1.length - 1, by have := s₀.1.length_le; omega⟩
    let w : ℝ := βVol * eqW k₀
    let CM : ℝ := βVolM * eqWM k₀ * βMinusM
    have hw_pos : 0 < w := mul_pos hVol (hw k₀)
    have hwp : 0 < w * βPlus := mul_pos hw_pos hPlus
    have hwm : 0 < w * βMinus := mul_pos hw_pos hMinus
    have hCM : 0 < CM := mul_pos (mul_pos hVolM (hwM k₀)) hMinusM
    have hlen_eq : ∀ y ∈ orbitIn X s₀.1,
        (⟨y.1.length - 1, by have := y.1.length_le; omega⟩ : Fin n) = k₀ := fun y hy ↦
      Fin.ext (congrArg (· - 1) (orbitIn_length_eq X s₀.1 hy))
    have horb_len : (⟨orbitLength X (orbitIn X s₀.1) - 1,
        by have := orbitLength_le X (orbitIn X s₀.1); omega⟩ : Fin n) = k₀ :=
      Fin.ext (by simp [orbitLength_orbitIn, k₀])
    set r : ℕ := ((orbitIn X s₀.1).filter fun y ↦ ω y = true).card
    set m : ℕ := (orbitIn X s₀.1).card
    have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨s₀, mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)⟩
    have hm_le : m ≤ n := card_orbitIn_le hn X s₀
    have hr_le : r ≤ m := bool_filter_card_le _ ω
    have hon_r : onCount (orbitIn X s₀.1) ω = (r : ℝ) := onCount_eq_card_filter _ ω
    rw [horb_len]
    have hnnot_case : (∀ y ∈ orbitIn X s₀.1, ¬ (P3 y.1 ∧ P4 y.1)) →
        (∑ s ∈ orbitIn X s₀.1, mix {s} ω) - CM * iverson ((1 : ℝ) < onCount (orbitIn X s₀.1) ω) ≤
          W_orb (orbitIn X s₀.1) ∧
        ((∑ s ∈ orbitIn X s₀.1, mix {s} ω) -
            CM * iverson ((1 : ℝ) < onCount (orbitIn X s₀.1) ω) =
          W_orb (orbitIn X s₀.1) ↔
            ((∀ y ∈ orbitIn X s₀.1, ¬ (P3 y.1 ∧ P4 y.1) → ω y = false) ∧
              ((∀ y ∈ orbitIn X s₀.1, P3 y.1 ∧ P4 y.1) → r = 1))) := by
      intro hnnot
      have hs₀ := mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)
      have hW : W_orb (orbitIn X s₀.1) = 0 := by
        dsimp [W_orb]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h s₀ hs₀) (hnnot s₀ hs₀)
      have hsum : (∑ s ∈ orbitIn X s₀.1, mix {s} ω) = -((r : ℝ) * (w * βMinus)) := by
        have hs_eq : ∀ s ∈ orbitIn X s₀.1, mix {s} ω = if ω s then -(w * βMinus) else 0 :=
          fun s hs ↦ by
            rw [hsing s ω, hlen_eq s hs, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnnot s hs))]
        rw [Finset.sum_congr rfl hs_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        change (r : ℝ) * -(w * βMinus) = -((r : ℝ) * (w * βMinus)); ring
      rw [hW, hsum, hon_r]
      have hbd := orbit_nor_bound r hwm hCM
      refine ⟨hbd.1, ⟨fun heq ↦ ?_, fun ⟨hfalse, _⟩ ↦ hbd.2.mpr ?_⟩⟩
      · have hr0 : r = 0 := hbd.2.mp heq
        exact ⟨fun y hy _ ↦ (bool_filter_card_eq_zero_iff _ ω).mp hr0 y hy,
          fun h ↦ absurd (h s₀ hs₀) (hnnot s₀ hs₀)⟩
      · exact (bool_filter_card_eq_zero_iff _ ω).mpr fun y hy ↦ hfalse y hy (hnnot y hy)
    rcases thirds_orbit_trichotomy hA with hboth | hnor | hxor
    · have hW : W_orb (orbitIn X s₀.1) = w * βPlus := by
        dsimp [W_orb]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hboth h), horb_len]
      have hsum : (∑ s ∈ orbitIn X s₀.1, mix {s} ω) = (r : ℝ) * (w * βPlus) := by
        have hs_eq : ∀ s ∈ orbitIn X s₀.1, mix {s} ω = if ω s then w * βPlus else 0 :=
          fun s hs ↦ by
            rw [hsing s ω, hlen_eq s hs, ite_eq_left_iff.mpr fun h ↦ absurd (hboth s hs) h]
        rw [Finset.sum_congr rfl hs_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      rw [hW, hsum, hon_r]
      have hstr : ((m - 1 : ℕ) : ℝ) * (w * βPlus) < CM := by
        have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hm_le 1
        have := hstrong k₀; nlinarith
      have hbd := orbit_both_bound r hm_pos hr_le hwp hstr
      refine ⟨hbd.1, ⟨fun heq ↦ ?_, fun ⟨_, hr1⟩ ↦ hbd.2.mpr (hr1 hboth)⟩⟩
      exact ⟨fun y hy hnot ↦ absurd (hboth y hy) hnot, fun _ ↦ hbd.2.mp heq⟩
    · exact hnnot_case fun y hy hp ↦ (hnor y hy).1 hp.1
    · exact hnnot_case fun y hy hp ↦ hxor y hy (eq_iff_iff.mpr ⟨fun _ ↦ hp.2, fun _ ↦ hp.1⟩)
  have hmax_iff : ∀ ω : X → Bool, interactionHamiltonian mix ω = W ↔ ω ∈ M := fun ω ↦ by
    have hham := interactionHamiltonian_thirds_plus_modes_eq_sum_orbitRegions hn X F βVol βPlus
      βMinus βMinus eqW βVolM βPlusM βMinusM eqWM false ω
    simp only [Bool.false_eq_true, ↓reduceIte] at hham; rw [hham]
    dsimp [W]
    rw [Finset.sum_eq_sum_iff_of_le (fun A hA ↦ (horb_term ω A hA).1)]
    refine ⟨fun h ↦ ⟨fun s hs ↦ ?_, fun A hA hboth ↦ ?_⟩, fun hM A hA ↦ ?_⟩
    · have ha := ((horb_term ω (orbitIn X s.1)
          (mem_orbitRegions_iff.mpr (isOrbitRegion_iff.mpr ⟨s, rfl⟩))).2).mp
        (h _ (mem_orbitRegions_iff.mpr (isOrbitRegion_iff.mpr ⟨s, rfl⟩)))
      exact ha.1 s (mem_orbitIn_iff.mpr (self_mem_modeOrbit s.1)) hs
    · exact (((horb_term ω A hA).2).mp (h A hA)).2 hboth
    · exact ((horb_term ω A hA).2).mpr ⟨fun y _ hy ↦ hM.1 y hy, hM.2 A hA⟩
  obtain ⟨ω_ex, hω_ex1, _, hω_ex3⟩ := exists_thirds_transversal_config X
  have hω_ex : ω_ex ∈ M := ⟨hω_ex1, hω_ex3⟩
  have htr : ∀ ω ∈ M,
      let S := X.filter fun s ↦ P3 s ∧ P4 s
      let T := Finset.univ.filter fun s ↦ ∃ h : s ∈ X, ω ⟨s, h⟩ = true
      IsModeTransversal S T ∧ T.card = transversalDim S := fun ω hM ↦
    isModeTransversal_of_orbit_card_eq_one X (fun s ↦ P3 s ∧ P4 s) ω
      (fun _ _ hm ⟨h3, h4⟩ ↦ by
        dsimp only [P3, P4] at h3 h4 ⊢
        rw [intervalCount_eq_of_mem_modeOrbit 3 hm, intervalCount_eq_of_mem_modeOrbit 4 hm]
        exact ⟨h3, h4⟩)
      hM.1 hM.2
  have hle : ∀ ω : X → Bool, interactionHamiltonian mix ω ≤ W := fun ω ↦ by
    have hham := interactionHamiltonian_thirds_plus_modes_eq_sum_orbitRegions hn X F βVol βPlus
      βMinus βMinus eqW βVolM βPlusM βMinusM eqWM false ω
    simp only [Bool.false_eq_true, ↓reduceIte] at hham; rw [hham]
    exact Finset.sum_le_sum fun A hA ↦ (horb_term ω A hA).1
  exact ⟨⟨ω_ex, hω_ex⟩, htr, fun ω ↦ by
    convert tendsto_boltzmannDist_neg_atTop_of_max_set _ M W ⟨ω_ex, hω_ex⟩ hmax_iff hle ω⟩

private lemma freeze_addThirds_multModes_transversal_aux {n : ℕ} (X : Finset (Composition n))
    (ω : X → Bool)
    (h1 : ∀ s : X, ¬ (1 ≤ intervalCount 3 s.1) ∧ ¬ (1 ≤ intervalCount 4 s.1) → ω s = false)
    (hboth : ∀ A ∈ orbitRegions X,
      (∀ y ∈ A, 1 ≤ intervalCount 3 y.1 ∧ 1 ≤ intervalCount 4 y.1) →
        (A.filter fun y ↦ ω y = true).card = 1)
    (hxor : ∀ A ∈ orbitRegions X,
      (∀ y ∈ A, (1 ≤ intervalCount 3 y.1) ≠ (1 ≤ intervalCount 4 y.1)) →
        (A.filter fun y ↦ ω y = true).card = 1) :
    let S : Finset (Composition n) :=
      X.filter fun s ↦ 1 ≤ intervalCount 3 s ∨ 1 ≤ intervalCount 4 s
    let T : Finset (Composition n) := Finset.univ.filter fun s ↦ ∃ h : s ∈ X, ω ⟨s, h⟩ = true
    T = freezeStep X releaseFreeze ω ∧ IsModeTransversal S T ∧ T.card = transversalDim S := by
  classical
  intro S T
  have hfrz : T = freezeStep X releaseFreeze ω := by
    ext s; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, mem_freezeStep_iff,
      notMem_releaseFreeze, false_or]
  refine ⟨hfrz, isModeTransversal_of_orbit_card_eq_one X
    (fun s ↦ 1 ≤ intervalCount 3 s ∨ 1 ≤ intervalCount 4 s) ω
    (fun _ _ hm ↦ Or.imp (fun h ↦ (intervalCount_eq_of_mem_modeOrbit 3 hm).symm ▸ h)
      (fun h ↦ (intervalCount_eq_of_mem_modeOrbit 4 hm).symm ▸ h))
    (fun s hs ↦ h1 s (not_or.mp hs)) (fun A hA hP ↦ ?_)⟩
  rcases thirds_orbit_trichotomy hA with hb | hnor | hx
  · exact hboth A hA hb
  · rcases isOrbitRegion_iff.mp (mem_orbitRegions_iff.mp hA) with ⟨s₀, rfl⟩
    have hs₀ := mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1)
    exact False.elim ((hP s₀ hs₀).elim (hnor s₀ hs₀).1 (hnor s₀ hs₀).2)
  · exact hxor A hA hx

/-- Example 9, `Freeze`/`Release Freeze` modes transversal (`ex:multitrack`, `L2208–2214`):
in the three-track additive-thirds + multiplicative-modes equilibrium `M`, there exists `ω ∈ M`
with `1` `On` site in every `P3 ≠ P4` orbit too; for any such `ω`, `freezeStep X releaseFreeze ω`
equals the active set `T`, which is an `IsModeTransversal` of
`{s ∈ X | 1 ≤ intervalCount 3 s ∨ 1 ≤ intervalCount 4 s}` of cardinality `transversalDim S`
(`259` in 12-TET when `X = Finset.univ`). -/
theorem freeze_addThirds_multModes_transversal {n : ℕ} (X : Finset (Composition n)) :
    let P3 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 3 s
    let P4 : Composition n → Prop := fun s ↦ 1 ≤ intervalCount 4 s
    let S : Finset (Composition n) := X.filter fun s ↦ P3 s ∨ P4 s
    let M : Set (X → Bool) := {ω |
      (∀ s : X, ¬ P3 s.1 ∧ ¬ P4 s.1 → ω s = false) ∧
      (∀ A ∈ orbitRegions X, onCount A ω ≤ 1) ∧
      (∀ A ∈ orbitRegions X, (∀ y ∈ A, P3 y.1 ∧ P4 y.1) →
        (A.filter fun y ↦ ω y = true).card = 1)}
    (∃ ω ∈ M, ∀ A ∈ orbitRegions X, (∀ y ∈ A, P3 y.1 ≠ P4 y.1) →
      (A.filter fun y ↦ ω y = true).card = 1) ∧
    (∀ ω ∈ M, (∀ A ∈ orbitRegions X, (∀ y ∈ A, P3 y.1 ≠ P4 y.1) →
        (A.filter fun y ↦ ω y = true).card = 1) →
      let T : Finset (Composition n) := Finset.univ.filter fun s ↦ ∃ h : s ∈ X, ω ⟨s, h⟩ = true
      T = freezeStep X releaseFreeze ω ∧ IsModeTransversal S T ∧ T.card = transversalDim S) ∧
    (∀ ω₁₂ : ↥(Finset.univ : Finset (Composition 12)) → Bool,
      (∀ s : ↥(Finset.univ : Finset (Composition 12)),
        ¬ (1 ≤ intervalCount 3 s.1) ∧ ¬ (1 ≤ intervalCount 4 s.1) → ω₁₂ s = false) →
      (∀ A ∈ orbitRegions (Finset.univ : Finset (Composition 12)), onCount A ω₁₂ ≤ 1) →
      (∀ A ∈ orbitRegions (Finset.univ : Finset (Composition 12)),
        (∀ y ∈ A, 1 ≤ intervalCount 3 y.1 ∧ 1 ≤ intervalCount 4 y.1) →
          (A.filter fun y ↦ ω₁₂ y = true).card = 1) →
      (∀ A ∈ orbitRegions (Finset.univ : Finset (Composition 12)),
        (∀ y ∈ A, (1 ≤ intervalCount 3 y.1) ≠ (1 ≤ intervalCount 4 y.1)) →
          (A.filter fun y ↦ ω₁₂ y = true).card = 1) →
      (Finset.univ.filter fun s : Composition 12 ↦
        ∃ h : s ∈ (Finset.univ : Finset (Composition 12)), ω₁₂ ⟨s, h⟩ = true).card = 259) := by
  classical
  intro P3 P4 S M
  obtain ⟨T₀, hT₀S, hT₀⟩ := exists_modeTransversal_subset S
  let ω₀ : X → Bool := fun s ↦ decide (s.1 ∈ T₀)
  have hω₀ : ∀ s : X, ω₀ s = true ↔ s.1 ∈ T₀ := fun _ ↦ decide_eq_true_iff
  have hω₀_or : ∀ A ∈ orbitRegions X, (∀ y ∈ A, P3 y.1 ∨ P4 y.1) →
      (A.filter fun y ↦ ω₀ y = true).card = 1 := fun A hA hP ↦
    filter_card_eq_one_of_modeTransversal hT₀S (Finset.filter_subset _ X) hT₀ ω₀ hω₀ hA
      fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, hP y hy⟩
  refine ⟨⟨ω₀, ⟨fun s ⟨h3, h4⟩ ↦ decide_eq_false fun hT ↦
      (Finset.mem_filter.mp (hT₀S hT)).2.elim h3 h4,
    fun A hA ↦ onCount_le_one_of_modeTransversal hT₀S hT₀ ω₀ hω₀ hA,
    fun A hA h ↦ hω₀_or A hA fun y hy ↦ .inl (h y hy).1⟩,
    fun A hA h ↦ hω₀_or A hA fun y hy ↦ by have := h y hy; tauto⟩,
    fun ω hM hxor ↦ freeze_addThirds_multModes_transversal_aux X ω hM.1 hM.2.2 hxor,
    fun ω₁₂ h1 _ hboth hxor ↦ (freeze_addThirds_multModes_transversal_aux
      (Finset.univ : Finset (Composition 12)) ω₁₂ h1 hboth hxor).2.2.trans
        card_thirds_partitions_12.2.2.2.2.2⟩

/-- `FigBalance` `(d)` discrepancy (`RFS.tex`, L1348): `s = (2, 2, 8)` in 12-TET has exact balance
`scaleBalance s = 2 / 3 ∈ (0.6, 0.7)`, so `balanceBinPred .lt 7 s` holds while
`balanceBinPred .le 6 s` fails. -/
theorem not_balanceBinPred_le_six_iff_lt_seven :
    ∃ s : Composition 12, balanceBinPred .lt 7 s ∧ ¬ balanceBinPred .le 6 s := by
  let s : Composition 12 := ⟨[2, 2, 8], by decide, by decide⟩
  have h0 : s.sizeUpTo 0 = 0 := s.sizeUpTo_zero
  have h1 : s.sizeUpTo 1 = 2 := by rw [s.sizeUpTo_succ (by decide)]; rfl
  have h2 : s.sizeUpTo 2 = 4 := by rw [s.sizeUpTo_succ (by decide), h1]; rfl
  have hpi0 : 2 * Real.pi * 0 / 12 = 0 := by ring
  have hpi2 : 2 * Real.pi * 2 / 12 = Real.pi / 3 := by ring
  have hpi4 : 2 * Real.pi * 4 / 12 = Real.pi - Real.pi / 3 := by ring
  have hofLp : ∀ i : Fin 2, (centerOfBalance s).ofLp i =
      (s.length : ℝ)⁻¹ * ∑ r : Fin s.length, (scaleVertex s r).ofLp i := fun i ↦ by
    change (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)) (centerOfBalance s) i = _
    rw [centerOfBalance_def, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; rfl
  have hx : (centerOfBalance s).ofLp 0 = Real.sqrt 3 / 3 := by
    rw [hofLp 0]
    change (3 : ℝ)⁻¹ * ∑ r : Fin 3, (scaleVertex s r).ofLp 0 = Real.sqrt 3 / 3
    rw [Fin.sum_univ_three]
    simp only [scaleVertex_apply_zero, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2,
      Nat.cast_zero, Nat.cast_ofNat, hpi0, hpi2, hpi4, Real.sin_zero, Real.sin_pi_sub,
      Real.sin_pi_div_three]; ring
  have hy : (centerOfBalance s).ofLp 1 = 1 / 3 := by
    rw [hofLp 1]
    change (3 : ℝ)⁻¹ * ∑ r : Fin 3, (scaleVertex s r).ofLp 1 = 1 / 3
    rw [Fin.sum_univ_three]
    simp only [scaleVertex_apply_one, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2,
      Nat.cast_zero, Nat.cast_ofNat, hpi0, hpi2, hpi4, Real.cos_zero, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hnorm_sq : ‖centerOfBalance s‖ ^ 2 =
      ((centerOfBalance s).ofLp 0) ^ 2 + ((centerOfBalance s).ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hs_bal : scaleBalance s = 2 / 3 := by
    refine (sq_eq_sq₀ (scaleBalance_nonneg s) (by norm_num)).mp ?_
    rw [scaleBalance_def, hnorm_sq, hx, hy,
      show (Real.sqrt 3 / 3) ^ 2 = Real.sqrt 3 ^ 2 / 9 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨s, (balanceBinPred_lt s).mpr ?_, mt (balanceBinPred_le s).mp ?_⟩ <;>
    · rw [hs_bal]; norm_num

/-- Non-vacuity witness for `tendsto_multitrack_addThirds_multModes_atTop` in 12-TET:
`(βVol = 1, βP = 1, βVolM = 1, βMinusM = 23)` satisfies `22 < 23`, yielding a nonempty `M`. -/
theorem exists_nonvacuous_multitrack_thirds_12 :
    let X : Finset (Composition 12) := Finset.univ
    (∀ _ : Fin 12, 2 * ((12 - 1 : ℕ) : ℝ) * (1 * (1 : ℝ) * 1) < 1 * (1 : ℝ) * 23) ∧
    {ω : X → Bool |
      (∀ s : X, ¬ (1 ≤ intervalCount 3 s.1) ∧ ¬ (1 ≤ intervalCount 4 s.1) → ω s = false) ∧
      (∀ A ∈ orbitRegions X, onCount A ω ≤ 1) ∧
      (∀ A ∈ orbitRegions X,
        (∀ y ∈ A, 1 ≤ intervalCount 3 y.1 ∧ 1 ≤ intervalCount 4 y.1) →
          (A.filter fun y ↦ ω y = true).card = 1)}.Nonempty := by
  have hstrong : ∀ _ : Fin 12,
      2 * ((12 - 1 : ℕ) : ℝ) * (1 * (1 : ℝ) * 1) < 1 * (1 : ℝ) * 23 := fun _ ↦ by norm_num
  exact ⟨hstrong, (tendsto_multitrack_addThirds_multModes_atTop (by omega : 1 ≤ 12)
    Finset.univ ∅ (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (βPlusM := 0) (by norm_num)
    (by norm_num) (fun _ ↦ by norm_num) hstrong).1⟩

end Papers.arxiv_2507_00071
