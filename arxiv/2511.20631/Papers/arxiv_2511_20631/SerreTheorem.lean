module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.SerreInvariant
public import Papers.arxiv_2511_20631.ManifoldIso
public import TauCeti.NumberTheory.LocalField.Padic

/-!
# Serre's Classification and Volume-Measure Theorems (`Section 2`)

This module recalls Serre's 1965 classification theorem and volume-form theorems from
`PaperLib.NumberTheory.LocalField.SerreInvariant` and links the canonical manifold invariant
`PaperLib.LocalField.serreInvariant` to the volume-measure invariant `serreInvariant` for
`Section 2` (`Theorem \ref{SerreTheorem1}` and `Theorem \ref{Serre1}`) of Bradley and
Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic analytic manifold*
(`arXiv:2511.20631`, `SerreNumber.tex`, lines 242–252 and 308–322), under standard Lean axioms:

1. **Canonical invariant agreement (`serreInvariant_eq_manifoldSerreInvariant`)**:
   For any compact Hausdorff $p$-adic analytic $n$-manifold `X`, any nowhere vanishing analytic
   $n$-form `ω`, and any associated `AnalyticVolumeMeasure` `μω`, the volume-based Serre
   invariant `serreInvariant K μω huniv` coincides with the canonical manifold invariant
   `manifoldSerreInvariant K n X`.
2. **Classification of compact $p$-adic analytic manifolds (`Theorem \ref{SerreTheorem1}`)**:
   - `serre_theorem_2_1_part1` (`SerreNumber.tex:244-246`): every nonempty compact Hausdorff
     $p$-adic analytic $n$-manifold is analytically isomorphic to `DisjointPolydisc K r n` for
     some `r ≥ 1`.
   - `serre_theorem_2_1_part2` (`SerreNumber.tex:248-250`): for `r, r' ≥ 1` and `n ≥ 1`,
     `DisjointPolydisc K r n` and `DisjointPolydisc K r' n` are analytically isomorphic if and
     only if `r ≡ r' [MOD Nat.card 𝓀[K] - 1]`.
   - `serre_theorem_2_1_part2_dim_zero`: sharpness in dimension `0` (isomorphic iff `r = r'`).
3. **Existence and $q$-adic congruence of volume measures (`Theorem \ref{Serre1}`)**:
   - `serre_theorem_2_2_part1` (`SerreNumber.tex:310-313`): existence of a nowhere vanishing
     analytic $n$-form on any compact Hausdorff $p$-adic analytic $n$-manifold.
   - `serre_theorem_2_2_part2` (`SerreNumber.tex:314-322`): for any nowhere vanishing analytic
     $n$-form `ω` and volume measure `μω`, `μω.measure.real Set.univ = a / q ^ b` for some
      `a, b : ℕ` with `(a : ZMod (q - 1)) = serreInvariant K μω huniv` equal to
      `manifoldSerreInvariant K n X`.
4. **Unconditional non-vacuity witness (`serre_theorem_unconditional_witness`)**:
   Explicit witness on `ℚ_[5]` with `r = 6`, `r' = 2`, and `n = 1`.

## Main declarations

* `Papers.arxiv_2511_20631.manifoldSerreInvariant`: canonical manifold Serre invariant recalled
  from `PaperLib.LocalField.serreInvariant`.
* `Papers.arxiv_2511_20631.serreInvariant_eq_manifoldSerreInvariant`: equality between the
  volume-measure and canonical Serre invariants.
* `Papers.arxiv_2511_20631.serre_theorem_2_1_part1`,
  `Papers.arxiv_2511_20631.serre_theorem_2_1_part2`,
  `Papers.arxiv_2511_20631.serre_theorem_2_1_part2_dim_zero`: `Theorem \ref{SerreTheorem1}`.
* `Papers.arxiv_2511_20631.serre_theorem_2_2_part1`,
  `Papers.arxiv_2511_20631.serre_theorem_2_2_part2`: `Theorem \ref{Serre1}`.
* `Papers.arxiv_2511_20631.serre_theorem_unconditional_witness`: explicit witness on `ℚ_[5]`.

## Source correspondence

* `SerreNumber.tex` (`arXiv:2511.20631`):
  - Section 2, lines 242–252: `serre_theorem_2_1_part1`,
    `serre_theorem_2_1_part2`, `serre_theorem_2_1_part2_dim_zero`.
  - Section 2, lines 308–322: `serre_theorem_2_2_part1`,
    `serre_theorem_2_2_part2`, `serreInvariant_eq_manifoldSerreInvariant`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal Manifold NNReal Pointwise

namespace Papers.arxiv_2511_20631

open PaperLib

/-- The canonical Serre invariant $i(X) \in \mathbb{Z}/(q - 1)\mathbb{Z}$ of a compact Hausdorff
$p$-adic analytic $n$-manifold `X` over `K`, recalled from `PaperLib.LocalField.serreInvariant`. -/
noncomputable abbrev manifoldSerreInvariant := @LocalField.serreInvariant

/-- For any compact Hausdorff $p$-adic analytic $n$-manifold `X`, any nowhere vanishing analytic
$n$-form `ω`, and any `AnalyticVolumeMeasure` `μω`, the volume-based invariant
`serreInvariant K μω huniv` agrees with the canonical invariant `manifoldSerreInvariant K n X`. -/
theorem serreInvariant_eq_manifoldSerreInvariant (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)] {ω : NowhereVanishingAnalyticForm K n X}
    (μω : AnalyticVolumeMeasure K ω) (huniv : IsQAdicRat K (μω.measure.real Set.univ)) :
    serreInvariant K μω huniv = manifoldSerreInvariant K n X := by
  obtain ⟨a, b, hab⟩ := (isQAdicRat_def K _).mp huniv
  have h1 : serreInvariant K μω huniv = (a : ZMod (Nat.card 𝓀[K] - 1)) := by
    rw [serreInvariant_def, qRatMod_eq_of_eq K huniv a b hab]
  have h2 := LocalField.qAdicMod_volumeMeasure_eq_serreInvariant K μω
    ((isQAdicRat_def K _).mp huniv)
  rw [LocalField.qAdicMod_eq_of_eq K ((isQAdicRat_def K _).mp huniv) a b hab] at h2
  exact h1.trans h2

/-- **Theorem 2.1(1) (`\label{SerreTheorem1}`, `SerreNumber.tex:244-246`):**
Every nonempty compact Hausdorff $p$-adic analytic $n$-manifold `X` over `K` is $p$-adic
analytically isomorphic to `DisjointPolydisc K r n` for some `r ≥ 1`. -/
theorem serre_theorem_2_1_part1 (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) (X : Type*) [Nonempty X] [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)] :
    ∃ r : ℕ, 1 ≤ r ∧
      Nonempty (@AnalyticManifoldIso K _ _ _ _ n X (DisjointPolydisc K r n) _ _ _
        (disjointPolydiscChartedSpace K r n)) := by
  obtain ⟨r, hr, ⟨f⟩⟩ := LocalField.AnalyticManifoldIso.exists_disjointPolydisc K n X
  exact ⟨r, hr, ⟨f⟩⟩

/-- **Theorem 2.1(2) (`\label{SerreTheorem1}`, `SerreNumber.tex:248-250`):**
For `r, r' ≥ 1` and `n ≥ 1`, `DisjointPolydisc K r n` and `DisjointPolydisc K r' n` are
$p$-adic analytically isomorphic if and only if `r ≡ r' [MOD Nat.card 𝓀[K] - 1]`. -/
theorem serre_theorem_2_1_part2 (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {r r' n : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r') (hn : 1 ≤ n) :
    Nonempty (@AnalyticManifoldIso K _ _ _ _ n (DisjointPolydisc K r n)
      (DisjointPolydisc K r' n) _ _
      (disjointPolydiscChartedSpace K r n) (disjointPolydiscChartedSpace K r' n)) ↔
      r ≡ r' [MOD Nat.card 𝓀[K] - 1] := by
  let _ := LocalField.disjointPolydiscChartedSpace K r n
  let _ := LocalField.disjointPolydiscChartedSpace K r' n
  exact LocalField.disjointPolydisc_analyticIso_iff K hr hr' hn

/-- **Theorem 2.1(2), dimension-`0` sharpness:**
In dimension `0`, `DisjointPolydisc K r 0` and `DisjointPolydisc K r' 0` are $p$-adic
analytically isomorphic if and only if `r = r'`. -/
theorem serre_theorem_2_1_part2_dim_zero (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r r' : ℕ} :
    Nonempty (@AnalyticManifoldIso K _ _ _ _ 0 (DisjointPolydisc K r 0)
      (DisjointPolydisc K r' 0) _ _
      (disjointPolydiscChartedSpace K r 0) (disjointPolydiscChartedSpace K r' 0)) ↔
      r = r' := by
  refine ⟨fun ⟨f⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact (not_disjointPolydisc_analyticIso_of_zero_dim K hne).false f
  · rintro rfl
    let _ := LocalField.disjointPolydiscChartedSpace K r 0
    let _ := LocalField.disjointPolydisc_hasGroupoid K r 0
    exact ⟨AnalyticManifoldIso.refl K 0 (DisjointPolydisc K r 0)⟩

/-- **Theorem 2.2(1) (`\label{Serre1}`, `SerreNumber.tex:310-313`):**
Every compact Hausdorff $p$-adic analytic $n$-manifold `X` over `K` admits a nowhere vanishing
analytic differential $n$-form. -/
theorem serre_theorem_2_2_part1 (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)] :
    Nonempty (NowhereVanishingAnalyticForm K n X) :=
  LocalField.exists_nowhereVanishingAnalyticForm K n X

/-- **Theorem 2.2(2) (`\label{Serre1}`, `SerreNumber.tex:314-322`):**
For any compact Hausdorff $p$-adic analytic $n$-manifold `X` over `K`, any nowhere vanishing
analytic $n$-form `ω`, and any associated `AnalyticVolumeMeasure` `μω`, there exist `a, b : ℕ`
such that `μω.measure.real Set.univ = a / q ^ b` and
`(a : ZMod (q - 1)) = serreInvariant K μω huniv = manifoldSerreInvariant K n X`. -/
theorem serre_theorem_2_2_part2 (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) :
    ∃ (a b : ℕ) (huniv : IsQAdicRat K (μω.measure.real Set.univ)),
      μω.measure.real Set.univ = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b ∧
      (a : ZMod (Nat.card 𝓀[K] - 1)) = serreInvariant K μω huniv ∧
      serreInvariant K μω huniv = manifoldSerreInvariant K n X := by
  obtain ⟨a, b, hab, _hmod⟩ :=
    LocalField.exists_univ_eq_div_pow_and_modEq_serreInvariant K μω
  have huniv : IsQAdicRat K (μω.measure.real Set.univ) :=
    (isQAdicRat_def K _).mpr ⟨(a : ℤ), b, by simpa using hab⟩
  refine ⟨a, b, huniv, hab, ?_, serreInvariant_eq_manifoldSerreInvariant K μω huniv⟩
  exact (serreInvariant_eq_of_univ_eq K μω huniv a b hab).symm

/-- **Consequence of Theorem 2.2 (`SerreNumber.tex:328`):** Every nowhere vanishing analytic
differential $n$-form `ω` on a compact Hausdorff $p$-adic analytic $n$-manifold `X` admits an
associated finite Borel `AnalyticVolumeMeasure`. -/
theorem exists_analyticVolumeMeasure (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (ω : NowhereVanishingAnalyticForm K n X) :
    Nonempty (AnalyticVolumeMeasure K ω) :=
  LocalField.exists_analyticVolumeMeasure K ω

/-- Unconditional concrete non-vacuity witness on `ℚ_[5]` (`q = 5`, `r = 6`, `r' = 2`, `n = 1`):
`DisjointPolydisc (ℚ_[5]) 6 1` and `DisjointPolydisc (ℚ_[5]) 2 1` are analytically isomorphic
(with `6 ≠ 2` and `6 ≡ 2 [MOD 4]`), are non-isomorphic in dimension `0` and for `r = 3` vs `r' = 2`,
share canonical Serre invariant `2 (mod 4)`, and carry an explicit volume measure of total mass `6`
whose volume-based Serre invariant agrees with `manifoldSerreInvariant`. -/
theorem serre_theorem_unconditional_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
    have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
    let _ : ChartedSpace (Fin 1 → ℚ_[5]) (DisjointPolydisc (ℚ_[5]) 6 1) :=
      disjointPolydiscChartedSpace (ℚ_[5]) 6 1
    let _ : ChartedSpace (Fin 1 → ℚ_[5]) (DisjointPolydisc (ℚ_[5]) 2 1) :=
      disjointPolydiscChartedSpace (ℚ_[5]) 2 1
    let _ : HasGroupoid (DisjointPolydisc (ℚ_[5]) 6 1) (analyticGroupoid (ℚ_[5]) 1) :=
      disjointPolydisc_hasGroupoid (ℚ_[5]) 6 1
    let _ : HasGroupoid (DisjointPolydisc (ℚ_[5]) 2 1) (analyticGroupoid (ℚ_[5]) 1) :=
      disjointPolydisc_hasGroupoid (ℚ_[5]) 2 1
    Nat.card 𝓀[ℚ_[5]] = 5 ∧
      Nonempty (@AnalyticManifoldIso (ℚ_[5]) _ _ _ _ 1
        (DisjointPolydisc (ℚ_[5]) 6 1) (DisjointPolydisc (ℚ_[5]) 2 1) _ _
        (disjointPolydiscChartedSpace (ℚ_[5]) 6 1) (disjointPolydiscChartedSpace (ℚ_[5]) 2 1)) ∧
      IsEmpty (@AnalyticManifoldIso (ℚ_[5]) _ _ _ _ 0
        (DisjointPolydisc (ℚ_[5]) 6 0) (DisjointPolydisc (ℚ_[5]) 2 0) _ _
        (disjointPolydiscChartedSpace (ℚ_[5]) 6 0) (disjointPolydiscChartedSpace (ℚ_[5]) 2 0)) ∧
      IsEmpty (@AnalyticManifoldIso (ℚ_[5]) _ _ _ _ 1
        (DisjointPolydisc (ℚ_[5]) 3 1) (DisjointPolydisc (ℚ_[5]) 2 1) _ _
        (disjointPolydiscChartedSpace (ℚ_[5]) 3 1) (disjointPolydiscChartedSpace (ℚ_[5]) 2 1)) ∧
      manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 6 1) =
        (2 : ZMod (Nat.card 𝓀[ℚ_[5]] - 1)) ∧
      manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 6 1) =
        manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) ∧
      ∃ (ω : NowhereVanishingAnalyticForm (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 6 1))
        (μω : AnalyticVolumeMeasure (ℚ_[5]) ω)
        (huniv : IsQAdicRat (ℚ_[5]) (μω.measure.real Set.univ)),
        μω.measure.real Set.univ = 6 ∧
        serreInvariant (ℚ_[5]) μω huniv =
          manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 6 1) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
  have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
  let _ : ChartedSpace (Fin 1 → ℚ_[5]) (DisjointPolydisc (ℚ_[5]) 6 1) :=
    disjointPolydiscChartedSpace (ℚ_[5]) 6 1
  let _ : ChartedSpace (Fin 1 → ℚ_[5]) (DisjointPolydisc (ℚ_[5]) 2 1) :=
    disjointPolydiscChartedSpace (ℚ_[5]) 2 1
  let _ : HasGroupoid (DisjointPolydisc (ℚ_[5]) 6 1) (analyticGroupoid (ℚ_[5]) 1) :=
    disjointPolydisc_hasGroupoid (ℚ_[5]) 6 1
  let _ : HasGroupoid (DisjointPolydisc (ℚ_[5]) 2 1) (analyticGroupoid (ℚ_[5]) 1) :=
    disjointPolydisc_hasGroupoid (ℚ_[5]) 2 1
  have hcard : Nat.card 𝓀[ℚ_[5]] = 5 := Padic.natCard_residueField 5
  have hiso : Nonempty (@AnalyticManifoldIso (ℚ_[5]) _ _ _ _ 1
      (DisjointPolydisc (ℚ_[5]) 6 1) (DisjointPolydisc (ℚ_[5]) 2 1) _ _
      (disjointPolydiscChartedSpace (ℚ_[5]) 6 1)
      (disjointPolydiscChartedSpace (ℚ_[5]) 2 1)) := by
    refine (serre_theorem_2_1_part2 (ℚ_[5]) (by omega) (by omega) le_rfl).mpr ?_
    rw [hcard]
    decide
  have hzero : IsEmpty (@AnalyticManifoldIso (ℚ_[5]) _ _ _ _ 0
      (DisjointPolydisc (ℚ_[5]) 6 0) (DisjointPolydisc (ℚ_[5]) 2 0) _ _
      (disjointPolydiscChartedSpace (ℚ_[5]) 6 0)
      (disjointPolydiscChartedSpace (ℚ_[5]) 2 0)) :=
    not_disjointPolydisc_analyticIso_of_zero_dim (ℚ_[5]) (by omega)
  have hneq : IsEmpty (@AnalyticManifoldIso (ℚ_[5]) _ _ _ _ 1
      (DisjointPolydisc (ℚ_[5]) 3 1) (DisjointPolydisc (ℚ_[5]) 2 1) _ _
      (disjointPolydiscChartedSpace (ℚ_[5]) 3 1)
      (disjointPolydiscChartedSpace (ℚ_[5]) 2 1)) := by
    refine ⟨fun f ↦ ?_⟩
    have hmod := (serre_theorem_2_1_part2 (ℚ_[5]) (r := 3) (r' := 2) (n := 1)
      (by omega) (by omega) le_rfl).mp ⟨f⟩
    rw [hcard] at hmod
    revert hmod
    decide
  have hinv6 : manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 6 1) =
      (2 : ZMod (Nat.card 𝓀[ℚ_[5]] - 1)) := by
    dsimp only [manifoldSerreInvariant]
    rw [LocalField.serreInvariant_disjointPolydisc, hcard]
    decide
  have hinv2 : manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) =
      (2 : ZMod (Nat.card 𝓀[ℚ_[5]] - 1)) := by
    dsimp only [manifoldSerreInvariant]
    rw [LocalField.serreInvariant_disjointPolydisc]
    simp
  refine ⟨hcard, hiso, hzero, hneq, hinv6, hinv6.trans hinv2.symm,
    disjointPolydiscTopForm (ℚ_[5]) 6 1, disjointPolydiscVolumeMeasure (ℚ_[5]) 6 1,
    isQAdicRat_disjointPolydisc_univ (ℚ_[5]) 6 1,
    disjointPolydiscVolumeMeasure_measure_real_univ (ℚ_[5]) 6 1, ?_⟩
  dsimp only [manifoldSerreInvariant]
  rw [serreInvariant_disjointPolydisc (ℚ_[5]) 6 1, LocalField.serreInvariant_disjointPolydisc]

end Papers.arxiv_2511_20631
