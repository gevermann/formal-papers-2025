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

public import PaperLib.NumberTheory.LocalField.PadicVolumeMeasure
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2511_20631.Manifold

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Equalising Atlases, Nested Annuli, and Vladimirov--Zúñiga Operators

Formalizes Section 3 of Bradley and Morán Ledezma, *Hearing the Serre invariant of a compact
$p$-adic analytic manifold* (`arXiv:2511.20631`, `SerreNumber.tex`), under standard Lean axioms:

1. **Equalising atlases, atlas balls, join, largest ball, nerve, and nested annuli**:
   `EqualisingAtlas`, `IsAtlasBall`, `CommonBallExists`, `pointJoin`, `largestBall`,
   `NerveAdjacent`, `NerveConnected`, `IsNerveSimplex`, `minimalSimplex`, `IsSimplicialPathSet`,
   `geodeticDist`, and the derived `HasNestedAnnulusDecomposition`
   (`largestBallNestedAnnulusDecomposition`).
2. **Laplace--Beltrami and Vladimirov--Zúñiga operators**:
   `laplaceBeltramiOp`, `vladimirovZunigaKernel`, `vladimirovZunigaOp`, and agreement on atlas balls
   (`laplaceBeltramiOp_eq_vladimirovZunigaOp_on_ball`).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

open PaperLib

section EqualisingAtlases

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Finite equalising atlas $\mathcal{A}$ on a compact $p$-adic analytic $n$-manifold `X`
(`Section 3`, lines 339–351). -/
structure EqualisingAtlas (n : ℕ) (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) where
  /-- Indexing type of the charts in the equalising atlas. -/
  Index : Type*
  /-- Finiteness of the chart index type. -/
  fintypeIndex : Fintype Index
  nonemptyIndex : Nonempty Index
  /-- Chart homeomorphism into coordinate space associated to each index. -/
  chart : Index → OpenPartialHomeomorph X (Fin n → K)
  chart_mem_atlas : ∀ i : Index, chart i ∈ atlas (Fin n → K) X
  iUnion_source : (⋃ i : Index, (chart i).source) = Set.univ
  distinct_sources : ∀ i j : Index, (chart i).source = (chart j).source → i = j
  /-- Minimal valuation depth above which coordinate balls are equalised. -/
  equalising_depth : ℤ
  equalising : ∀ (i j : Index) (a : Fin n → K) (m : ℤ),
    equalising_depth ≤ m → coordBall K n a m ⊆ (chart i).target →
    (chart i).symm '' coordBall K n a m ⊆ (chart j).source →
    ∃ b : Fin n → K, (chart j) '' ((chart i).symm '' coordBall K n a m) = coordBall K n b m
  coeff_abs_const_on_ball : ∀ (i : Index) (a : Fin n → K) (m : ℤ),
    equalising_depth ≤ m → coordBall K n a m ⊆ (chart i).target →
    ∃ c : ℤ, ∀ z ∈ coordBall K n a m,
      (TauCeti.normalizedAbsoluteValue K (ω.coeff (chart i) z) : ℚ) =
        (Nat.card 𝓀[K] : ℚ) ^ (-c)

/-- Fintype instance on the chart index type `𝒜.Index` of an equalising atlas. -/
local instance instFintypeEqualisingAtlasIndex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) : Fintype 𝒜.Index :=
  𝒜.fintypeIndex

/-- Atlas ball of valuation depth `m` (`Section 3`, line 353). -/
@[expose]
def IsAtlasBall {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (B : Set X) (m : ℤ) : Prop :=
  𝒜.equalising_depth ≤ m ∧ ∃ (i : 𝒜.Index) (a : Fin n → K),
    coordBall K n a m ⊆ (𝒜.chart i).target ∧ B = (𝒜.chart i).symm '' coordBall K n a m

/-- Every atlas ball is open in `X`. -/
theorem IsAtlasBall.isOpen {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {n : ℕ}
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m : ℤ}
    (hB : IsAtlasBall K 𝒜 B m) : IsOpen B := by
  obtain ⟨_, i, a, hsub, rfl⟩ := hB
  have hpre : (𝒜.chart i).symm '' coordBall K n a m =
      (𝒜.chart i).source ∩ (𝒜.chart i) ⁻¹' coordBall K n a m := by
    ext x
    simp only [mem_image, mem_inter_iff, mem_preimage]
    refine ⟨?_, fun ⟨hx, hxz⟩ ↦ ⟨𝒜.chart i x, hxz, (𝒜.chart i).left_inv hx⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨(𝒜.chart i).map_target (hsub hz), by rwa [(𝒜.chart i).right_inv (hsub hz)]⟩
  rw [hpre]
  exact (𝒜.chart i).isOpen_inter_preimage (isClopen_coordBall K n a m).isOpen

/-- Every atlas ball is clopen in Hausdorff `X`. -/
theorem IsAtlasBall.isClopen {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {n : ℕ} [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)] {ω : NowhereVanishingAnalyticForm K n X}
    {μω : AnalyticVolumeMeasure K ω} {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m : ℤ}
    (hB : IsAtlasBall K 𝒜 B m) : IsClopen B := by
  have himg_open := hB.isOpen K
  obtain ⟨_, i, a, hsub, rfl⟩ := hB
  have hcomp : IsCompact (coordBall K n a m) := LocalField.isCompact_coordBall K n a m
  exact ⟨(hcomp.image_of_continuousOn ((𝒜.chart i).symm.continuousOn.mono hsub)).isClosed,
    himg_open⟩

/-- Every atlas ball is measurable in `X`. -/
theorem IsAtlasBall.measurableSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {n : ℕ} [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m : ℤ}
    (hB : IsAtlasBall K 𝒜 B m) : MeasurableSet B :=
  (hB.isOpen K).measurableSet

/-- Volume of a chart image of `coordBall K n a m` when `|ω.coeff|_K = q ^ (-c)`. -/
theorem measureReal_chart_coordBall_eq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (i : 𝒜.Index) (a : Fin n → K) (m c : ℤ)
    (hsub : coordBall K n a m ⊆ (𝒜.chart i).target)
    (hmeas : MeasurableSet ((𝒜.chart i).symm '' coordBall K n a m))
    (hc : ∀ z ∈ coordBall K n a m,
      (TauCeti.normalizedAbsoluteValue K (ω.coeff (𝒜.chart i) z) : ℚ) =
        (Nat.card 𝓀[K] : ℚ) ^ (-c)) :
    μω.measure.real ((𝒜.chart i).symm '' coordBall K n a m) =
      (Nat.card 𝓀[K] : ℝ) ^ (-c - (n : ℤ) * m) := by
  have hB_sub : (𝒜.chart i).symm '' coordBall K n a m ⊆ (𝒜.chart i).source :=
    fun _ ⟨z, hz, hy⟩ ↦ hy ▸ (𝒜.chart i).map_target (hsub hz)
  have himg_eq : (𝒜.chart i) '' ((𝒜.chart i).symm '' coordBall K n a m) = coordBall K n a m := by
    ext z
    simp only [mem_image]
    refine ⟨?_, fun hz ↦ ⟨(𝒜.chart i).symm z, ⟨z, hz, rfl⟩, (𝒜.chart i).right_inv (hsub hz)⟩⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [(𝒜.chart i).right_inv (hsub hw)]
  have hmu := μω.measure_eq_chart_integral (𝒜.chart i) (𝒜.chart_mem_atlas i)
    ((𝒜.chart i).symm '' coordBall K n a m) hmeas hB_sub
  rw [himg_eq] at hmu
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hq0_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hconst_enn : Set.EqOn
      (fun z ↦ ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (ω.coeff (𝒜.chart i) z)))
      (fun _ ↦ (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-c)) (coordBall K n a m) := by
    intro z hz
    dsimp only
    have hcz : (TauCeti.normalizedAbsoluteValue K (ω.coeff (𝒜.chart i) z) : ℝ) =
        (((Nat.card 𝓀[K] : ℝ≥0) ^ (-c) : ℝ≥0) : ℝ) := by
      simpa using congrArg (Rat.cast : ℚ → ℝ) (hc z hz)
    rw [hcz, ENNReal.ofReal_coe_nnreal, ENNReal.coe_zpow hq0_nn, ENNReal.coe_natCast]
  rw [setLIntegral_congr_fun (measurableSet_coordBall K n a m) hconst_enn,
    setLIntegral_const, haarProd_coordBall] at hmu
  rw [Measure.real, hmu, ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hpow_r : ∀ k : ℤ, ((Nat.card 𝓀[K] : ℝ≥0∞) ^ k).toReal = (Nat.card 𝓀[K] : ℝ) ^ k := fun k ↦ by
    rw [show (Nat.card 𝓀[K] : ℝ≥0∞) = ((Nat.card 𝓀[K] : ℝ≥0) : ℝ≥0∞) from rfl,
      ← ENNReal.coe_zpow hq0_nn, ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [hpow_r (-c), hpow_r (-m), ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq_pos.ne']
  congr 1
  ring

/-- An atlas ball `B` of depth `m` has volume `q ^ (-densityExp - n * m)`. -/
theorem IsAtlasBall.measureReal_eq_pow {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m : ℤ} (hB : IsAtlasBall K 𝒜 B m) :
    ∃ densityExp : ℤ,
      μω.measure.real B = (Nat.card 𝓀[K] : ℝ) ^ (-densityExp - (n : ℤ) * m) := by
  have hB_meas : MeasurableSet B := hB.measurableSet K
  obtain ⟨hm, i, a, hsub, rfl⟩ := hB
  obtain ⟨c, hc⟩ := 𝒜.coeff_abs_const_on_ball i a m hm hsub
  exact ⟨c, measureReal_chart_coordBall_eq K 𝒜 i a m c hsub hB_meas hc⟩

/-- The real volume `μ_ω(B)` of an atlas ball is a $q$-adic rational. -/
theorem IsAtlasBall.isQAdicRat_measureReal {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m : ℤ}
    (hB : IsAtlasBall K 𝒜 B m) : IsQAdicRat K (μω.measure.real B) := by
  obtain ⟨c, hc⟩ := hB.measureReal_eq_pow K
  rw [hc]
  exact isQAdicRat_zpow K (-c - (n : ℤ) * m)

/-- The Serre invariant residue of any atlas ball equals `1` modulo `q - 1`. -/
theorem IsAtlasBall.qRatMod_measureReal_eq_one {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m : ℤ}
    (hB : IsAtlasBall K 𝒜 B m) : qRatMod K (hB.isQAdicRat_measureReal K) = 1 := by
  obtain ⟨c, hc⟩ := hB.measureReal_eq_pow K
  have hz : IsQAdicRat K ((Nat.card 𝓀[K] : ℝ) ^ (-c - (n : ℤ) * m)) :=
    isQAdicRat_zpow K (-c - (n : ℤ) * m)
  obtain ⟨a, b, hab⟩ := (isQAdicRat_def K _).mp hz
  rw [qRatMod_eq_of_eq K _ a b (hc.trans hab),
    ← qRatMod_eq_of_eq K (isQAdicRat_zpow K (-c - (n : ℤ) * m)) a b hab, qRatMod_zpow]

/-- Predicate expressing that `x, y : X` lie in a common atlas ball. -/
@[expose]
def CommonBallExists {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x y : X) : Prop :=
  ∃ (m : ℤ) (B : Set X), IsAtlasBall K 𝒜 B m ∧ x ∈ B ∧ y ∈ B

/-- The join $x \wedge y = \bigcap_{B \ni x, y} B$ (`Section 3`, line 355). -/
@[expose]
def pointJoin {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x y : X) : Set X :=
  ⋂₀ {B : Set X | ∃ m : ℤ, IsAtlasBall K 𝒜 B m ∧ x ∈ B ∧ y ∈ B}

theorem pointJoin_def {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x y : X) :
    pointJoin K 𝒜 x y = ⋂₀ {B : Set X | ∃ m : ℤ, IsAtlasBall K 𝒜 B m ∧ x ∈ B ∧ y ∈ B} := rfl

theorem mem_pointJoin_iff {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x y p : X) :
    p ∈ pointJoin K 𝒜 x y ↔ ∀ (B : Set X) (m : ℤ), IsAtlasBall K 𝒜 B m → x ∈ B → y ∈ B → p ∈ B := by
  simp only [pointJoin_def, mem_sInter, mem_ofPred_eq]
  exact ⟨fun h B m hB hx hy ↦ h B ⟨m, hB, hx, hy⟩, fun h B ⟨m, hB, hx, hy⟩ ↦ h B m hB hx hy⟩

/-- The largest atlas ball $U(x) = \bigcup_{B \ni x} B$ (`Section 3`, line 437). -/
@[expose]
def largestBall {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x : X) : Set X :=
  ⋃₀ {B : Set X | ∃ m : ℤ, IsAtlasBall K 𝒜 B m ∧ x ∈ B}

theorem largestBall_def {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x : X) :
    largestBall K 𝒜 x = ⋃₀ {B : Set X | ∃ m : ℤ, IsAtlasBall K 𝒜 B m ∧ x ∈ B} := rfl

theorem mem_largestBall_iff {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x p : X) :
    p ∈ largestBall K 𝒜 x ↔ ∃ (B : Set X) (m : ℤ), IsAtlasBall K 𝒜 B m ∧ x ∈ B ∧ p ∈ B := by
  simp only [largestBall_def, mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨B, ⟨m, hB, hx⟩, hp⟩ ↦ ⟨B, m, hB, hx, hp⟩,
    fun ⟨B, m, hB, hx, hp⟩ ↦ ⟨B, ⟨m, hB, hx⟩, hp⟩⟩

/-- Adjacency in the nerve complex $N(\mathcal{A})$ (`Section 3`, line 344). -/
@[expose]
def NerveAdjacent {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (i j : 𝒜.Index) : Prop :=
  ((𝒜.chart i).source ∩ (𝒜.chart j).source).Nonempty

theorem nerveAdjacent_def {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (i j : 𝒜.Index) :
    NerveAdjacent K 𝒜 i j = ((𝒜.chart i).source ∩ (𝒜.chart j).source).Nonempty := rfl

/-- Connectedness of the nerve complex $N(\mathcal{A})$ (`Section 3`, line 345). -/
@[expose]
def NerveConnected {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) : Prop :=
  ∀ i j : 𝒜.Index, Relation.ReflTransGen (NerveAdjacent K 𝒜) i j

theorem nerveConnected_def {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) :
    NerveConnected K 𝒜 = ∀ i j : 𝒜.Index, Relation.ReflTransGen (NerveAdjacent K 𝒜) i j := rfl

/-- Simplex in the nerve complex $N(\mathcal{A})$ (`Section 3`, line 344). -/
@[expose]
def IsNerveSimplex {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (σ : Finset 𝒜.Index) : Prop :=
  σ.Nonempty ∧ (⋂ i ∈ σ, (𝒜.chart i).source).Nonempty

/-- Highest-dimensional nerve simplex $\sigma(x)$ containing `x` (`Section 3`, line 359). -/
@[expose]
noncomputable def minimalSimplex {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x : X) : Finset 𝒜.Index := by
  classical
  exact Finset.univ.filter (fun i ↦ x ∈ (𝒜.chart i).source)

@[simp]
theorem mem_minimalSimplex_iff {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x : X) (i : 𝒜.Index) :
    i ∈ minimalSimplex K 𝒜 x ↔ x ∈ (𝒜.chart i).source := by
  classical
  simp [minimalSimplex]

/-- `minimalSimplex K 𝒜 x` is a nonempty nerve simplex. -/
theorem isNerveSimplex_minimalSimplex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x : X) :
    IsNerveSimplex K 𝒜 (minimalSimplex K 𝒜 x) := by
  have hx : x ∈ ⋃ i : 𝒜.Index, (𝒜.chart i).source := 𝒜.iUnion_source ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  refine ⟨⟨i, (mem_minimalSimplex_iff K 𝒜 x i).mpr hi⟩, ⟨x, ?_⟩⟩
  simp only [mem_iInter, mem_minimalSimplex_iff]
  exact fun _ h ↦ h

/-- Simplicial path support between $\sigma(x)$ and $\sigma(y)$ (`Section 3`, line 367). -/
@[expose]
def IsSimplicialPathSet {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x y : X) (s : Finset 𝒜.Index) : Prop :=
  ∃ i₀ ∈ minimalSimplex K 𝒜 x, ∃ i₁ ∈ minimalSimplex K 𝒜 y,
    i₀ ∈ s ∧ i₁ ∈ s ∧
    Relation.ReflTransGen (fun a b ↦ a ∈ s ∧ b ∈ s ∧ NerveAdjacent K 𝒜 a b) i₀ i₁

/-- Existence of a simplicial path set when `NerveConnected K 𝒜` holds. -/
theorem exists_isSimplicialPathSet_of_nerveConnected {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (hconn : NerveConnected K 𝒜) (x y : X) :
    ∃ s : Finset 𝒜.Index, IsSimplicialPathSet K 𝒜 x y s := by
  obtain ⟨i₀, hi₀⟩ := (isNerveSimplex_minimalSimplex K 𝒜 x).1
  obtain ⟨i₁, hi₁⟩ := (isNerveSimplex_minimalSimplex K 𝒜 y).1
  refine ⟨Finset.univ, i₀, hi₀, i₁, hi₁, Finset.mem_univ i₀, Finset.mem_univ i₁, ?_⟩
  generalize hconn i₀ i₁ = p
  clear hi₀ hi₁
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩

/-- The $p$-adic geodetic distance $d_g(x, y)$ (`Section 3`, lines 364–368). -/
@[expose]
noncomputable def geodeticDist {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x y : X) : ℝ := by
  classical
  exact if CommonBallExists K 𝒜 x y then
    μω.measure.real (pointJoin K 𝒜 x y)
  else
    sInf {r : ℝ | ∃ s : Finset 𝒜.Index, IsSimplicialPathSet K 𝒜 x y s ∧
      r = μω.measure.real (⋃ i ∈ s, (𝒜.chart i).source)}

/-- On common-ball pairs, `geodeticDist` equals `μω.measure.real (pointJoin K 𝒜 x y)`. -/
theorem geodeticDist_eq_measureReal_pointJoin {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) {x y : X} (hxy : CommonBallExists K 𝒜 x y) :
    geodeticDist K 𝒜 x y = μω.measure.real (pointJoin K 𝒜 x y) := by
  classical
  simp [geodeticDist, hxy]

/-- The $p$-adic Laplace--Beltrami operator $\Delta^s$ (`Section 3`, line 376). -/
@[expose]
noncomputable def laplaceBeltramiOp {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) (u : LocallyConstant X ℂ) (x : X) : ℂ :=
  ∫ y : X, (((geodeticDist K 𝒜 x y) ^ (-s) : ℝ) : ℂ) * (u x - u y) ∂μω.measure

/-- Nested annulus decomposition of $U(x) \setminus B$ around $x \in B \subseteq U(x)$. -/
structure HasNestedAnnulusDecomposition {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (x : X) (B : Set X) where
  /-- Valuation depth of the outer largest atlas ball `largestBall K 𝒜 x`. -/
  outerDepth : ℤ
  /-- Valuation depth of the inner atlas ball `B`. -/
  innerDepth : ℤ
  outerDepth_le_innerDepth : outerDepth ≤ innerDepth
  /-- Common density exponent $c \in \mathbb{Z}$ for `ω` on `largestBall K 𝒜 x`. -/
  densityExp : ℤ
  isAtlasBall_largestBall : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) outerDepth
  isAtlasBall_ball : IsAtlasBall K 𝒜 B innerDepth
  mem_ball : x ∈ B
  ball_subset_largestBall : B ⊆ largestBall K 𝒜 x
  measureReal_ball_eq :
    μω.measure.real B = (Nat.card 𝓀[K] : ℝ) ^ (-densityExp - (n : ℤ) * innerDepth)
  measureReal_largestBall_eq :
    μω.measure.real (largestBall K 𝒜 x) =
      (Nat.card 𝓀[K] : ℝ) ^ (-densityExp - (n : ℤ) * outerDepth)
  /-- Annular shell at valuation depth `k`, partitioning `largestBall K 𝒜 x \ B`. -/
  shell : ℤ → Set X
  measurableSet_shell : ∀ k ∈ Finset.Ico outerDepth innerDepth, MeasurableSet (shell k)
  pairwiseDisjoint_shell :
    (Finset.Ico outerDepth innerDepth : Set ℤ).PairwiseDisjoint shell
  annulus_eq_biUnion :
    largestBall K 𝒜 x \ B = ⋃ k ∈ Finset.Ico outerDepth innerDepth, shell k
  measureReal_shell_eq : ∀ k ∈ Finset.Ico outerDepth innerDepth,
    μω.measure.real (shell k) =
      (Nat.card 𝓀[K] : ℝ) ^ (-densityExp - (n : ℤ) * (k + 1)) *
        ((Nat.card 𝓀[K] : ℝ) ^ n - 1)
  commonBallExists_of_mem_shell : ∀ k ∈ Finset.Ico outerDepth innerDepth,
    ∀ y ∈ shell k, CommonBallExists K 𝒜 x y
  isAtlasBall_pointJoin_of_mem_shell : ∀ k ∈ Finset.Ico outerDepth innerDepth,
    ∀ y ∈ shell k, IsAtlasBall K 𝒜 (pointJoin K 𝒜 x y) k
  measureReal_pointJoin_of_mem_shell : ∀ k ∈ Finset.Ico outerDepth innerDepth,
    ∀ y ∈ shell k,
      μω.measure.real (pointJoin K 𝒜 x y) =
        (Nat.card 𝓀[K] : ℝ) ^ (-densityExp - (n : ℤ) * k)

/-- Any atlas ball `B` containing `x` lies inside `largestBall K 𝒜 x`. -/
theorem isAtlasBall_subset_largestBall {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m : ℤ} {x : X}
    (hB : IsAtlasBall K 𝒜 B m) (hx : x ∈ B) : B ⊆ largestBall K 𝒜 x :=
  fun _ hy ↦ (mem_largestBall_iff K 𝒜 x _).mpr ⟨B, m, hB, hx, hy⟩

/-- An atlas ball `B` of depth `m` contained in `(𝒜.chart i₀).source` and containing `z` is the
`i₀`-chart preimage of `coordBall K n (𝒜.chart i₀ z) m`. -/
theorem isAtlasBall_eq_chart_of_subset_source {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m : ℤ} {i₀ : 𝒜.Index} {z : X}
    (hB : IsAtlasBall K 𝒜 B m) (hB_src : B ⊆ (𝒜.chart i₀).source) (hz : z ∈ B) :
    coordBall K n (𝒜.chart i₀ z) m ⊆ (𝒜.chart i₀).target ∧
      B = (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ z) m := by
  obtain ⟨hm, j, b, hsub, rfl⟩ := hB
  obtain ⟨b', hb'⟩ := 𝒜.equalising j i₀ b m hm hsub hB_src
  have hz_img : 𝒜.chart i₀ z ∈ coordBall K n b' m := hb' ▸ mem_image_of_mem _ hz
  have himg_eq : (𝒜.chart i₀) '' ((𝒜.chart j).symm '' coordBall K n b m) =
      coordBall K n (𝒜.chart i₀ z) m :=
    hb'.trans (LocalField.coordBall_eq_of_mem K hz_img)
  refine ⟨?_, ?_⟩
  · rw [← himg_eq]
    rintro _ ⟨p, hp, rfl⟩
    exact (𝒜.chart i₀).map_source (hB_src hp)
  · rw [← himg_eq]
    ext p
    simp only [mem_image]
    refine ⟨fun hp ↦ ⟨𝒜.chart i₀ p, ⟨p, hp, rfl⟩, (𝒜.chart i₀).left_inv (hB_src hp)⟩, ?_⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rwa [(𝒜.chart i₀).left_inv (hB_src hq)]

omit [MeasurableSpace K] [BorelSpace K] in
/-- For `n ≥ 1`, coordinate ball inclusion reverses valuation depths. -/
theorem le_of_coordBall_subset {n : ℕ} (hn : 1 ≤ n) (a : Fin n → K) {m₁ m₂ : ℤ}
    (hsub : coordBall K n a m₁ ⊆ coordBall K n a m₂) : m₂ ≤ m₁ := by
  by_contra! hlt
  obtain ⟨z, hz⟩ := nonempty_coordSphere K hn a m₁
  rw [mem_coordSphere_iff] at hz
  exact hz.2 (coordBall_antitone K n a (by omega) (hsub hz.1))

/-- For `n ≥ 1`, the valuation depth of an atlas ball is uniquely determined. -/
theorem IsAtlasBall.depth_eq {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {B : Set X} {m₁ m₂ : ℤ} (hn : 1 ≤ n)
    (hB₁ : IsAtlasBall K 𝒜 B m₁) (hB₂ : IsAtlasBall K 𝒜 B m₂) : m₁ = m₂ := by
  rcases hB₂ with ⟨_, i₂, a₂, hsub₂, rfl⟩
  have hx : (𝒜.chart i₂).symm a₂ ∈ (𝒜.chart i₂).symm '' coordBall K n a₂ m₂ :=
    ⟨a₂, self_mem_coordBall K n a₂ m₂, rfl⟩
  have hsrc : (𝒜.chart i₂).symm '' coordBall K n a₂ m₂ ⊆ (𝒜.chart i₂).source := by
    rintro _ ⟨w, hw, rfl⟩
    exact (𝒜.chart i₂).map_target (hsub₂ hw)
  obtain ⟨hsub1, h1⟩ := isAtlasBall_eq_chart_of_subset_source K hB₁ hsrc hx
  have hsub_tr : ∀ {k₁ k₂ : ℤ} {c₁ c₂ : Fin n → K},
      coordBall K n c₁ k₁ ⊆ (𝒜.chart i₂).target →
      coordBall K n c₂ k₂ ⊆ (𝒜.chart i₂).target →
      (𝒜.chart i₂).symm '' coordBall K n c₁ k₁ ⊆
        (𝒜.chart i₂).symm '' coordBall K n c₂ k₂ →
      coordBall K n c₁ k₁ ⊆ coordBall K n c₂ k₂ := by
    intro k₁ k₂ c₁ c₂ hs₁ hs₂ himg w hw
    obtain ⟨u, hu, hu_eq⟩ := himg ⟨w, hw, rfl⟩
    have h1' := congrArg (𝒜.chart i₂) hu_eq
    rw [(𝒜.chart i₂).right_inv (hs₂ hu), (𝒜.chart i₂).right_inv (hs₁ hw)] at h1'
    exact h1' ▸ hu
  have hsub12 := hsub_tr hsub1 hsub₂ h1.symm.subset
  have hsub21 := hsub_tr hsub₂ hsub1 h1.subset
  rw [(𝒜.chart i₂).right_inv (hsub₂ (self_mem_coordBall K n a₂ m₂))] at hsub12 hsub21
  exact le_antisymm (le_of_coordBall_subset K hn _ hsub21) (le_of_coordBall_subset K hn _ hsub12)

/-- Any atlas ball `B'` containing `x` inside `U(x)` has depth `r_outer ≤ m'` and equals
`(𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ x) m'`. -/
theorem isAtlasBall_eq_chart_of_mem_largestBall {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} (hn : 1 ≤ n) {x : X} {i₀ : 𝒜.Index} {r_outer : ℤ}
    (hU_sub : coordBall K n (𝒜.chart i₀ x) r_outer ⊆ (𝒜.chart i₀).target)
    (hU_eq : largestBall K 𝒜 x = (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ x) r_outer)
    {B' : Set X} {m' : ℤ} (hB' : IsAtlasBall K 𝒜 B' m') (hxB' : x ∈ B') :
    r_outer ≤ m' ∧
      coordBall K n (𝒜.chart i₀ x) m' ⊆ (𝒜.chart i₀).target ∧
      B' = (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ x) m' := by
  have hB'_sub_U : B' ⊆ largestBall K 𝒜 x := isAtlasBall_subset_largestBall K hB' hxB'
  have hU_src : largestBall K 𝒜 x ⊆ (𝒜.chart i₀).source := by
    rw [hU_eq]
    rintro _ ⟨w, hw, rfl⟩
    exact (𝒜.chart i₀).map_target (hU_sub hw)
  obtain ⟨hsub', hB'_eq⟩ :=
    isAtlasBall_eq_chart_of_subset_source K hB' (hB'_sub_U.trans hU_src) hxB'
  have hcoord_sub :
      coordBall K n (𝒜.chart i₀ x) m' ⊆ coordBall K n (𝒜.chart i₀ x) r_outer := by
    intro w hw
    have hw_B' : (𝒜.chart i₀).symm w ∈ B' := by
      rw [hB'_eq]
      exact ⟨w, hw, rfl⟩
    have hw_U : (𝒜.chart i₀).symm w ∈ (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ x) r_outer :=
      hU_eq ▸ hB'_sub_U hw_B'
    obtain ⟨u, hu, hu_eq⟩ := hw_U
    have h1 := congrArg (𝒜.chart i₀) hu_eq
    rw [(𝒜.chart i₀).right_inv (hU_sub hu), (𝒜.chart i₀).right_inv (hsub' hw)] at h1
    exact h1 ▸ hu
  exact ⟨le_of_coordBall_subset K hn _ hcoord_sub, hsub', hB'_eq⟩

omit [MeasurableSpace K] [BorelSpace K] in
/-- Any point in `coordBall K n a r \ coordBall K n a d` (`r ≤ d`) lies in `coordSphere K n a k`
for some `k ∈ Finset.Ico r d`. -/
theorem exists_mem_coordSphere_of_mem_sdiff {n : ℕ} (a : Fin n → K) {r d : ℤ} (hrd : r ≤ d)
    {z : Fin n → K} (hzr : z ∈ coordBall K n a r) (hzd : z ∉ coordBall K n a d) :
    ∃ k ∈ Finset.Ico r d, z ∈ coordSphere K n a k := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hrd)
  have hd_eq : d = r + (m : ℤ) := by omega
  rw [hd_eq]
  suffices hstep : ∀ (m : ℕ) (r : ℤ), z ∈ coordBall K n a r →
      z ∉ coordBall K n a (r + (m : ℤ)) →
      ∃ k ∈ Finset.Ico r (r + (m : ℤ)), z ∈ coordSphere K n a k from
    hstep m r hzr (hd_eq ▸ hzd)
  intro m'
  induction m' with
  | zero =>
    intro r' hzr' hzd'
    simp only [CharP.cast_eq_zero, add_zero] at hzd'
    exact absurd hzr' hzd'
  | succ m' ih =>
    intro r' hzr' hzd'
    by_cases hz1 : z ∈ coordBall K n a (r' + 1)
    · have hzd'' : z ∉ coordBall K n a ((r' + 1) + (m' : ℤ)) := by
        rwa [show (r' + 1) + (m' : ℤ) = r' + ((m' + 1 : ℕ) : ℤ) by push_cast; ring]
      obtain ⟨k, hk, hzk⟩ := ih (r' + 1) hz1 hzd''
      rw [Finset.mem_Ico] at hk
      exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, by push_cast at hk ⊢; omega⟩, hzk⟩
    · refine ⟨r', Finset.mem_Ico.mpr ⟨le_rfl, by push_cast; omega⟩, ?_⟩
      rw [mem_coordSphere_iff]
      exact ⟨hzr', hz1⟩

/-- Point-join computation on spherical shells inside `(𝒜.chart i₀).source`. -/
theorem pointJoin_eq_chart_coordBall_of_mem_coordSphere {n : ℕ} {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    {𝒜 : EqualisingAtlas K n X μω} {i₀ : 𝒜.Index} {p y : X} {k : ℤ}
    (hk : 𝒜.equalising_depth ≤ k)
    (hp_src : p ∈ (𝒜.chart i₀).source) (hy_src : y ∈ (𝒜.chart i₀).source)
    (hsub_k : coordBall K n (𝒜.chart i₀ p) k ⊆ (𝒜.chart i₀).target)
    (hy_sph : 𝒜.chart i₀ y ∈ coordSphere K n (𝒜.chart i₀ p) k)
    (hball_src : ∀ (B' : Set X) (m' : ℤ),
      IsAtlasBall K 𝒜 B' m' → p ∈ B' → y ∈ B' → B' ⊆ (𝒜.chart i₀).source) :
    CommonBallExists K 𝒜 p y ∧
      pointJoin K 𝒜 p y = (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ p) k := by
  rw [mem_coordSphere_iff] at hy_sph
  let Bk : Set X := (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ p) k
  have hBk_ball : IsAtlasBall K 𝒜 Bk k := ⟨hk, i₀, 𝒜.chart i₀ p, hsub_k, rfl⟩
  have hpBk : p ∈ Bk := ⟨𝒜.chart i₀ p, self_mem_coordBall K n _ k, (𝒜.chart i₀).left_inv hp_src⟩
  have hyBk : y ∈ Bk := ⟨𝒜.chart i₀ y, hy_sph.1, (𝒜.chart i₀).left_inv hy_src⟩
  refine ⟨⟨k, Bk, hBk_ball, hpBk, hyBk⟩, Subset.antisymm (fun q hq ↦ ?_) (fun q hq ↦ ?_)⟩
  · exact (mem_pointJoin_iff K 𝒜 p y q).mp hq Bk k hBk_ball hpBk hyBk
  · rw [mem_pointJoin_iff]
    intro B' m' hB' hpB' hyB'
    obtain ⟨hsub', hB'_eq⟩ :=
      isAtlasBall_eq_chart_of_subset_source K hB' (hball_src B' m' hB' hpB' hyB') hpB'
    have hy_in : 𝒜.chart i₀ y ∈ coordBall K n (𝒜.chart i₀ p) m' := by
      have hyB'' : y ∈ (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ p) m' := hB'_eq ▸ hyB'
      obtain ⟨w, hw, hw_eq⟩ := hyB''
      have h1 := congrArg (𝒜.chart i₀) hw_eq
      rw [(𝒜.chart i₀).right_inv (hsub' hw)] at h1
      exact h1 ▸ hw
    have hm'_le : m' ≤ k := by
      by_contra! hm'_gt
      exact hy_sph.2 (coordBall_antitone K n _ (by omega) hy_in)
    obtain ⟨w, hw, rfl⟩ := hq
    exact hB'_eq ▸ ⟨w, coordBall_antitone K n _ hm'_le hw, rfl⟩

/-- Derives a complete `HasNestedAnnulusDecomposition K 𝒜 x B` directly from `EqualisingAtlas`
whenever `n ≥ 1`, `largestBall K 𝒜 x` is an atlas ball, and `B` is an atlas ball containing `x`. -/
@[expose]
noncomputable def largestBallNestedAnnulusDecomposition
    {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (hn : 1 ≤ n) {x : X} {B : Set X}
    {r_outer d_inner : ℤ}
    (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer)
    (hB : IsAtlasBall K 𝒜 B d_inner) (hxB : x ∈ B) :
    HasNestedAnnulusDecomposition K 𝒜 x B := by
  have hB_sub_U : B ⊆ largestBall K 𝒜 x := isAtlasBall_subset_largestBall K hB hxB
  have hxU : x ∈ largestBall K 𝒜 x := hB_sub_U hxB
  have hr_eq : 𝒜.equalising_depth ≤ r_outer := hU.1
  let i₀ : 𝒜.Index := Classical.choose hU.2
  have ha₀_spec := Classical.choose_spec (Classical.choose_spec hU.2)
  have hU_src : largestBall K 𝒜 x ⊆ (𝒜.chart i₀).source := by
    rw [ha₀_spec.2]
    rintro _ ⟨w, hw, rfl⟩
    exact (𝒜.chart i₀).map_target (ha₀_spec.1 hw)
  have hx_src : x ∈ (𝒜.chart i₀).source := hU_src hxU
  obtain ⟨hsub₀, hU_eq⟩ := isAtlasBall_eq_chart_of_subset_source K hU hU_src hxU
  obtain ⟨hrd, hsubB, hB_eq⟩ :=
    isAtlasBall_eq_chart_of_mem_largestBall K hn hsub₀ hU_eq hB hxB
  have hcoeff := 𝒜.coeff_abs_const_on_ball i₀ (𝒜.chart i₀ x) r_outer hr_eq hsub₀
  let densityExp : ℤ := Classical.choose hcoeff
  have hc_form := Classical.choose_spec hcoeff
  let ballImg : ℤ → Set X := fun m ↦ (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ x) m
  have hball_m : ∀ m : ℤ, r_outer ≤ m → IsAtlasBall K 𝒜 (ballImg m) m := fun m hrm ↦
    ⟨by omega, i₀, 𝒜.chart i₀ x, (coordBall_antitone K n _ hrm).trans hsub₀, rfl⟩
  have hvol_m : ∀ m : ℤ, r_outer ≤ m →
      μω.measure.real (ballImg m) = (Nat.card 𝓀[K] : ℝ) ^ (-densityExp - (n : ℤ) * m) :=
    fun m hrm ↦ measureReal_chart_coordBall_eq K 𝒜 i₀ (𝒜.chart i₀ x) m densityExp
      ((coordBall_antitone K n _ hrm).trans hsub₀) ((hball_m m hrm).measurableSet K)
      fun z hz ↦ hc_form z (coordBall_antitone K n _ hrm hz)
  let shell : ℤ → Set X := fun k ↦ (𝒜.chart i₀).symm '' coordSphere K n (𝒜.chart i₀ x) k
  have hshell_sdiff : ∀ k : ℤ, r_outer ≤ k → shell k = ballImg k \ ballImg (k + 1) := by
    intro k hrm
    have hsk := (coordBall_antitone K n (𝒜.chart i₀ x) hrm).trans hsub₀
    have hsk1 := (coordBall_antitone K n (𝒜.chart i₀ x) (by omega : r_outer ≤ k + 1)).trans hsub₀
    ext y
    simp only [shell, ballImg, Set.mem_sdiff, mem_image, mem_coordSphere_iff]
    refine ⟨?_, fun ⟨⟨z, hzk, heq⟩, hnot⟩ ↦ ⟨z, ⟨hzk, fun hzk1 ↦ hnot ⟨z, hzk1, heq⟩⟩, heq⟩⟩
    rintro ⟨z, ⟨hzk, hzk1⟩, rfl⟩
    refine ⟨⟨z, hzk, rfl⟩, ?_⟩
    rintro ⟨w, hwk1, heq⟩
    have h1 := congrArg (𝒜.chart i₀) heq
    rw [(𝒜.chart i₀).right_inv (hsk hzk), (𝒜.chart i₀).right_inv (hsk1 hwk1)] at h1
    exact hzk1 (h1 ▸ hwk1)
  have hshell_join : ∀ k ∈ Finset.Ico r_outer d_inner, ∀ y ∈ shell k,
      CommonBallExists K 𝒜 x y ∧ pointJoin K 𝒜 x y = ballImg k := by
    intro k hk y hy
    rw [Finset.mem_Ico] at hk
    obtain ⟨z, hz_sph, rfl⟩ := hy
    have hz_mem := (mem_coordSphere_iff K).mp hz_sph
    have hz_tgt : z ∈ (𝒜.chart i₀).target := (coordBall_antitone K n _ hk.1).trans hsub₀ hz_mem.1
    have hy_sph : 𝒜.chart i₀ ((𝒜.chart i₀).symm z) ∈ coordSphere K n (𝒜.chart i₀ x) k := by
      rwa [(𝒜.chart i₀).right_inv hz_tgt]
    exact pointJoin_eq_chart_coordBall_of_mem_coordSphere K (by omega) hx_src
      ((𝒜.chart i₀).map_target hz_tgt) ((coordBall_antitone K n _ hk.1).trans hsub₀) hy_sph
      fun B' m' hB' hxB' _ ↦ (isAtlasBall_subset_largestBall K hB' hxB').trans hU_src
  refine
    { outerDepth := r_outer
      innerDepth := d_inner
      outerDepth_le_innerDepth := hrd
      densityExp := densityExp
      isAtlasBall_largestBall := hU
      isAtlasBall_ball := hB
      mem_ball := hxB
      ball_subset_largestBall := hB_sub_U
      measureReal_ball_eq := hB_eq ▸ hvol_m d_inner hrd
      measureReal_largestBall_eq := hU_eq ▸ hvol_m r_outer le_rfl
      shell := shell
      measurableSet_shell := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        rw [hshell_sdiff k hk.1]
        exact ((hball_m k hk.1).measurableSet K).diff
          ((hball_m (k + 1) (by omega)).measurableSet K)
      pairwiseDisjoint_shell := fun k₁ hk₁ k₂ hk₂ hne ↦ by
        simp only [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
        have hz₁' := (mem_coordSphere_iff K).mp hz₁
        have hz₂' := (mem_coordSphere_iff K).mp hz₂
        have h12 : z₁ = z₂ := by
          have h1 := congrArg (𝒜.chart i₀) heq
          rw [(𝒜.chart i₀).right_inv ((coordBall_antitone K n _ hk₁.1).trans hsub₀ hz₁'.1),
            (𝒜.chart i₀).right_inv ((coordBall_antitone K n _ hk₂.1).trans hsub₀ hz₂'.1)] at h1
          exact h1.symm
        subst h12
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hz₁'.2 (coordBall_antitone K n _ (by omega) hz₂'.1)
        · exact hz₂'.2 (coordBall_antitone K n _ (by omega) hz₁'.1)
      annulus_eq_biUnion := ?_
      measureReal_shell_eq := fun k hk ↦ ?_
      commonBallExists_of_mem_shell := fun k hk y hy ↦ (hshell_join k hk y hy).1
      isAtlasBall_pointJoin_of_mem_shell := fun k hk y hy ↦ by
        rw [(hshell_join k hk y hy).2]
        exact hball_m k (Finset.mem_Ico.mp hk).1
      measureReal_pointJoin_of_mem_shell := fun k hk y hy ↦ by
        rw [(hshell_join k hk y hy).2]
        exact hvol_m k (Finset.mem_Ico.mp hk).1 }
  · ext y
    simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_Ico, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨hyU, hyB⟩
      have hyU' : y ∈ (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ x) r_outer := hU_eq ▸ hyU
      obtain ⟨z, hz_r, rfl⟩ := hyU'
      have hzd : z ∉ coordBall K n (𝒜.chart i₀ x) d_inner := fun hzd ↦ hyB (hB_eq ▸ ⟨z, hzd, rfl⟩)
      obtain ⟨k, hk, hzk⟩ := exists_mem_coordSphere_of_mem_sdiff K _ hrd hz_r hzd
      rw [Finset.mem_Ico] at hk
      exact ⟨k, hk, z, hzk, rfl⟩
    · rintro ⟨k, hk, z, hz_sph, rfl⟩
      have hz_mem := (mem_coordSphere_iff K).mp hz_sph
      refine ⟨hU_eq ▸ ⟨z, coordBall_antitone K n _ hk.1 hz_mem.1, rfl⟩, ?_⟩
      rintro hyB
      have hyB' : (𝒜.chart i₀).symm z ∈ (𝒜.chart i₀).symm '' coordBall K n (𝒜.chart i₀ x) d_inner :=
        hB_eq ▸ hyB
      obtain ⟨w, hwd, heq⟩ := hyB'
      have h1 := congrArg (𝒜.chart i₀) heq
      rw [(𝒜.chart i₀).right_inv ((coordBall_antitone K n _ hk.1).trans hsub₀ hz_mem.1),
        (𝒜.chart i₀).right_inv (hsubB hwd)] at h1
      subst h1
      exact hz_mem.2 (coordBall_antitone K n _ (by omega) hwd)
  · rw [Finset.mem_Ico] at hk
    have : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
    have hsplit : ballImg k = shell k ∪ ballImg (k + 1) := by
      rw [hshell_sdiff k hk.1, Set.sdiff_union_self,
        union_eq_left.mpr (image_mono (coordBall_antitone K n _ (by omega)))]
    have hsum := measureReal_union (μ := μω.measure)
      (hshell_sdiff k hk.1 ▸ disjoint_sdiff_self_left)
      ((hball_m (k + 1) (by omega)).measurableSet K)
    rw [← hsplit, hvol_m k hk.1, hvol_m (k + 1) (by omega)] at hsum
    have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hpow : (Nat.card 𝓀[K] : ℝ) ^ (-densityExp - (n : ℤ) * k) =
        (Nat.card 𝓀[K] : ℝ) ^ (-densityExp - (n : ℤ) * (k + 1)) * (Nat.card 𝓀[K] : ℝ) ^ n := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; ring
    linarith

end EqualisingAtlases

section VladimirovZunigaOperator
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The Vladimirov--Zúñiga kernel $k_0(x, y)$ (`Section 3`, line 383). -/
@[expose]
noncomputable def vladimirovZunigaKernel {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) (x y : X) : ℝ := by
  classical
  exact if CommonBallExists K 𝒜 x y then (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) else 1

theorem vladimirovZunigaKernel_def {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) (x y : X) :
    vladimirovZunigaKernel K 𝒜 s x y =
      by classical exact if CommonBallExists K 𝒜 x y then
        (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) else 1 := rfl

@[simp]
theorem vladimirovZunigaKernel_of_commonBall {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {x y : X} (h : CommonBallExists K 𝒜 x y) :
    vladimirovZunigaKernel K 𝒜 s x y = (μω.measure.real (pointJoin K 𝒜 x y)) ^ (-s) := by
  classical
  simp [vladimirovZunigaKernel_def, h]

@[simp]
theorem vladimirovZunigaKernel_of_not_commonBall {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {x y : X} (h : ¬ CommonBallExists K 𝒜 x y) :
    vladimirovZunigaKernel K 𝒜 s x y = 1 := by
  classical
  simp [vladimirovZunigaKernel_def, h]

/-- The Vladimirov--Zúñiga integral operator $\Delta_0^s$ (`Section 3`, line 395). -/
@[expose]
noncomputable def vladimirovZunigaOp {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) (u : LocallyConstant X ℂ) (x : X) : ℂ :=
  ∫ y : X, (vladimirovZunigaKernel K 𝒜 s x y : ℂ) * (u x - u y) ∂μω.measure

theorem vladimirovZunigaOp_def {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) (u : LocallyConstant X ℂ) (x : X) :
    vladimirovZunigaOp K 𝒜 s u x =
      ∫ y : X, (vladimirovZunigaKernel K 𝒜 s x y : ℂ) * (u x - u y) ∂μω.measure := rfl

/-- On any atlas ball `B`, `Δ^s` and `Δ_0^s` integrands agree for every `x ∈ B`. -/
theorem laplaceBeltramiOp_eq_vladimirovZunigaOp_on_ball {n : ℕ} {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) {B : Set X} {m : ℤ}
    (hB : IsAtlasBall K 𝒜 B m) (u : LocallyConstant X ℂ) {x : X} (hx : x ∈ B) :
    ∫ y in B, (((geodeticDist K 𝒜 x y) ^ (-s) : ℝ) : ℂ) * (u x - u y) ∂μω.measure =
      ∫ y in B, (vladimirovZunigaKernel K 𝒜 s x y : ℂ) * (u x - u y) ∂μω.measure := by
  refine setIntegral_congr_fun (hB.measurableSet K) fun y hy ↦ ?_
  have hcomm : CommonBallExists K 𝒜 x y := ⟨m, B, hB, hx, hy⟩
  rw [geodeticDist_eq_measureReal_pointJoin K 𝒜 hcomm,
    vladimirovZunigaKernel_of_commonBall K 𝒜 s hcomm]

/-- When every `y` shares a common atlas ball with `x`, `Δ^s u x = Δ_0^s u x`. -/
theorem laplaceBeltramiOp_eq_vladimirovZunigaOp_of_forall_commonBall {n : ℕ} {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} {μω : AnalyticVolumeMeasure K ω}
    (𝒜 : EqualisingAtlas K n X μω) (s : ℝ) (u : LocallyConstant X ℂ) {x : X}
    (hcomm : ∀ y : X, CommonBallExists K 𝒜 x y) :
    laplaceBeltramiOp K 𝒜 s u x = vladimirovZunigaOp K 𝒜 s u x := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [geodeticDist_eq_measureReal_pointJoin K 𝒜 (hcomm y),
    vladimirovZunigaKernel_of_commonBall K 𝒜 s (hcomm y)]

end VladimirovZunigaOperator
end Papers.arxiv_2511_20631
