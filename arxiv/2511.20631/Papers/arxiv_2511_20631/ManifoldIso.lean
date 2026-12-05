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

public import Papers.arxiv_2511_20631.Manifold

/-!
# Analytic Isomorphisms of Disjoint Polydiscs and Transport of Analytic Manifolds

This module recalls the $p$-adic analytic isomorphism and single-coordinate subdivision API from
`PaperLib.NumberTheory.LocalField.PadicManifold` and provides transport constructions along
bijections for `Section 2` (`Theorem \ref{SerreTheorem1}(2)`) and `Section 4.2` of Bradley and
Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic analytic manifold*
(`arXiv:2511.20631`, `SerreNumber.tex`, lines 242–259 and 609–649), under standard Lean axioms:

1. **Analytic isomorphisms and single-coordinate subdivision (`Theorem \ref{SerreTheorem1}(2)`):**
   `AnalyticManifoldIso`, `subdivideOneCoordinateIso`
   ($r \cdot \mathcal{O}_K^n \cong (r + q - 1) \cdot \mathcal{O}_K^n$),
   `disjointPolydisc_analyticIso_of_modEq` ($r \equiv r' \pmod{q - 1}$ for $r, r' \ge 1, n \ge 1$),
   and `not_disjointPolydisc_analyticIso_of_zero_dim` (sharpness of $n \ge 1$) are recalled from
   `PaperLib.LocalField`.
2. **Transport of $p$-adic analytic manifolds, volume forms, and Serre invariants:**
   `transportChartedSpace`, `transport_hasGroupoid`, `transportTopForm`, `transportVolumeMeasure`,
   `transportVolumeMeasure_measure_univ`, and `serreInvariant_transportVolumeMeasure` transport a
   $p$-adic analytic $n$-manifold structure, nowhere-vanishing analytic $n$-form $\omega$, and
   glued Borel volume measure $\mu_\omega$ along any bijection $e : X \simeq Y$, preserving total
   volume and the Serre invariant.

## Main declarations

* `Papers.arxiv_2511_20631.AnalyticManifoldIso`,
  `Papers.arxiv_2511_20631.subdivideOneCoordinateIso`,
  `Papers.arxiv_2511_20631.disjointPolydisc_analyticIso_of_modEq`,
  `Papers.arxiv_2511_20631.not_disjointPolydisc_analyticIso_of_zero_dim`: analytic isomorphisms of
  disjoint polydiscs modulo $q - 1$ and $0$-dimensional sharpness.
* `Papers.arxiv_2511_20631.transportChartedSpace`,
  `Papers.arxiv_2511_20631.transport_hasGroupoid`, `Papers.arxiv_2511_20631.transportTopForm`,
  `Papers.arxiv_2511_20631.transportVolumeMeasure`,
  `Papers.arxiv_2511_20631.transportVolumeMeasure_measure_univ`,
  `Papers.arxiv_2511_20631.serreInvariant_transportVolumeMeasure`: transport along bijections.
-/

public section

namespace Papers.arxiv_2511_20631

open PaperLib
open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal Manifold NNReal Pointwise Topology

/-! ### 1. Recall of `PaperLib.LocalField.AnalyticManifoldIso` and Subdivision Results -/

section AnalyticIso

/-- A $p$-adic analytic isomorphism (bi-analytic homeomorphism) between two $p$-adic analytic
$n$-manifolds `X` and `Y`. -/
noncomputable abbrev AnalyticManifoldIso := @LocalField.AnalyticManifoldIso

/-- Reflexivity of `AnalyticManifoldIso`. -/
noncomputable abbrev AnalyticManifoldIso.refl := @LocalField.AnalyticManifoldIso.refl

/-- Symmetry of `AnalyticManifoldIso`. -/
noncomputable abbrev AnalyticManifoldIso.symm := @LocalField.AnalyticManifoldIso.symm

/-- Transitivity of `AnalyticManifoldIso`. -/
noncomputable abbrev AnalyticManifoldIso.trans := @LocalField.AnalyticManifoldIso.trans

/-- Construct a $p$-adic analytic isomorphism from a homeomorphism whose chart expressions are
locally $p$-adic analytic on overlaps. -/
noncomputable abbrev AnalyticManifoldIso.ofHomeomorph :=
  @LocalField.AnalyticManifoldIso.ofHomeomorph

/-- Subdividing a single coordinate of one polydisc into `q = Nat.card 𝓀[K]` cosets gives an
explicit $p$-adic analytic isomorphism $r \cdot \mathcal{O}_K^n \cong (r + q - 1) \cdot
\mathcal{O}_K^n$ for all $r \ge 1$ and $n \ge 1$. -/
noncomputable abbrev subdivideOneCoordinateIso := @LocalField.subdivideOneCoordinateIso

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Theorem 2.1(2) (`\label{SerreTheorem1}`, analytic isomorphism direction):**
For $r, r' \ge 1$ and $n \ge 1$, whenever $r \equiv r' \pmod{q - 1}$, the disjoint polydisc
manifolds $r \cdot \mathcal{O}_K^n$ and $r' \cdot \mathcal{O}_K^n$ are $p$-adic analytically
isomorphic. -/
theorem disjointPolydisc_analyticIso_of_modEq {r r' n : ℕ}
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (hn : 1 ≤ n)
    (hmod : r ≡ r' [MOD Nat.card 𝓀[K] - 1]) :
    Nonempty (@AnalyticManifoldIso K _ _ _ _ n (DisjointPolydisc K r n)
      (DisjointPolydisc K r' n) _ _
      (disjointPolydiscChartedSpace K r n) (disjointPolydiscChartedSpace K r' n)) :=
  LocalField.disjointPolydisc_analyticIso_of_modEq K hr hr' hn hmod

/-- Sharpness of `1 ≤ n`: in dimension `0`, distinct numbers of points `r ≠ r'` yield
non-isomorphic $0$-dimensional manifolds `DisjointPolydisc K r 0` and
`DisjointPolydisc K r' 0`. -/
theorem not_disjointPolydisc_analyticIso_of_zero_dim {r r' : ℕ} (hrr' : r ≠ r') :
    IsEmpty (@AnalyticManifoldIso K _ _ _ _ 0 (DisjointPolydisc K r 0)
      (DisjointPolydisc K r' 0) _ _
      (disjointPolydiscChartedSpace K r 0) (disjointPolydiscChartedSpace K r' 0)) :=
  LocalField.not_disjointPolydisc_analyticIso_of_zero_dim K hrr'

end AnalyticIso

/-! ### 2. Transport of Analytic Manifolds, Volume Forms, and Serre Invariants -/

section TransportAnalyticManifold

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Transported topology on `Y` induced by a bijection `e : X ≃ Y` from a topological space `X`. -/
@[expose, reducible]
def transportTopologicalSpace {X Y : Type*} [TopologicalSpace X] (e : X ≃ Y) :
    TopologicalSpace Y :=
  TopologicalSpace.coinduced e ‹TopologicalSpace X›

/-- The homeomorphism `X ≃ₜ Y` equipping `Y` with `transportTopologicalSpace e`. -/
@[expose]
def transportHomeomorph {X Y : Type*} [TopologicalSpace X] (e : X ≃ Y) :
    @Homeomorph X Y _ (transportTopologicalSpace e) :=
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  { toEquiv := e
    continuous_toFun := continuous_coinduced_rng
    continuous_invFun := continuous_coinduced_dom.mpr (continuous_id.congr fun x ↦
      (e.left_inv x).symm) }

/-- Transported measurable space on `Y` induced by a bijection `e : X ≃ Y`. -/
@[expose, reducible]
def transportMeasurableSpace {X Y : Type*} [MeasurableSpace X] (e : X ≃ Y) :
    MeasurableSpace Y :=
  MeasurableSpace.map e ‹MeasurableSpace X›

/-- The measurable equivalence `X ≃ᵐ Y` equipping `Y` with `transportMeasurableSpace e`. -/
@[expose]
def transportMeasurableEquiv {X Y : Type*} [MeasurableSpace X] (e : X ≃ Y) :
    @MeasurableEquiv X Y _ (transportMeasurableSpace e) :=
  let _ : MeasurableSpace Y := transportMeasurableSpace e
  { toEquiv := e
    measurable_toFun := fun _ hs ↦ hs
    measurable_invFun := fun s hs ↦ by
      change MeasurableSet (e ⁻¹' (e.symm ⁻¹' s))
      simpa [Set.preimage_preimage] using hs }

/-- Transport a chart `c : OpenPartialHomeomorph X (Fin n → K)` along a bijection `e : X ≃ Y`. -/
@[expose]
def transportChart {n : ℕ} {X Y : Type*} [TopologicalSpace X] (e : X ≃ Y)
    (c : OpenPartialHomeomorph X (Fin n → K)) :
    @OpenPartialHomeomorph Y (Fin n → K) (transportTopologicalSpace e) _ :=
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  (transportHomeomorph e).symm.transOpenPartialHomeomorph c

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem transportChart_trans_symm {n : ℕ} {X Y : Type*} [TopologicalSpace X] (e : X ≃ Y)
    (c₁ c₂ : OpenPartialHomeomorph X (Fin n → K)) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    (transportChart K e c₁).symm ≫ₕ transportChart K e c₂ = c₁.symm ≫ₕ c₂ := by
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  ext z
  · simp [transportChart, transportHomeomorph]
  · simp [transportChart, transportHomeomorph]
  · simp [transportChart, transportHomeomorph]

/-- Transported `ChartedSpace (Fin n → K) Y` along `e : X ≃ Y`. -/
@[expose, instance_reducible]
def transportChartedSpace {n : ℕ} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → K) X] (e : X ≃ Y) :
    @ChartedSpace (Fin n → K) _ Y (transportTopologicalSpace e) :=
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  { atlas := transportChart K e '' atlas (Fin n → K) X
    chartAt y := transportChart K e (chartAt (Fin n → K) (e.symm y))
    mem_chart_source y := by
      simp [transportChart, transportHomeomorph]
    chart_mem_atlas y := ⟨chartAt (Fin n → K) (e.symm y), chart_mem_atlas _ _, rfl⟩ }

/-- Transported $p$-adic analytic structure (`HasGroupoid Y (analyticGroupoid K n)`) along
`e : X ≃ Y`. -/
theorem transport_hasGroupoid {n : ℕ} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)] (e : X ≃ Y) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    HasGroupoid Y (analyticGroupoid K n) := by
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
  refine ⟨fun {c₁' c₂'} hc₁' hc₂' ↦ ?_⟩
  rcases hc₁' with ⟨c₁, hc₁, rfl⟩
  rcases hc₂' with ⟨c₂, hc₂, rfl⟩
  rw [transportChart_trans_symm]
  exact HasGroupoid.compatible hc₁ hc₂

/-- Transport a nowhere-vanishing analytic differential $n$-form along `e : X ≃ Y`. -/
noncomputable def transportTopForm {n : ℕ} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (e : X ≃ Y) (ω : NowhereVanishingAnalyticForm K n X) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
    NowhereVanishingAnalyticForm K n Y :=
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
  let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
  let unchart : OpenPartialHomeomorph Y (Fin n → K) → OpenPartialHomeomorph X (Fin n → K) :=
    fun c' ↦ (transportHomeomorph e).transOpenPartialHomeomorph c'
  have hunchart : ∀ c : OpenPartialHomeomorph X (Fin n → K),
      unchart (transportChart K e c) = c := fun c ↦ by
    ext x
    · simp [unchart, transportChart, transportHomeomorph]
    · simp [unchart, transportChart, transportHomeomorph]
    · simp [unchart, transportChart, transportHomeomorph]
  { coeff := fun c' z ↦ ω.coeff (unchart c') z
    analyticOn_coeff := fun c' hc' ↦ by
      rcases hc' with ⟨c, hc, rfl⟩
      rw [hunchart c]
      exact ω.analyticOn_coeff c hc
    coeff_ne_zero := fun c' hc' z hz ↦ by
      rcases hc' with ⟨c, hc, rfl⟩
      rw [hunchart c]
      exact ω.coeff_ne_zero c hc z hz
    cocycle := fun c₁' hc₁' c₂' hc₂' z hz ↦ by
      rcases hc₁' with ⟨c₁, hc₁, rfl⟩
      rcases hc₂' with ⟨c₂, hc₂, rfl⟩
      have hz' : z ∈ (c₁.symm ≫ₕ c₂).source := by
        rwa [← transportChart_trans_symm K e c₁ c₂]
      rw [hunchart c₁, hunchart c₂, transportChart_trans_symm]
      exact ω.cocycle c₁ hc₁ c₂ hc₂ z hz' }

@[simp]
theorem transportTopForm_coeff_transportChart {n : ℕ} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (e : X ≃ Y) (ω : NowhereVanishingAnalyticForm K n X)
    (c : OpenPartialHomeomorph X (Fin n → K)) (z : Fin n → K) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
    LocalField.NowhereVanishingAnalyticForm.coeff (transportTopForm K e ω)
      (transportChart K e c) z = ω.coeff c z := by
  dsimp only
  unfold transportTopForm
  dsimp only
  congr 1
  ext x
  · simp [transportChart, transportHomeomorph]
  · simp [transportChart, transportHomeomorph]
  · simp [transportChart, transportHomeomorph]

/-- Transport an `AnalyticVolumeMeasure` along `e : X ≃ Y`. -/
noncomputable def transportVolumeMeasure [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (e : X ≃ Y) {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : MeasurableSpace Y := transportMeasurableSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
    AnalyticVolumeMeasure K (transportTopForm K e ω) := by
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  let _ : MeasurableSpace Y := transportMeasurableSpace e
  let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
  let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
  let em := transportMeasurableEquiv e
  let μY : Measure Y := Measure.map e μω.measure
  have huniv : μY Set.univ = μω.measure Set.univ := by
    change Measure.map em μω.measure Set.univ = μω.measure Set.univ
    rw [Measure.map_apply em.measurable MeasurableSet.univ, preimage_univ]
  have hfin : IsFiniteMeasure μY := ⟨huniv ▸ μω.isFiniteMeasure.measure_univ_lt_top⟩
  refine
    { measure := μY
      isFiniteMeasure := hfin
      measure_eq_chart_integral := fun c' hc' A hA hAsub ↦ ?_ }
  rcases hc' with ⟨c, hc, rfl⟩
  have hpre_meas : MeasurableSet (e ⁻¹' A) := em.measurable hA
  have hpre_sub : e ⁻¹' A ⊆ c.source := fun x hx ↦ by
    simpa [transportChart, transportHomeomorph] using hAsub hx
  have himg : transportChart K e c '' A = c '' (e ⁻¹' A) := by
    ext z
    simp only [mem_image, mem_preimage, transportChart, transportHomeomorph,
      Homeomorph.transOpenPartialHomeomorph_apply]
    exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨e.symm y, by simpa using hy, hz⟩,
      fun ⟨x, hx, hz⟩ ↦ ⟨e x, hx, by simpa using hz⟩⟩
  change Measure.map em μω.measure A = _
  rw [Measure.map_apply em.measurable hA]
  change μω.measure (e ⁻¹' A) = _
  rw [μω.measure_eq_chart_integral c hc (e ⁻¹' A) hpre_meas hpre_sub, himg]
  simp_rw [transportTopForm_coeff_transportChart]

theorem transportVolumeMeasure_measure_eq [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (e : X ≃ Y) {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : MeasurableSpace Y := transportMeasurableSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
    (transportVolumeMeasure K e μω).measure =
      @Measure.map X Y _ (transportMeasurableSpace e) e μω.measure := by
  unfold transportVolumeMeasure
  rfl

/-- Transporting an `AnalyticVolumeMeasure` along `e : X ≃ Y` preserves total measure. -/
@[simp]
theorem transportVolumeMeasure_measure_univ [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (e : X ≃ Y) {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : MeasurableSpace Y := transportMeasurableSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
    (transportVolumeMeasure K e μω).measure Set.univ = μω.measure Set.univ := by
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  let _ : MeasurableSpace Y := transportMeasurableSpace e
  let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
  let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
  rw [transportVolumeMeasure_measure_eq]
  change Measure.map (transportMeasurableEquiv e) μω.measure Set.univ = μω.measure Set.univ
  rw [Measure.map_apply (transportMeasurableEquiv e).measurable MeasurableSet.univ, preimage_univ]

/-- Transporting an `AnalyticVolumeMeasure` along `e : X ≃ Y` preserves real total measure. -/
@[simp]
theorem transportVolumeMeasure_measure_real_univ [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (e : X ≃ Y) {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : MeasurableSpace Y := transportMeasurableSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
    (transportVolumeMeasure K e μω).measure.real Set.univ = μω.measure.real Set.univ := by
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  let _ : MeasurableSpace Y := transportMeasurableSpace e
  let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
  let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
  simp [Measure.real, transportVolumeMeasure_measure_univ]

/-- Transporting an `AnalyticVolumeMeasure` preserves $q$-adic rationality of total volume. -/
theorem isQAdicRat_transportVolumeMeasure_univ [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (e : X ≃ Y) {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω)
    (huniv : IsQAdicRat K (μω.measure.real Set.univ)) :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : MeasurableSpace Y := transportMeasurableSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
    IsQAdicRat K ((transportVolumeMeasure K e μω).measure.real Set.univ) := by
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  let _ : MeasurableSpace Y := transportMeasurableSpace e
  let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
  let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
  simpa [transportVolumeMeasure_measure_real_univ] using huniv

/-- Transporting an `AnalyticVolumeMeasure` along `e : X ≃ Y` preserves the Serre invariant. -/
theorem serreInvariant_transportVolumeMeasure [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (e : X ≃ Y) {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω)
    (huniv : IsQAdicRat K (μω.measure.real Set.univ))
    {huniv' :
      let _ : TopologicalSpace Y := transportTopologicalSpace e
      let _ := transportMeasurableSpace e
      let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
      let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
      IsQAdicRat K ((transportVolumeMeasure K e μω).measure.real Set.univ)} :
    let _ : TopologicalSpace Y := transportTopologicalSpace e
    let _ : MeasurableSpace Y := transportMeasurableSpace e
    let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
    let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
    serreInvariant K (transportVolumeMeasure K e μω) huniv' = serreInvariant K μω huniv := by
  let _ : TopologicalSpace Y := transportTopologicalSpace e
  let _ : MeasurableSpace Y := transportMeasurableSpace e
  let _ : ChartedSpace (Fin n → K) Y := transportChartedSpace K e
  let _ : HasGroupoid Y (analyticGroupoid K n) := transport_hasGroupoid K e
  dsimp only
  obtain ⟨a, b, hab⟩ := (isQAdicRat_def K _).mp huniv
  have hab' : (transportVolumeMeasure K e μω).measure.real Set.univ =
      (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b :=
    (transportVolumeMeasure_measure_real_univ K e μω).trans hab
  rw [serreInvariant_def K μω huniv,
    serreInvariant_def K (transportVolumeMeasure K e μω) huniv',
    qRatMod_eq_of_eq K huniv' a b hab', qRatMod_eq_of_eq K huniv a b hab]

end TransportAnalyticManifold

end Papers.arxiv_2511_20631
