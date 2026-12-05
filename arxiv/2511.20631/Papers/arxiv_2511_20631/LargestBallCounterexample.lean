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

public import Papers.arxiv_2511_20631.OverlapAtlasBuilder
public import Papers.arxiv_2511_20631.PadicCharacter

/-!
# Connected-Nerve Overlapping Atlas Counterexample Without Largest-Ball Hypothesis (`hU`)

This module formalizes Counterexample 3A for `SerreNumber.tex` lines 426–438, 483–489, and 492
(`arXiv:2511.20631`) under standard Lean axioms, demonstrating that nerve connectedness alone on
an overlapping equalising atlas does not guarantee `IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer`
(`hU`) or the spectral congruence of Theorem 4.2:

* On $X = \mathrm{DisjointPolydisc}\ (\mathbb{Q}_5)\ 2\ 1$ covered by overlapping depth-$0$
  charts $U_0 = \{0\} \times \mathbb{Z}_5$ and $U_1 = (\{0\} \times \mathbb{Z}_5^\times) \cup
  (\{1\} \times \mathbb{Z}_5)$ with $|\omega| = 1$ (total volume $6/5$, Serre invariant
  $2 \in \mathbb{Z}/4\mathbb{Z}$), `NerveConnected` holds while `largestBall (0, 1) = Set.univ`
  is not an atlas ball.
* For the depth-$1$ Kozyrev wavelet $\psi$ supported on $B = \{0\} \times (1 + 5\mathbb{Z}_5)$,
  $\Delta_0^1 \psi(0, 1) = \frac{43}{20}\psi(0, 1)$ (`¬ IsQAdicRat (ℚ_[5]) (43 / 20)`), and
  $\Delta_0^{-1} \psi(0, 1) = \frac{23}{25}\psi(0, 1)$ has $5$-adic residue $3 \ne 2 \pmod{4}$.

## Main declarations

* `Papers.arxiv_2511_20631.ce3A_wavelet_apply_ne_zero`
* `Papers.arxiv_2511_20631.counterexample_overlapping_no_hU_nerveConnected`
* `Papers.arxiv_2511_20631.counterexample_overlapping_no_hU_largestBall_not_isAtlasBall`
* `Papers.arxiv_2511_20631.counterexample_overlapping_no_hU_eigenvalue_one`
* `Papers.arxiv_2511_20631.counterexample_overlapping_no_hU_eigenvalue_neg_one`
-/

public section

namespace Papers.arxiv_2511_20631

open PaperLib
open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

section OverlappingCounterexample3A

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Borel measurable space on `ℚ_[5]` used in Counterexample 3A. -/
noncomputable local instance instMeasurableSpacePadic5 : MeasurableSpace ℚ_[5] := borel ℚ_[5]

local instance instBorelSpacePadic5 : BorelSpace ℚ_[5] := ⟨rfl⟩

lemma ce3A_S_clopen : IsClopen (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) :=
  (isClopen_coordBall (ℚ_[5]) 1 0 0).diff (isClopen_coordBall (ℚ_[5]) 1 0 1)

lemma ce3A_S_sub : coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1 ⊆ coordBall (ℚ_[5]) 1 0 0 :=
  fun _ h ↦ h.1

lemma ce3A_a_sub : ∀ i : Fin 2, i ≠ 0 → (0 : Fin 1 → ℚ_[5]) ∈ coordBall (ℚ_[5]) 1 0 0 :=
  fun _ _ ↦ self_mem_coordBall (ℚ_[5]) 1 0 0

lemma ce3A_disj_S : ∀ i : Fin 2, i ≠ 0 →
    Disjoint (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) (coordBall (ℚ_[5]) 1 0 1) :=
  fun _ _ ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2

lemma ce3A_disj_a : ∀ i j : Fin 2, i ≠ 0 → j ≠ 0 → i ≠ j →
    Disjoint (coordBall (ℚ_[5]) 1 (0 : Fin 1 → ℚ_[5]) 1) (coordBall (ℚ_[5]) 1 0 1) :=
  fun i j _ _ _ ↦ by
    rcases fin2_eq_zero_or_eq_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_eq_one j with rfl | rfl <;> contradiction

lemma ce3A_cov_ball : ∀ z ∈ coordBall (ℚ_[5]) 1 0 0,
    z ∈ coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1 ∨
      ∃ i : Fin 2, i ≠ 0 ∧ z ∈ coordBall (ℚ_[5]) 1 0 1 := fun z hz ↦ by
  by_cases h1 : z ∈ coordBall (ℚ_[5]) 1 0 1
  · exact Or.inr ⟨1, by decide, h1⟩
  · exact Or.inl ⟨hz, h1⟩

lemma ce3A_hP :
    IsClopen (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) ∧
    coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1 ⊆ coordBall (ℚ_[5]) 1 0 0 ∧
    (∀ i : Fin 2, i ≠ 0 → (0 : Fin 1 → ℚ_[5]) ∈ coordBall (ℚ_[5]) 1 0 0) ∧
    (∀ i : Fin 2, i ≠ 0 →
      Disjoint (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) (coordBall (ℚ_[5]) 1 0 1)) ∧
    (∀ i j : Fin 2, i ≠ 0 → j ≠ 0 → i ≠ j →
      Disjoint (coordBall (ℚ_[5]) 1 (0 : Fin 1 → ℚ_[5]) 1) (coordBall (ℚ_[5]) 1 0 1)) ∧
    (∀ z ∈ coordBall (ℚ_[5]) 1 0 0,
      z ∈ coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1 ∨
        ∃ i : Fin 2, i ≠ 0 ∧ z ∈ coordBall (ℚ_[5]) 1 0 1) :=
  ⟨ce3A_S_clopen, ce3A_S_sub, ce3A_a_sub, ce3A_disj_S, ce3A_disj_a, ce3A_cov_ball⟩

/-- Second overlapping depth-0 chart `U₁ = ({0} × ℤ_5^\times) ∪ ({1} × ℤ_5)` in Counterexample 3A,
mapping `(0, u) ↦ u` and `(1, w) ↦ 5w` onto `ℤ_5`. -/
@[expose]
noncomputable def ce3A_chart1 :
    OpenPartialHomeomorph (DisjointPolydisc (ℚ_[5]) 2 1) (Fin 1 → ℚ_[5]) :=
  overlapPrimeChart1 5 2 (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) 0 ce3A_hP

lemma ce3A_hc₁ :
    ce3A_chart1.target = coordBall (ℚ_[5]) 1 0 0 ∧
    (∀ i : Fin 2, i ≠ 0 → ∀ v, (i, v) ∈ ce3A_chart1.source) ∧
    (∀ q ∈ ce3A_chart1.source, q.1 = 0 → ce3A_chart1 q = disjointPolydiscChart (ℚ_[5]) 2 1 0 q) ∧
    (∀ z, ce3A_chart1.symm z ∈ (disjointPolydiscChart (ℚ_[5]) 2 1 0).source →
      ce3A_chart1.symm z = (disjointPolydiscChart (ℚ_[5]) 2 1 0).symm z) :=
  overlapPrimeChart1_props 5 2 (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) 0 ce3A_hP

lemma ce3A_hcov : ∀ i : Fin 2, i ≠ 0 → ∀ v, (i, v) ∈ ce3A_chart1.source :=
  ce3A_hc₁.2.1

lemma ce3A_hfst :
    ∀ p ∈ ce3A_chart1.source, p.1 = 0 → ce3A_chart1 p = disjointPolydiscChart (ℚ_[5]) 2 1 0 p :=
  ce3A_hc₁.2.2.1

lemma ce3A_hsymm :
    ∀ z, ce3A_chart1.symm z ∈ (disjointPolydiscChart (ℚ_[5]) 2 1 0).source →
      ce3A_chart1.symm z = (disjointPolydiscChart (ℚ_[5]) 2 1 0).symm z :=
  ce3A_hc₁.2.2.2

/-- Overlapping `ChartedSpace` instance on `DisjointPolydisc (ℚ_[5]) 2 1`. -/
noncomputable local instance instChartedSpaceCE3A :
    ChartedSpace (Fin 1 → ℚ_[5]) (DisjointPolydisc (ℚ_[5]) 2 1) :=
  overlapChartedSpace (ℚ_[5]) 2 ce3A_chart1 ce3A_hc₁

local instance instHasGroupoidCE3A :
    HasGroupoid (DisjointPolydisc (ℚ_[5]) 2 1) (analyticGroupoid (ℚ_[5]) 1) :=
  overlapHasGroupoid (ℚ_[5]) 2 ce3A_chart1 ce3A_hc₁

/-- Constant unit top-form `ω` (`coeff = 1`) for Counterexample 3A. -/
@[expose]
noncomputable def ce3A_topForm :
    NowhereVanishingAnalyticForm (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) :=
  overlapConstTopForm (ℚ_[5]) 2 ce3A_chart1 ce3A_hc₁ 1 one_ne_zero

/-- Glued volume measure `μ_ω` for Counterexample 3A (`μ(U₀) = 1`, `μ({1} × ℤ_5) = 1/5`). -/
@[expose]
noncomputable def ce3A_volumeMeasure : AnalyticVolumeMeasure (ℚ_[5]) ce3A_topForm :=
  overlapPrimeVolumeMeasure 5 2 (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) 0
    ce3A_hP 1 one_ne_zero

lemma ce3A_distinct :
    (disjointPolydiscChart (ℚ_[5]) 2 1 0).source ≠ ce3A_chart1.source := fun hEq ↦ by
  have h0 : ((1 : Fin 2), (0 : Fin 1 → 𝒪[ℚ_[5]])) ∉
      (disjointPolydiscChart (ℚ_[5]) 2 1 0).source := by
    rw [disjointPolydiscChart_source]; decide
  exact h0 (hEq ▸ Or.inr (by decide))

/-- Explicit connected-nerve overlapping `EqualisingAtlas` for Counterexample 3A. -/
@[expose]
noncomputable def ce3A_equalisingAtlas :
    EqualisingAtlas (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) ce3A_volumeMeasure :=
  overlapEqualisingAtlas (ℚ_[5]) 2 ce3A_chart1 ce3A_hc₁
    ce3A_distinct 1 one_ne_zero 0 (by simp) ce3A_volumeMeasure

/-- `Fintype` instance on the index type of `ce3A_equalisingAtlas`. -/
noncomputable local instance instFintypeCE3AIndex : Fintype ce3A_equalisingAtlas.Index :=
  ce3A_equalisingAtlas.fintypeIndex

private theorem ce3A_one_not_mem_ball1 :
    (fun _ : Fin 1 ↦ (1 : ℚ_[5])) ∉ coordBall (ℚ_[5]) 1 0 1 := fun hmem ↦ by
  have h0 := (mem_coordBall_iff (ℚ_[5])).mp hmem 0
  rw [Pi.zero_apply, sub_zero, LocalField.mem_valBall_iff_normalizedAbsoluteValue_le] at h0
  simp only [AbsoluteValue.map_one, zpow_neg, zpow_one, Padic.natCard_residueField 5,
    Nat.cast_ofNat] at h0
  exact absurd (NNRat.coe_le_coe.mpr h0) (by norm_num)

theorem ce3A_ball1_subset_sphere0 :
    coordBall (ℚ_[5]) 1 (fun _ ↦ 1) 1 ⊆ coordSphere (ℚ_[5]) 1 0 0 := fun w hw ↦ by
  rw [mem_coordSphere_iff]
  refine ⟨fun j ↦ ?_, fun hw1 ↦ ce3A_one_not_mem_ball1 fun j ↦ ?_⟩
  · have h1 := coordBall_antitone (ℚ_[5]) 1 (fun _ ↦ 1) zero_le_one hw j
    have h2 : (1 : ℚ_[5]) - 0 ∈ UnitaryDoubling.valBall (ℚ_[5]) 0 := by
      rw [sub_zero, UnitaryDoubling.valBall_zero]; exact one_mem _
    simpa using UnitaryDoubling.add_mem_valBall h1 h2
  · simpa using UnitaryDoubling.add_mem_valBall (UnitaryDoubling.neg_mem_valBall (hw j)) (hw1 j)

private lemma ce3A_x_mem_chart1 :
    ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) ∈ ce3A_chart1.source :=
  Or.inl ⟨rfl, ⟨fun j ↦ by
    rw [disjointPolydiscChart_apply, Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero]
    exact one_mem _, fun hmem ↦ ce3A_one_not_mem_ball1 (by
      convert hmem using 1; ext j; rw [disjointPolydiscChart_apply]; simp)⟩⟩

/-- Nerve connectedness holds for `ce3A_equalisingAtlas`. -/
theorem counterexample_overlapping_no_hU_nerveConnected :
    NerveConnected (ℚ_[5]) ce3A_equalisingAtlas :=
  overlapPrime_nerveConnected 5 2 ce3A_chart1 ce3A_hc₁
    ce3A_distinct 1 one_ne_zero 0 (by simp) ce3A_volumeMeasure
    ⟨((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])),
      (disjointPolydiscChart_source (ℚ_[5]) 2 1 0).symm ▸ rfl, ce3A_x_mem_chart1⟩

private theorem ce3A_measureReal_d0 (A : Set (Fin 1 → ℚ_[5]))
    (hA : A ⊆ coordBall (ℚ_[5]) 1 0 0) (hAm : MeasurableSet A) :
    ce3A_volumeMeasure.measure.real ((disjointPolydiscChart (ℚ_[5]) 2 1 0).symm '' A) =
      (haarProd (ℚ_[5]) 1).real A := by
  rw [show ce3A_volumeMeasure.measure = overlapPrimeRawMeasure 5 2 1 from rfl,
    overlapPrimeMeasure_d0_real 5 2 1 hAm hA]; simp

private theorem ce3A_measureReal_univ : ce3A_volumeMeasure.measure.real Set.univ = 6 / 5 := by
  have h := overlapPrimeMeasure_univ_real 5 2 1
  simp only [map_one, NNRat.cast_one, Nat.add_one_sub_one, Nat.cast_one, Nat.cast_ofNat] at h
  change (overlapPrimeRawMeasure 5 2 1).real Set.univ = 6 / 5; linarith

/-- In Counterexample 3A, `largestBall x = Set.univ` has measure `6/5`, which is not an atlas
ball (`¬ ∃ r, IsAtlasBall ...`). -/
theorem counterexample_overlapping_no_hU_largestBall_not_isAtlasBall :
    ¬ ∃ r : ℤ, IsAtlasBall (ℚ_[5]) ce3A_equalisingAtlas
      (largestBall (ℚ_[5]) ce3A_equalisingAtlas ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]]))) r := by
  let x : DisjointPolydisc (ℚ_[5]) 2 1 := ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]]))
  have hx0 : x ∈ (ce3A_equalisingAtlas.chart (0 : Fin 2)).source := by
    change x ∈ (disjointPolydiscChart (ℚ_[5]) 2 1 0).source
    rw [disjointPolydiscChart_source]; rfl
  have huniv : largestBall (ℚ_[5]) ce3A_equalisingAtlas x = Set.univ := by
    refine Subset.antisymm (subset_univ _) fun p _ ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ce3A_equalisingAtlas.iUnion_source ▸ mem_univ p)
    rcases fin2_eq_zero_or_eq_one i with rfl | rfl
    · exact isAtlasBall_subset_largestBall (ℚ_[5]) (eqAtlas_chart_source_isAtlasBall (ℚ_[5])
        ce3A_equalisingAtlas rfl (0 : Fin 2) (disjointPolydiscChart_target (ℚ_[5]) 2 1 0)) hx0 hi
    · exact isAtlasBall_subset_largestBall (ℚ_[5]) (eqAtlas_chart_source_isAtlasBall (ℚ_[5])
        ce3A_equalisingAtlas rfl (1 : Fin 2) rfl) ce3A_x_mem_chart1 hi
  rintro ⟨r, hr⟩; rw [huniv] at hr
  obtain ⟨c, hc⟩ := hr.measureReal_eq_pow (ℚ_[5])
  rw [ce3A_measureReal_univ, Padic.natCard_residueField 5] at hc
  push_cast at hc; simp only [one_mul] at hc
  rcases le_or_gt (-c - r) 0 with hle | hgt
  · have := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 5) hle; linarith
  · have hge5 : (5 : ℝ) ≤ (5 : ℝ) ^ (-c - r) := by
      conv_lhs => rw [← zpow_one (5 : ℝ)]
      exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 5)).mpr (by omega)
    linarith

/-- Explicit Kozyrev wavelet `ψ` on `B = {0} × (1 + 5ℤ_5)` in Counterexample 3A. -/
@[expose]
noncomputable def ce3A_wavelet : LocallyConstant (DisjointPolydisc (ℚ_[5]) 2 1) ℂ :=
  manifoldKozyrevWavelet (ℚ_[5]) ce3A_equalisingAtlas
    (padicCanonicalAddChar_conductor_zero 5).1 1 (padic_uniformizer_val 5) (0 : Fin 2)
    (fun _ ↦ 1) (fun _ hz ↦ (disjointPolydiscChart_target (ℚ_[5]) 2 1 0).symm ▸
      ((mem_coordSphere_iff (ℚ_[5])).mp (ce3A_ball1_subset_sphere0 hz)).1) (fun _ ↦ 1)

/-- `IsKozyrevWavelet` witness packaging `ce3A_wavelet` around `x = (0, 1)` and
`B = {0} × (1 + 5ℤ_5)`. -/
@[expose]
noncomputable def ce3A_isKozyrevWavelet :
    IsKozyrevWavelet (ℚ_[5]) ce3A_equalisingAtlas ce3A_wavelet
      ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]]))
      ((disjointPolydiscChart (ℚ_[5]) 2 1 0).symm '' coordBall (ℚ_[5]) 1 (fun _ ↦ 1) 1) :=
  { χ := padicCanonicalAddChar 5, cond := 0, hc := (padicCanonicalAddChar_conductor_zero 5).1,
    hc_nontriv := (padicCanonicalAddChar_conductor_zero 5).2,
    ϖ := Units.mk0 (5 : ℚ_[5]) (by norm_num), hϖ := padic_uniformizer_val 5,
    chartIdx := (0 : Fin 2), center := fun _ ↦ 1, depth := 1, depth_ge := zero_le_one,
    ball_subset_target := (disjointPolydiscChart_target (ℚ_[5]) 2 1 0).symm ▸ fun _ hz ↦
      ((mem_coordSphere_iff (ℚ_[5])).mp (ce3A_ball1_subset_sphere0 hz)).1,
    freq := fun _ ↦ 1, freq_ne_zero := fun h0 ↦ one_ne_zero (congrFun h0 0),
    x_eq := by
      let d₀ := disjointPolydiscChart (ℚ_[5]) 2 1 0
      have hx0 : d₀ ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) = fun _ ↦ 1 := funext fun j ↦ by
        rw [disjointPolydiscChart_apply]; simp
      rw [← hx0]
      exact (d₀.left_inv ((disjointPolydiscChart_source (ℚ_[5]) 2 1 0).symm ▸ rfl)).symm,
    ball_eq := rfl, eq_wavelet := rfl }

/-- The Counterexample 3A Kozyrev wavelet `ce3A_wavelet` is nonzero at the center `(0, 1)`. -/
theorem ce3A_wavelet_apply_ne_zero :
    ce3A_wavelet ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) ≠ 0 :=
  ce3A_isKozyrevWavelet.apply_center_ne_zero (ℚ_[5])

private theorem ce3A_chart_x (i : Fin 2) :
    ce3A_equalisingAtlas.chart i ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) = fun _ ↦ 1 := by
  change (![disjointPolydiscChart (ℚ_[5]) 2 1 0, ce3A_chart1] i)
      ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) = fun _ ↦ 1
  rcases fin2_eq_zero_or_eq_one i with rfl | rfl
  · ext j; rw [Matrix.cons_val_zero, disjointPolydiscChart_apply]; simp
  · change ce3A_chart1 ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) = fun _ ↦ 1
    rw [ce3A_hfst _ ce3A_x_mem_chart1 rfl]; ext j; rw [disjointPolydiscChart_apply]; simp

private theorem ce3A_d0_mem_of_chart_mem {i : Fin 2} {b : Fin 1 → ℚ_[5]} {m' : ℤ}
    {u : Fin 1 → ℚ_[5]} (hu0 : u ∈ coordBall (ℚ_[5]) 1 0 0) (hub : u ∈ coordBall (ℚ_[5]) 1 b m')
    (hsrc : (disjointPolydiscChart (ℚ_[5]) 2 1 0).symm u ∈ (ce3A_equalisingAtlas.chart i).source) :
    (disjointPolydiscChart (ℚ_[5]) 2 1 0).symm u ∈
      (ce3A_equalisingAtlas.chart i).symm '' coordBall (ℚ_[5]) 1 b m' := by
  refine ⟨u, hub, ?_⟩
  have hinv := (ce3A_equalisingAtlas.chart i).left_inv hsrc
  rcases fin2_eq_zero_or_eq_one i with rfl | rfl
  · change (disjointPolydiscChart (ℚ_[5]) 2 1 0).symm
      (disjointPolydiscChart (ℚ_[5]) 2 1 0 _) = _ at hinv
    rwa [(disjointPolydiscChart (ℚ_[5]) 2 1 0).right_inv
      ((disjointPolydiscChart_target (ℚ_[5]) 2 1 0).symm ▸ hu0)] at hinv
  · change ce3A_chart1.symm (ce3A_chart1 _) = _ at hinv
    rwa [ce3A_hfst _ hsrc (disjointPolydiscChart_symm_fst (ℚ_[5]) 2 1 0 u),
      (disjointPolydiscChart (ℚ_[5]) 2 1 0).right_inv
        ((disjointPolydiscChart_target (ℚ_[5]) 2 1 0).symm ▸ hu0)] at hinv

private theorem ce3A_op_eq_formula (s : ℝ) :
    vladimirovZunigaOp (ℚ_[5]) ce3A_equalisingAtlas s ce3A_wavelet
        ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) =
      (((1 / 5 : ℝ) ^ (1 - s) + (3 / 5 : ℝ) * (4 / 5 : ℝ) ^ (-s) + 1 / 5 + 1 / 5 : ℝ) : ℂ) *
        ce3A_wavelet ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) := by
  classical
  let 𝒜 := ce3A_equalisingAtlas
  let d₀ := disjointPolydiscChart (ℚ_[5]) 2 1 0
  let x : DisjointPolydisc (ℚ_[5]) 2 1 := ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]]))
  let ψ := ce3A_wavelet
  let hψ := ce3A_isKozyrevWavelet
  let a₁ : Fin 1 → ℚ_[5] := fun _ ↦ 1
  let B : Set (DisjointPolydisc (ℚ_[5]) 2 1) := d₀.symm '' coordBall (ℚ_[5]) 1 a₁ 1
  let subB : Set (DisjointPolydisc (ℚ_[5]) 2 1) := d₀.symm '' coordBall (ℚ_[5]) 1 a₁ 2
  let S₀' : Set (DisjointPolydisc (ℚ_[5]) 2 1) :=
    d₀.symm '' (coordSphere (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 a₁ 1)
  let S₀'' : Set (DisjointPolydisc (ℚ_[5]) 2 1) := d₀.symm '' coordBall (ℚ_[5]) 1 0 1
  let S₁ : Set (DisjointPolydisc (ℚ_[5]) 2 1) := (disjointPolydiscChart (ℚ_[5]) 2 1 1).source
  have ha_sub0 : ∀ {z : Fin 1 → ℚ_[5]}, z ∈ coordBall (ℚ_[5]) 1 a₁ 1 →
      z ∈ coordBall (ℚ_[5]) 1 0 0 :=
    fun h ↦ ((mem_coordSphere_iff (ℚ_[5])).mp (ce3A_ball1_subset_sphere0 h)).1
  have hs_eq : coordSphere (ℚ_[5]) 1 0 0 = coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1 :=
    Set.ext fun _ ↦ mem_coordSphere_iff (ℚ_[5])
  have hT0 : (𝒜.chart (0 : Fin 2)).target = coordBall (ℚ_[5]) 1 0 0 :=
    disjointPolydiscChart_target (ℚ_[5]) 2 1 0
  have hU0_ball := eqAtlas_chart_source_isAtlasBall (ℚ_[5]) 𝒜 rfl (0 : Fin 2) hT0
  have hU1_ball := eqAtlas_chart_source_isAtlasBall (ℚ_[5]) 𝒜 rfl (1 : Fin 2) rfl
  have hsubB_ball : IsAtlasBall (ℚ_[5]) 𝒜 subB 2 := ⟨by change (0 : ℤ) ≤ 2; omega, (0 : Fin 2),
    a₁, hT0.symm ▸ fun _ hz ↦ ha_sub0 (coordBall_antitone (ℚ_[5]) 1 a₁ (by omega) hz), rfl⟩
  have hS₀''_ball : IsAtlasBall (ℚ_[5]) 𝒜 S₀'' 1 := ⟨by change (0 : ℤ) ≤ 1; omega, (0 : Fin 2),
    0, hT0.symm ▸ coordBall_antitone (ℚ_[5]) 1 0 zero_le_one, rfl⟩
  have hB_meas : MeasurableSet B := hψ.isAtlasBall.measurableSet (ℚ_[5])
  have hsubB_meas : MeasurableSet subB := hsubB_ball.measurableSet (ℚ_[5])
  have hsubB_sub : subB ⊆ B := image_mono (coordBall_antitone (ℚ_[5]) 1 a₁ (by omega))
  have hS₀''_meas : MeasurableSet S₀'' := hS₀''_ball.measurableSet (ℚ_[5])
  have hS₀'_eq : S₀' = (d₀.source \ S₀'') \ B := by
    rw [dChart_source_image]; ext p
    simp only [S₀', S₀'', B, Set.mem_sdiff, mem_image, mem_coordSphere_iff]
    refine ⟨fun ⟨z, ⟨⟨hz0, hz1⟩, hza⟩, hzp⟩ ↦ ⟨⟨⟨z, hz0, hzp⟩, fun ⟨w, hw1, heq⟩ ↦
        hz1 ((dChart_symm_mem_image_iff (coordBall_antitone (ℚ_[5]) 1 0 zero_le_one) hz0).mp
          ⟨w, hw1, heq.trans hzp.symm⟩)⟩, fun ⟨w, hwa, heq⟩ ↦
        hza ((dChart_symm_mem_image_iff (fun _ h ↦ ha_sub0 h) hz0).mp
          ⟨w, hwa, heq.trans hzp.symm⟩)⟩,
      fun ⟨⟨⟨z, hz0, hzp⟩, hnot1⟩, hnota⟩ ↦
        ⟨z, ⟨⟨hz0, fun hz1 ↦ hnot1 ⟨z, hz1, hzp⟩⟩, fun hza ↦ hnota ⟨z, hza, hzp⟩⟩, hzp⟩⟩
  have hS₀'_meas : MeasurableSet S₀' :=
    hS₀'_eq ▸ ((hU0_ball.measurableSet (ℚ_[5])).diff hS₀''_meas).diff hB_meas
  have hS₁_meas : MeasurableSet S₁ := by
    change MeasurableSet (disjointPolydiscChart (ℚ_[5]) 2 1 1).source
    rw [disjointPolydiscChart_source]
    exact (MeasurableSet.singleton (1 : Fin 2)).preimage measurable_fst
  have hB_vol : ce3A_volumeMeasure.measure.real B = 1 / 5 := by
    rw [ce3A_measureReal_d0 _ (fun _ hz ↦ ha_sub0 hz) (measurableSet_coordBall (ℚ_[5]) 1 a₁ 1),
      haarProd_real_coordBall, Padic.natCard_residueField 5]; norm_num
  have hsubB_vol : ce3A_volumeMeasure.measure.real subB = 1 / 25 := by
    rw [ce3A_measureReal_d0 _ (fun _ hz ↦ ha_sub0 (coordBall_antitone (ℚ_[5]) 1 a₁ (by omega) hz))
      (measurableSet_coordBall (ℚ_[5]) 1 a₁ 2), haarProd_real_coordBall,
      Padic.natCard_residueField 5]; norm_num
  have hU₀₁_vol : ce3A_volumeMeasure.measure.real (d₀.symm '' coordSphere (ℚ_[5]) 1 0 0) =
    4 / 5 := by
    rw [ce3A_measureReal_d0 _ (fun _ hz ↦ ((mem_coordSphere_iff (ℚ_[5])).mp hz).1)
        (hs_eq ▸ (measurableSet_coordBall (ℚ_[5]) 1 0 0).diff
          (measurableSet_coordBall (ℚ_[5]) 1 0 1)),
      haarProd_real_coordSphere, Padic.natCard_residueField 5]; norm_num
  have hS₀'_vol : ce3A_volumeMeasure.measure.real S₀' = 3 / 5 := by
    have hne1 : haarProd (ℚ_[5]) 1 (coordBall (ℚ_[5]) 1 a₁ 1) ≠ ⊤ := ne_top_of_le_ne_top
      ENNReal.one_ne_top (by rw [← haarProd_coordBall_zero_zero (ℚ_[5]) 1]
                             exact measure_mono fun _ hz ↦ ha_sub0 hz)
    rw [ce3A_measureReal_d0 (coordSphere (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 a₁ 1)
        (fun _ hz ↦ ((mem_coordSphere_iff (ℚ_[5])).mp hz.1).1)
        ((hs_eq ▸ (measurableSet_coordBall (ℚ_[5]) 1 0 0).diff
          (measurableSet_coordBall (ℚ_[5]) 1 0 1)).diff (measurableSet_coordBall (ℚ_[5]) 1 a₁ 1)),
      Measure.real, measure_sdiff ce3A_ball1_subset_sphere0
        (measurableSet_coordBall (ℚ_[5]) 1 a₁ 1).nullMeasurableSet hne1,
      ENNReal.toReal_sub_of_le (measure_mono ce3A_ball1_subset_sphere0)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [← haarProd_coordBall_zero_zero (ℚ_[5]) 1]
          exact measure_mono fun _ hz ↦ ((mem_coordSphere_iff (ℚ_[5])).mp hz).1))]
    change (haarProd (ℚ_[5]) 1).real (coordSphere (ℚ_[5]) 1 0 0) -
      (haarProd (ℚ_[5]) 1).real (coordBall (ℚ_[5]) 1 a₁ 1) = 3 / 5
    rw [haarProd_real_coordSphere, haarProd_real_coordBall, Padic.natCard_residueField 5]; norm_num
  have hS₀''_vol : ce3A_volumeMeasure.measure.real S₀'' = 1 / 5 := by
    rw [ce3A_measureReal_d0 _ (coordBall_antitone (ℚ_[5]) 1 0 zero_le_one)
      (measurableSet_coordBall (ℚ_[5]) 1 0 1), haarProd_real_coordBall,
      Padic.natCard_residueField 5]; norm_num
  have hU₀_vol : ce3A_volumeMeasure.measure.real d₀.source = 1 := by
    rw [dChart_source_image, ce3A_measureReal_d0 _ Subset.rfl
      (measurableSet_coordBall (ℚ_[5]) 1 0 0), haarProd_real_coordBall]; norm_num
  have : IsFiniteMeasure ce3A_volumeMeasure.measure := ce3A_volumeMeasure.isFiniteMeasure
  have hS₁_vol : ce3A_volumeMeasure.measure.real S₁ = 1 / 5 := by
    have hdisj : Disjoint d₀.source S₁ := Set.disjoint_left.mpr fun p h0 h1 ↦ by
      dsimp only [d₀, S₁] at h0 h1; rw [disjointPolydiscChart_source] at h0 h1
      exact absurd (h0.symm.trans h1) (by decide)
    have hsplit : (Set.univ : Set (DisjointPolydisc (ℚ_[5]) 2 1)) = d₀.source ∪ S₁ := by
      ext ⟨i, v⟩; dsimp only [d₀, S₁]
      simp only [mem_univ, mem_union, disjointPolydiscChart_source, mem_ofPred_eq, true_iff]
      rcases fin2_eq_zero_or_eq_one i with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hsum : ce3A_volumeMeasure.measure.real (d₀.source ∪ S₁) =
        ce3A_volumeMeasure.measure.real d₀.source + ce3A_volumeMeasure.measure.real S₁ := by
      rw [Measure.real, measure_union hdisj hS₁_meas, ENNReal.toReal_add
        (measure_ne_top ce3A_volumeMeasure.measure _) (measure_ne_top ce3A_volumeMeasure.measure _)]
      rfl
    rw [← hsplit, ce3A_measureReal_univ, hU₀_vol] at hsum; linarith
  have hU₁_vol : ce3A_volumeMeasure.measure.real ce3A_chart1.source = 1 := by
    have h := overlapPrimeMeasure_chart1_real 5 2
      (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) 0 ce3A_hP 1 one_ne_zero
    have hsphere : (haarProd (ℚ_[5]) 1).real (coordBall (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 0 1) =
        4 / 5 := by rw [← hs_eq, haarProd_real_coordSphere, Padic.natCard_residueField 5]; norm_num
    rw [hsphere] at h
    change (overlapPrimeRawMeasure 5 2 1).real ce3A_chart1.source = 1
    simp only [map_one, NNRat.cast_one, Nat.add_one_sub_one, Nat.cast_one, Nat.cast_ofNat] at h
    dsimp only [ce3A_chart1]; rw [h]; norm_num
  have hsubB_eq : EqOn ψ (fun _ ↦ ψ x) subB := by
    rintro y ⟨w, hw, rfl⟩
    have hsub_val (u : Fin 1 → ℚ_[5]) (hu : u ∈ coordBall (ℚ_[5]) 1 a₁ 1) : ψ (d₀.symm u) =
        kozyrevWaveletFn (ℚ_[5]) 1 (padicCanonicalAddChar 5) 0 1
          (Units.mk0 (5 : ℚ_[5]) (by norm_num)) a₁ (fun _ ↦ 1) u := by
      change manifoldKozyrevWaveletFn (ℚ_[5]) 𝒜 (padicCanonicalAddChar 5) 0 1
        (Units.mk0 (5 : ℚ_[5]) (by norm_num)) (0 : Fin 2) a₁ (fun _ ↦ 1) (d₀.symm u) = _
      have hch0 : 𝒜.chart (0 : Fin 2) = d₀ := rfl
      have hub : d₀.symm u ∈ (𝒜.chart (0 : Fin 2)).symm '' coordBall (ℚ_[5]) 1 a₁ 1 :=
        hch0.symm ▸ ⟨u, hu, rfl⟩
      exact (manifoldKozyrevWaveletFn_apply_of_mem (ℚ_[5]) 𝒜 _ _ _ _ (0 : Fin 2) a₁ _
        hub).trans (by rw [hch0, d₀.right_inv (hT0.symm ▸ ha_sub0 hu)])
    have hϖ5 : TauCeti.normalizedValuation (ℚ_[5]) (Units.mk0 (5 : ℚ_[5]) (by norm_num)) =
        .ofAdd 1 := padic_uniformizer_val 5
    dsimp only
    rw [hsub_val w (coordBall_antitone (ℚ_[5]) 1 a₁ (by omega : (1 : ℤ) ≤ 2) hw),
      show x = d₀.symm a₁ from hψ.x_eq, hsub_val a₁ (self_mem_coordBall (ℚ_[5]) 1 a₁ 1),
      kozyrevWaveletFn_apply_of_mem_subball (ℚ_[5]) (padicCanonicalAddChar_conductor_zero 5).1 1
        hϖ5 a₁ _ 0 (by rwa [subballCenter_zero] : w ∈ coordBall (ℚ_[5]) 1
          (subballCenter (ℚ_[5]) 1 a₁ 1 (Units.mk0 (5 : ℚ_[5]) (by norm_num)) 0) (1 + 1)),
      kozyrevWaveletFn_apply_of_mem_subball (ℚ_[5]) (padicCanonicalAddChar_conductor_zero 5).1 1
        hϖ5 a₁ _ 0 (x := a₁)
        (by rw [subballCenter_zero]; exact self_mem_coordBall (ℚ_[5]) 1 a₁ 2)]
  have hx_src0 : x ∈ d₀.source := by dsimp only [d₀, x]; rw [disjointPolydiscChart_source]; rfl
  have hchart_sph : ∀ (i : 𝒜.Index) (w : Fin 1 → ℚ_[5]), w ∈ coordSphere (ℚ_[5]) 1 0 0 →
      𝒜.chart i (d₀.symm w) = w := fun i w hw ↦ by
    have hw_mem := (mem_coordSphere_iff (ℚ_[5])).mp hw
    rcases fin2_eq_zero_or_eq_one i with rfl | rfl
    · exact d₀.right_inv (hT0.symm ▸ hw_mem.1)
    · have hsrc : d₀.symm w ∈ ce3A_chart1.source :=
      Or.inl ⟨disjointPolydiscChart_symm_fst _ 2 1 0 w,
        by rwa [d₀.right_inv (hT0.symm ▸ hw_mem.1)]⟩
      change ce3A_chart1 (d₀.symm w) = w
      rw [ce3A_hfst _ hsrc (disjointPolydiscChart_symm_fst (ℚ_[5]) 2 1 0 w),
        d₀.right_inv (hT0.symm ▸ hw_mem.1)]
  have hinter_eq : (𝒜.chart (0 : Fin 2)).source ∩ (𝒜.chart (1 : Fin 2)).source =
      d₀.symm '' coordSphere (ℚ_[5]) 1 0 0 := by
    ext p; simp only [mem_inter_iff, mem_image]
    refine ⟨fun ⟨hp0, hp1⟩ ↦ ?_, fun ⟨w, hw, hpw⟩ ↦ ?_⟩
    · rcases hp1 with ⟨_, hsph⟩ | hp1n
      · exact ⟨d₀ p, (mem_coordSphere_iff (ℚ_[5])).mpr hsph, d₀.left_inv hp0⟩
      · change p ∈ d₀.source at hp0; rw [disjointPolydiscChart_source] at hp0; exact absurd hp0 hp1n
    · rw [← hpw]; have hw_mem := (mem_coordSphere_iff (ℚ_[5])).mp hw
      exact ⟨d₀.map_target (hT0.symm ▸ hw_mem.1), Or.inl ⟨disjointPolydiscChart_symm_fst _ 2 1 0 w,
        by rw [d₀.right_inv (hT0.symm ▸ hw_mem.1)]; exact hw_mem⟩⟩
  have hB_sdiff_join : ∀ y ∈ B \ subB, CommonBallExists (ℚ_[5]) 𝒜 x y ∧
    pointJoin (ℚ_[5]) 𝒜 x y = B := by
    rintro y ⟨⟨w, hw1, rfl⟩, hy_not⟩
    refine ⟨⟨1, B, hψ.isAtlasBall, hψ.mem_ball, ⟨w, hw1, rfl⟩⟩, Subset.antisymm
      (fun p hp ↦ (mem_pointJoin_iff (ℚ_[5]) 𝒜 x _ p).mp hp B 1 hψ.isAtlasBall hψ.mem_ball
        ⟨w, hw1, rfl⟩) (fun p ⟨u, hu1, hp_eq⟩ ↦ hp_eq ▸ ?_)⟩
    rw [mem_pointJoin_iff]; rintro B' m' ⟨_hm', i, b, hsub, rfl⟩ hxB' hyB'
    have hm'_le : m' ≤ 1 := not_lt.mp fun hm'_gt ↦ hy_not ⟨w, fun j ↦ by
      rw [Fin.eq_zero j]
      have hd := LocalField.valBall_antitone (K := ℚ_[5]) (by omega : (2 : ℤ) ≤ m')
        (eqAtlas_diff_mem_of_ball (ℚ_[5]) 𝒜 i b m' hxB' hyB' hsub 0)
      rw [ce3A_chart_x i, hchart_sph i w (ce3A_ball1_subset_sphere0 hw1)] at hd
      simpa using UnitaryDoubling.neg_mem_valBall hd, rfl⟩
    have hsub_u := eqAtlas_coordBall_subset_of_mem (ℚ_[5]) 𝒜 i b hsub hxB' hm'_le
    rw [ce3A_chart_x i] at hsub_u
    exact ce3A_d0_mem_of_chart_mem (ha_sub0 hu1) (hsub_u hu1) <| by
      rcases fin2_eq_zero_or_eq_one i with rfl | rfl
      · change d₀.symm u ∈ d₀.source
        rw [disjointPolydiscChart_source]; exact disjointPolydiscChart_symm_fst (ℚ_[5]) 2 1 0 u
      · exact Or.inl ⟨disjointPolydiscChart_symm_fst (ℚ_[5]) 2 1 0 u, by
          rw [d₀.right_inv (hT0.symm ▸ ha_sub0 hu1)]
          exact (mem_coordSphere_iff (ℚ_[5])).mp (ce3A_ball1_subset_sphere0 hu1)⟩
  have hS₀'_join : ∀ y ∈ S₀', CommonBallExists (ℚ_[5]) 𝒜 x y ∧
      pointJoin (ℚ_[5]) 𝒜 x y = d₀.symm '' coordSphere (ℚ_[5]) 1 0 0 := by
    rintro y ⟨w, ⟨hw_sph, hw_not1⟩, rfl⟩
    have hw_mem := (mem_coordSphere_iff (ℚ_[5])).mp hw_sph
    have hsame : ∀ k : 𝒜.Index, ∀ q ∈ (𝒜.chart (0 : Fin 2)).source ∩
        (𝒜.chart (1 : Fin 2)).source, 𝒜.chart k q = 𝒜.chart (0 : Fin 2) q := fun k q hq ↦ by
      rcases fin2_eq_zero_or_eq_one k with rfl | rfl
      · rfl
      · have hq0 := hq.1; change q ∈ d₀.source at hq0; rw [disjointPolydiscChart_source] at hq0
        exact ce3A_hfst q hq.2 hq0
    have hfar : 𝒜.chart (0 : Fin 2) x 0 - 𝒜.chart (0 : Fin 2) (d₀.symm w) 0 ∉
        UnitaryDoubling.valBall (ℚ_[5]) 1 := fun hd ↦ hw_not1 fun j ↦ by
      rw [Fin.eq_zero j]; change 𝒜.chart (0 : Fin 2) x 0 - d₀ (d₀.symm w) 0 ∈ _ at hd
      rw [ce3A_chart_x 0, d₀.right_inv (hT0.symm ▸ hw_mem.1)] at hd
      simpa using UnitaryDoubling.neg_mem_valBall hd
    simpa only [hinter_eq] using eqAtlas_pointJoin_eq_inter (ℚ_[5]) 𝒜 rfl (0 : Fin 2) (1 : Fin 2)
      hU0_ball hU1_ball hT0 fin2_eq_zero_or_eq_one hsame hx_src0 ce3A_x_mem_chart1
      (d₀.map_target (hT0.symm ▸ hw_mem.1)) (Or.inl ⟨disjointPolydiscChart_symm_fst _ 2 1 0 w,
        by rw [d₀.right_inv (hT0.symm ▸ hw_mem.1)]; exact hw_mem⟩) hfar
  have hS₀''_join : ∀ y ∈ S₀'', CommonBallExists (ℚ_[5]) 𝒜 x y ∧
      pointJoin (ℚ_[5]) 𝒜 x y = d₀.source := by
    rintro y ⟨w, hw1, rfl⟩
    have hw0 := coordBall_antitone (ℚ_[5]) 1 0 zero_le_one hw1
    refine eqAtlas_pointJoin_eq_source (ℚ_[5]) 𝒜 rfl (0 : Fin 2) hU0_ball hT0 hx_src0
      (d₀.map_target (hT0.symm ▸ hw0)) (fun k hk ↦ ?_) (fun hd ↦ ce3A_one_not_mem_ball1 fun j ↦ by
        rw [Fin.eq_zero j]; change 𝒜.chart (0 : Fin 2) x 0 - d₀ (d₀.symm w) 0 ∈ _ at hd
        rw [ce3A_chart_x 0, d₀.right_inv (hT0.symm ▸ hw0)] at hd
        simpa using UnitaryDoubling.add_mem_valBall hd (hw1 0))
    rcases fin2_eq_zero_or_eq_one k with rfl | rfl
    · exact absurd rfl hk
    · refine Or.inr fun hy1 ↦ ?_
      rcases hy1 with ⟨_, hsph⟩ | h1n
      · rw [d₀.right_inv (hT0.symm ▸ hw0)] at hsph; exact hsph.2 hw1
      · exact absurd (disjointPolydiscChart_symm_fst (ℚ_[5]) 2 1 0 w) h1n
  have hS₁_join : ∀ y ∈ S₁, CommonBallExists (ℚ_[5]) 𝒜 x y ∧
      pointJoin (ℚ_[5]) 𝒜 x y = ce3A_chart1.source := by
    intro y hy
    have hyn0 : y.1 ≠ 0 := by
      have h : y.1 = 1 := by dsimp only [S₁] at hy; rwa [disjointPolydiscChart_source] at hy
      rw [h]; decide
    have hy_mem1 : ce3A_chart1 y ∈ coordBall (ℚ_[5]) 1 0 1 := by
      change (if y.1 = 0 then _ else fun j ↦ (0 : Fin 1 → ℚ_[5]) j + 5 * (y.2 j : ℚ_[5])) ∈ _
      simp only [hyn0, ↓reduceIte]
      exact padic_mul_prime_mem 5 0 fun j ↦ by
        rw [Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero]; exact (y.2 j).2
    refine eqAtlas_pointJoin_eq_source (ℚ_[5]) 𝒜 rfl (1 : Fin 2) hU1_ball rfl ce3A_x_mem_chart1
      (Or.inr hyn0) (fun k hk ↦ ?_) (fun hd ↦ ce3A_one_not_mem_ball1 fun j ↦ by
        rw [Fin.eq_zero j]; change 𝒜.chart (1 : Fin 2) x 0 - ce3A_chart1 y 0 ∈ _ at hd
        rw [ce3A_chart_x 1] at hd; simpa using UnitaryDoubling.add_mem_valBall hd (hy_mem1 0))
    rcases fin2_eq_zero_or_eq_one k with rfl | rfl
    · exact Or.inr fun hy0 ↦ by
        change y ∈ d₀.source at hy0; rw [disjointPolydiscChart_source] at hy0
        exact hyn0 hy0
    · exact absurd rfl hk
  let g : DisjointPolydisc (ℚ_[5]) 2 1 → ℂ :=
    fun y ↦ (vladimirovZunigaKernel (ℚ_[5]) 𝒜 s x y : ℂ) * (ψ x - ψ y)
  have hψ_zero_notB : ∀ {y : DisjointPolydisc (ℚ_[5]) 2 1}, y ∉ B → ψ y = 0 := fun hnot ↦ by
    by_contra hne; exact hnot (hψ.support_subset (ℚ_[5]) hne)
  have hg_subB : EqOn g (fun _ ↦ 0) subB := fun y hy ↦ by simp [g, hsubB_eq hy]
  have hg_B_sdiff : EqOn g (fun y ↦ (((1 / 5 : ℝ) ^ (-s) : ℝ) : ℂ) * (ψ x - ψ y)) (B \ subB) :=
    fun y hy ↦ by
      obtain ⟨hcomm, hjoin⟩ := hB_sdiff_join y hy; dsimp only [g]
      rw [vladimirovZunigaKernel_of_commonBall (ℚ_[5]) 𝒜 s hcomm, hjoin, hB_vol]
  have hg_S₀' : EqOn g (fun _ ↦ (((4 / 5 : ℝ) ^ (-s) : ℝ) : ℂ) * ψ x) S₀' := fun y hy ↦ by
    obtain ⟨hcomm, hjoin⟩ := hS₀'_join y hy; rcases hy with ⟨w, ⟨hw_sph, hnot⟩, rfl⟩
    dsimp only [g]
    rw [vladimirovZunigaKernel_of_commonBall (ℚ_[5]) 𝒜 s hcomm, hjoin, hU₀₁_vol,
      hψ_zero_notB (fun hmem ↦ hnot ((dChart_symm_mem_image_iff (fun _ h ↦ ha_sub0 h)
        ((mem_coordSphere_iff (ℚ_[5])).mp hw_sph).1).mp hmem)), sub_zero]
  have hg_S₀'' : EqOn g (fun _ ↦ ψ x) S₀'' := fun y hy ↦ by
    obtain ⟨hcomm, hjoin⟩ := hS₀''_join y hy; rcases hy with ⟨w, hw, rfl⟩
    have hyB : d₀.symm w ∉ B := fun hmem ↦ ((mem_coordSphere_iff (ℚ_[5])).mp
      (ce3A_ball1_subset_sphere0 ((dChart_symm_mem_image_iff (fun _ h ↦ ha_sub0 h)
        (coordBall_antitone (ℚ_[5]) 1 0 zero_le_one hw)).mp hmem))).2 hw
    dsimp only [g]
    rw [vladimirovZunigaKernel_of_commonBall (ℚ_[5]) 𝒜 s hcomm, hjoin, hU₀_vol, Real.one_rpow,
      Complex.ofReal_one, one_mul, hψ_zero_notB hyB, sub_zero]
  have hg_S₁ : EqOn g (fun _ ↦ ψ x) S₁ := fun y hy ↦ by
    obtain ⟨hcomm, hjoin⟩ := hS₁_join y hy
    have hyB : y ∉ B := fun ⟨w, _, hwy⟩ ↦ by
      have h0 : y.1 = 0 := hwy ▸ disjointPolydiscChart_symm_fst (ℚ_[5]) 2 1 0 w
      have h1 : y.1 = 1 := by dsimp only [S₁] at hy; rwa [disjointPolydiscChart_source] at hy
      exact absurd (h0.symm.trans h1) (by decide)
    dsimp only [g]
    rw [vladimirovZunigaKernel_of_commonBall (ℚ_[5]) 𝒜 s hcomm, hjoin, hU₁_vol, Real.one_rpow,
      Complex.ofReal_one, one_mul, hψ_zero_notB hyB, sub_zero]
  have hint_c : ∀ {t : Set (DisjointPolydisc (ℚ_[5]) 2 1)} {c : ℂ}, MeasurableSet t →
      EqOn g (fun _ ↦ c) t → IntegrableOn g t ce3A_volumeMeasure.measure := fun hs heq ↦
    (integrableOn_const (hs := measure_ne_top ce3A_volumeMeasure.measure _)).congr_fun heq.symm hs
  have hint_ψ : Integrable ψ ce3A_volumeMeasure.measure :=
    ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_B_sdiff : IntegrableOn g (B \ subB) ce3A_volumeMeasure.measure :=
    (((integrable_const _).sub hint_ψ).const_mul _).integrableOn.congr_fun
      hg_B_sdiff.symm (hB_meas.diff hsubB_meas)
  have hpart_B : ∫ y in B, g y ∂ce3A_volumeMeasure.measure =
      (((1 / 5 : ℝ) ^ (1 - s) : ℝ) : ℂ) * ψ x := by
    have hsplit : B = (B \ subB) ∪ subB := (sdiff_union_of_subset hsubB_sub).symm
    rw [hsplit, setIntegral_union disjoint_sdiff_self_left hsubB_meas hint_B_sdiff
        (hint_c hsubB_meas hg_subB), setIntegral_congr_fun (hB_meas.diff hsubB_meas) hg_B_sdiff,
      setIntegral_congr_fun hsubB_meas hg_subB, setIntegral_const, smul_zero, add_zero,
      integral_const_mul]
    have hψ_split : (∫ y in B \ subB, ψ y ∂ce3A_volumeMeasure.measure) +
        (∫ y in subB, ψ y ∂ce3A_volumeMeasure.measure) = 0 := by
      rw [← setIntegral_union disjoint_sdiff_self_left hsubB_meas hint_ψ.integrableOn
        hint_ψ.integrableOn, ← hsplit, setIntegral_eq_integral_of_forall_compl_eq_zero
        fun _ hy ↦ hψ_zero_notB hy, hψ.integral_eq_zero (ℚ_[5])]
    have hψ_sub : ∫ y in subB, ψ y ∂ce3A_volumeMeasure.measure =
        ((ce3A_volumeMeasure.measure.real subB : ℝ) : ℂ) * ψ x := by
      rw [setIntegral_congr_fun hsubB_meas hsubB_eq, setIntegral_const, Complex.real_smul]
    have hψ_diff : ∫ y in B \ subB, ψ y ∂ce3A_volumeMeasure.measure =
        -((ce3A_volumeMeasure.measure.real subB : ℝ) : ℂ) * ψ x := by
      linear_combination hψ_split - hψ_sub
    have hdiff_vol : ce3A_volumeMeasure.measure.real (B \ subB) = 1 / 5 - 1 / 25 := by
      rw [Measure.real, measure_sdiff hsubB_sub hsubB_meas.nullMeasurableSet
          (measure_ne_top ce3A_volumeMeasure.measure _),
        ENNReal.toReal_sub_of_le (measure_mono hsubB_sub)
          (measure_ne_top ce3A_volumeMeasure.measure _)]
      change ce3A_volumeMeasure.measure.real B - ce3A_volumeMeasure.measure.real subB = _
      rw [hB_vol, hsubB_vol]
    rw [integral_sub (integrableOn_const (hs := measure_ne_top ce3A_volumeMeasure.measure _))
        hint_ψ.integrableOn, setIntegral_const, Complex.real_smul, hdiff_vol, hψ_diff, hsubB_vol]
    have hring : ((1 / 5 - 1 / 25 : ℝ) : ℂ) * ψ x - -((1 / 25 : ℝ) : ℂ) * ψ x =
        ((1 / 5 : ℝ) : ℂ) * ψ x := by push_cast; ring
    rw [hring, ← mul_assoc]; congr 1; norm_cast
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 5), Real.rpow_one, mul_comm]
  have hpart_S₀' : ∫ y in S₀', g y ∂ce3A_volumeMeasure.measure =
      (((3 / 5 : ℝ) * (4 / 5 : ℝ) ^ (-s) : ℝ) : ℂ) * ψ x := by
    rw [setIntegral_congr_fun hS₀'_meas hg_S₀', setIntegral_const, Complex.real_smul, hS₀'_vol,
      ← mul_assoc]; push_cast; ring
  have hdisj_BS₀' : Disjoint B S₀' := Set.disjoint_left.mpr fun _ ⟨w, hw1, hwy⟩ ⟨w', ⟨hw', hnot⟩,
      hwy'⟩ ↦ hnot ((dChart_symm_mem_image_iff (fun _ h ↦ ha_sub0 h)
        ((mem_coordSphere_iff (ℚ_[5])).mp hw').1).mp ⟨w, hw1, hwy.trans hwy'.symm⟩)
  have hdisj_U01 : Disjoint (B ∪ S₀') S₀'' := Set.disjoint_left.mpr fun p hp ⟨w'', hw'', hwy''⟩ ↦ by
    have hw0 := coordBall_antitone (ℚ_[5]) 1 0 zero_le_one hw''
    rcases hp with ⟨w, hw1, hwy⟩ | ⟨w', hw', hwy'⟩
    · exact ((mem_coordSphere_iff (ℚ_[5])).mp (ce3A_ball1_subset_sphere0
        ((dChart_symm_mem_image_iff (fun _ h ↦ ha_sub0 h) hw0).mp ⟨w, hw1,
          hwy.trans hwy''.symm⟩))).2 hw''
    · exact ((mem_coordSphere_iff (ℚ_[5])).mp ((dChart_symm_mem_image_iff
        (s := coordSphere (ℚ_[5]) 1 0 0 \ coordBall (ℚ_[5]) 1 a₁ 1)
        (fun _ h ↦ ((mem_coordSphere_iff (ℚ_[5])).mp h.1).1) hw0).mp
        ⟨w', hw', hwy'.trans hwy''.symm⟩).1).2 hw''
  have hdisj_01 : Disjoint ((B ∪ S₀') ∪ S₀'') S₁ := Set.disjoint_left.mpr fun p hp hp1 ↦ by
    dsimp only [S₁] at hp1; rw [disjointPolydiscChart_source] at hp1
    rcases hp with (⟨w, _, hwy⟩ | ⟨w, _, hwy⟩) | ⟨w, _, hwy⟩ <;>
      exact absurd ((hwy ▸ disjointPolydiscChart_symm_fst (ℚ_[5]) 2 1 0 w).symm.trans hp1)
        (by decide)
  have huniv_eq : (Set.univ : Set (DisjointPolydisc (ℚ_[5]) 2 1)) = ((B ∪ S₀') ∪ S₀'') ∪ S₁ := by
    ext ⟨i, v⟩; dsimp only [B, S₀', S₀'', S₁]
    simp only [mem_univ, mem_union, disjointPolydiscChart_source, mem_ofPred_eq, true_iff]
    rcases fin2_eq_zero_or_eq_one i with rfl | rfl
    · have hsrc0 : ((0 : Fin 2), v) ∈ d₀.source :=
        (disjointPolydiscChart_source (ℚ_[5]) 2 1 0).symm ▸ rfl
      have h0 : d₀ ((0 : Fin 2), v) ∈ coordBall (ℚ_[5]) 1 0 0 :=
        (disjointPolydiscChart_target (ℚ_[5]) 2 1 0) ▸ d₀.map_source hsrc0
      have hleft := d₀.left_inv hsrc0
      by_cases h1 : d₀ ((0 : Fin 2), v) ∈ coordBall (ℚ_[5]) 1 0 1
      · exact Or.inl (Or.inr ⟨_, h1, hleft⟩)
      · by_cases ha : d₀ ((0 : Fin 2), v) ∈ coordBall (ℚ_[5]) 1 a₁ 1
        · exact Or.inl (Or.inl (Or.inl ⟨_, ha, hleft⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨(mem_coordSphere_iff (ℚ_[5])).mpr ⟨h0, h1⟩, ha⟩,
          hleft⟩))
    · exact Or.inr rfl
  change ∫ y : DisjointPolydisc (ℚ_[5]) 2 1, g y ∂ce3A_volumeMeasure.measure = _
  rw [← setIntegral_univ, huniv_eq, setIntegral_union hdisj_01 hS₁_meas
      ((((sdiff_union_of_subset hsubB_sub) ▸ hint_B_sdiff.union
        (hint_c hsubB_meas hg_subB)).union (hint_c hS₀'_meas hg_S₀')).union
        (hint_c hS₀''_meas hg_S₀'')) (hint_c hS₁_meas hg_S₁),
    setIntegral_union hdisj_U01 hS₀''_meas (((sdiff_union_of_subset hsubB_sub) ▸
      hint_B_sdiff.union (hint_c hsubB_meas hg_subB)).union (hint_c hS₀'_meas hg_S₀'))
      (hint_c hS₀''_meas hg_S₀''),
    setIntegral_union hdisj_BS₀' hS₀'_meas ((sdiff_union_of_subset hsubB_sub) ▸
      hint_B_sdiff.union (hint_c hsubB_meas hg_subB)) (hint_c hS₀'_meas hg_S₀'),
    hpart_B, hpart_S₀', setIntegral_congr_fun hS₀''_meas hg_S₀'', setIntegral_const,
    Complex.real_smul, hS₀''_vol, setIntegral_congr_fun hS₁_meas hg_S₁, setIntegral_const,
    Complex.real_smul, hS₁_vol]
  push_cast; ring

/-- **Counterexample 3A (`s = 1`):** Without `hU`, `Δ_0^1 ψ x = (43 / 20) * ψ x` and `43 / 20`
is not a $5$-adic rational (`¬ IsQAdicRat (ℚ_[5]) (43 / 20)`). -/
theorem counterexample_overlapping_no_hU_eigenvalue_one :
    vladimirovZunigaOp (ℚ_[5]) ce3A_equalisingAtlas 1 ce3A_wavelet
        ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) =
      ((43 / 20 : ℝ) : ℂ) * ce3A_wavelet ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) ∧
    ¬ IsQAdicRat (ℚ_[5]) (43 / 20) := by
  refine ⟨by rw [ce3A_op_eq_formula 1]; congr 2; norm_num, fun hrat ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := (isQAdicRat_def (ℚ_[5]) _).mp hrat
  have hq : (43 / 20 : ℚ) = (a : ℚ) / (5 : ℚ) ^ b :=
    Rat.cast_injective (α := ℝ) <| by push_cast; simpa using hab
  have hmul : (43 : ℤ) * (5 : ℤ) ^ b = 20 * a := by
    have hp : (5 : ℚ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
    exact_mod_cast (by field_simp [hp] at hq; linarith : (43 : ℚ) * (5 : ℚ) ^ b = 20 * (a : ℚ))
  have hmod := congrArg (Int.cast : ℤ → ZMod 4) hmul
  have hlhs : ((43 * (5 : ℤ) ^ b : ℤ) : ZMod 4) = 3 := by
    push_cast; rw [show (5 : ZMod 4) = 1 by decide, one_pow, mul_one]; decide
  have hrhs : ((20 * a : ℤ) : ZMod 4) = 0 := by
    push_cast; rw [show (20 : ZMod 4) = 0 by decide, zero_mul]
  rw [hlhs, hrhs] at hmod; exact absurd hmod (by decide)

/-- **Counterexample 3A (`s = -1`):** Without `hU`, `Δ_0^{-1} ψ x = (23 / 25) * ψ x` has a
$5$-adic rational eigenvalue `23 / 25`, yet its residue `3 ∈ ZMod 4` disagrees with
`manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) = 2`. -/
theorem counterexample_overlapping_no_hU_eigenvalue_neg_one :
    vladimirovZunigaOp (ℚ_[5]) ce3A_equalisingAtlas (-1) ce3A_wavelet
        ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) =
      ((23 / 25 : ℝ) : ℂ) * ce3A_wavelet ((0 : Fin 2), (1 : Fin 1 → 𝒪[ℚ_[5]])) ∧
    ∃ h23 : IsQAdicRat (ℚ_[5]) (23 / 25),
      qRatMod (ℚ_[5]) h23 ≠ manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) ∧
      manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) =
        (2 : ZMod (Nat.card 𝓀[ℚ_[5]] - 1)) := by
  have h23 : IsQAdicRat (ℚ_[5]) (23 / 25) :=
    (isQAdicRat_def (ℚ_[5]) _).mpr ⟨23, 2, by rw [Padic.natCard_residueField 5]; norm_num⟩
  have h65 : IsQAdicRat (ℚ_[5]) (ce3A_volumeMeasure.measure.real Set.univ) :=
    (isQAdicRat_def (ℚ_[5]) _).mpr ⟨6, 1, by
      rw [ce3A_measureReal_univ, Padic.natCard_residueField 5]; norm_num⟩
  have hinv2 : manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) =
      (2 : ZMod (Nat.card 𝓀[ℚ_[5]] - 1)) := by
    rw [← serreInvariant_eq_manifoldSerreInvariant (ℚ_[5]) ce3A_volumeMeasure h65,
      serreInvariant_def, qRatMod_eq_of_eq (ℚ_[5]) h65 6 1
        (by rw [ce3A_measureReal_univ, Padic.natCard_residueField 5]; norm_num),
      Padic.natCard_residueField 5]; decide
  have hne : qRatMod (ℚ_[5]) h23 ≠
    manifoldSerreInvariant (ℚ_[5]) 1 (DisjointPolydisc (ℚ_[5]) 2 1) := by
    rw [qRatMod_eq_of_eq (ℚ_[5]) h23 23 2 (by rw [Padic.natCard_residueField 5]; norm_num), hinv2,
      Padic.natCard_residueField 5]; decide
  refine ⟨?_, h23, hne, hinv2⟩
  rw [ce3A_op_eq_formula (-1)]; congr 2; norm_num

end OverlappingCounterexample3A

end Papers.arxiv_2511_20631
