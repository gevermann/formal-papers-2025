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

import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Connected-Nerve Overlapping Atlas Counterexample Without Chart Containment (`hcont`)

This module formalizes Counterexample 3B (`SerreNumber.tex` lines 426–438, `arXiv:2511.20631`),
demonstrating the necessity of overlapping-ball chart containment (`hcont`) for off-support
vanishing in Proposition 3.2 on connected-nerve overlapping atlases under standard Lean axioms.

On $X = \mathrm{DisjointPolydisc}\ (\mathbb{Q}_3)\ 3\ 1$ covered by $U_0 = \{0\} \times
\mathbb{Z}_3$ and $U_1 = (\{0\} \times 3\mathbb{Z}_3) \cup (\{1\} \times \mathbb{Z}_3) \cup
(\{2\} \times \mathbb{Z}_3)$ with $|\omega| = 3$, both `NerveConnected` and `hU`
(`largestBall (0, 1) = U_0`) hold, yet for the depth-$0$ wavelet $\psi$ supported on $B = U_0$
and $z = (1, 0) \notin B$, $\psi(z) = 0$ while
$\Delta_0^1 \psi(z) = \frac{2}{3}\psi(0, 0) \ne 0$.

## Main declarations

* `Papers.arxiv_2511_20631.counterexample_overlapping_no_hcont_nerveConnected`: `NerveConnected`
  holds for the overlapping atlas `ce3B_equalisingAtlas`.
* `Papers.arxiv_2511_20631.counterexample_overlapping_no_hcont_largestBall_isAtlasBall`: `hU`
  holds at `(0, 1)` (`largestBall (0, 1) = U₀` is an atlas ball).
* `Papers.arxiv_2511_20631.counterexample_overlapping_no_hcont_off_support_ne_zero`: `ψ`
  vanishes at `z = (1, 0) ∉ U₀` while `Δ_0^1 ψ z = (2 / 3) * ψ (0, 0) ≠ 0`.
-/

public section

namespace Papers.arxiv_2511_20631

open PaperLib
open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

section OverlappingCounterexample3B

/-- Borel measurable space on `ℚ_[3]` used in Counterexample 3B. -/
noncomputable local instance instMeasurableSpacePadic3Off : MeasurableSpace ℚ_[3] := borel ℚ_[3]

local instance instBorelSpacePadic3Off : BorelSpace ℚ_[3] := ⟨rfl⟩

local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma padic3_one_not_mem_ball1 : (1 : ℚ_[3]) ∉ UnitaryDoubling.valBall (ℚ_[3]) 1 := by
  intro h
  have h1 := LocalField.mem_valBall_iff_normalizedAbsoluteValue_le.mp h
  simp only [AbsoluteValue.map_one, zpow_neg, zpow_one, Padic.natCard_residueField 3,
    Nat.cast_ofNat] at h1
  exact absurd (NNRat.coe_le_coe.mpr h1) (by norm_num)

private lemma padic3_two_not_mem_ball1 : (2 : ℚ_[3]) ∉ UnitaryDoubling.valBall (ℚ_[3]) 1 := by
  intro h2
  have h3 : (3 : ℚ_[3]) ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 := by
    rw [UnitaryDoubling.valBall_eq_smul_integer
      ((TauCeti.isUniformizer_def _).mpr (padic_uniformizer_val 3)) 1, mem_smul_set]
    exact ⟨1, one_mem _, by simp [smul_eq_mul]⟩
  exact padic3_one_not_mem_ball1 <| by
    simpa [show (3 : ℚ_[3]) + -(2 : ℚ_[3]) = 1 by norm_num] using
      UnitaryDoubling.add_mem_valBall h3 (UnitaryDoubling.neg_mem_valBall h2)

private lemma padic3_ball0_decomp {w : ℚ_[3]} (hw : w ∈ UnitaryDoubling.valBall (ℚ_[3]) 0) :
    w ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 ∨ w - 1 ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 ∨
      w - 2 ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 := by
  have hw0 : w ∈ 𝒪[ℚ_[3]] :=
    SetLike.mem_coe.mp (UnitaryDoubling.valBall_zero (F := ℚ_[3]) ▸ hw)
  let y : ℤ_[3] := Padic.integerRingEquiv 3 ⟨w, hw0⟩
  have hk_lt : y.appr 1 < 3 := by simpa using PadicInt.appr_lt y 1
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (by simpa using PadicInt.appr_spec 1 y)
  have hu' : w - ((y.appr 1 : ℕ) : ℚ_[3]) ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 := by
    rw [UnitaryDoubling.valBall_eq_smul_integer
      ((TauCeti.isUniformizer_def _).mpr (padic_uniformizer_val 3)) 1, mem_smul_set]
    refine ⟨(Padic.integerRingEquiv 3).symm u, ((Padic.integerRingEquiv 3).symm u).2, ?_⟩
    rw [smul_eq_mul, zpow_one, Units.val_mk0, Padic.coe_integerRingEquiv_symm_apply]
    have hcoe := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hu
    rw [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul,
      Padic.coe_integerRingEquiv_apply, show ((3 : ℤ_[3]) : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by
        simpa using PadicInt.coe_natCast (p := 3) 3] at hcoe
    exact hcoe.symm
  rcases (by omega : y.appr 1 = 0 ∨ y.appr 1 = 1 ∨ y.appr 1 = 2) with hk | hk | hk
  · exact Or.inl (by simpa [hk] using hu')
  · exact Or.inr (Or.inl (by simpa [hk] using hu'))
  · exact Or.inr (Or.inr (by simpa [hk] using hu'))

/-- Inner $3\mathbb{Z}_3$ coordinate ball inside $\mathbb{Z}_3$ for Counterexample 3B. -/
@[expose]
noncomputable def ce3B_S : Set (Fin 1 → ℚ_[3]) := coordBall (ℚ_[3]) 1 0 1

/-- Residue-class center points $\{0, 1, 2\} \subset \mathbb{Z}_3$ for Counterexample 3B. -/
@[expose]
noncomputable def ce3B_a : Fin 3 → Fin 1 → ℚ_[3] := ![0, fun _ ↦ 1, fun _ ↦ 2]

lemma ce3B_a_sub : ∀ i : Fin 3, i ≠ 0 → ce3B_a i ∈ coordBall (ℚ_[3]) 1 0 0 := by
  intro i hi j; rw [Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero]
  fin_cases i <;> first | exact absurd rfl hi | simp [ce3B_a]

lemma ce3B_disj_S :
    ∀ i : Fin 3, i ≠ 0 → Disjoint ce3B_S (coordBall (ℚ_[3]) 1 (ce3B_a i) 1) := by
  intro i hi; refine Set.disjoint_left.mpr fun w hwS hwa ↦ ?_
  have hw0 : w 0 ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 := by simpa [ce3B_S] using hwS 0
  have hmem : ce3B_a i 0 ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 := by
    simpa [sub_eq_add_neg, add_assoc] using
      UnitaryDoubling.add_mem_valBall hw0 (UnitaryDoubling.neg_mem_valBall (hwa 0))
  fin_cases i
  · exact absurd rfl hi
  · change (1 : ℚ_[3]) ∈ _ at hmem; exact padic3_one_not_mem_ball1 hmem
  · change (2 : ℚ_[3]) ∈ _ at hmem; exact padic3_two_not_mem_ball1 hmem

lemma ce3B_disj_a : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j →
    Disjoint (coordBall (ℚ_[3]) 1 (ce3B_a i) 1) (coordBall (ℚ_[3]) 1 (ce3B_a j) 1) := by
  intro i j _ _ _; refine Set.disjoint_left.mpr fun w hwi hwj ↦ ?_
  have hmem : ce3B_a i 0 - ce3B_a j 0 ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm] using
      UnitaryDoubling.add_mem_valBall (UnitaryDoubling.neg_mem_valBall (hwi 0)) (hwj 0)
  fin_cases i <;> fin_cases j <;> try contradiction
  · change (1 - 2 : ℚ_[3]) ∈ _ at hmem; rw [show (1 - 2 : ℚ_[3]) = -1 by norm_num] at hmem
    have h1 := UnitaryDoubling.neg_mem_valBall hmem; rw [neg_neg] at h1
    exact padic3_one_not_mem_ball1 h1
  · change (2 - 1 : ℚ_[3]) ∈ _ at hmem; rw [show (2 - 1 : ℚ_[3]) = 1 by norm_num] at hmem
    exact padic3_one_not_mem_ball1 hmem

lemma ce3B_cov_ball : ∀ z ∈ coordBall (ℚ_[3]) 1 0 0,
    z ∈ ce3B_S ∨ ∃ i : Fin 3, i ≠ 0 ∧ z ∈ coordBall (ℚ_[3]) 1 (ce3B_a i) 1 := fun z hz ↦ by
  rcases padic3_ball0_decomp (by simpa using hz 0) with h | h | h
  · exact Or.inl fun j ↦ by rw [Fin.eq_zero j]; simpa [ce3B_S] using h
  · exact Or.inr ⟨1, by decide, fun j ↦ by rw [Fin.eq_zero j]; simpa [ce3B_a] using h⟩
  · exact Or.inr ⟨2, by decide, fun j ↦ by rw [Fin.eq_zero j]; simpa [ce3B_a] using h⟩

lemma ce3B_S_clopen : IsClopen ce3B_S := isClopen_coordBall (ℚ_[3]) 1 0 1

lemma ce3B_S_sub : ce3B_S ⊆ coordBall (ℚ_[3]) 1 0 0 := coordBall_antitone (ℚ_[3]) 1 0 zero_le_one

lemma ce3B_hP :
    IsClopen ce3B_S ∧ ce3B_S ⊆ coordBall (ℚ_[3]) 1 0 0 ∧
      (∀ i : Fin 3, i ≠ 0 → ce3B_a i ∈ coordBall (ℚ_[3]) 1 0 0) ∧
      (∀ i : Fin 3, i ≠ 0 → Disjoint ce3B_S (coordBall (ℚ_[3]) 1 (ce3B_a i) 1)) ∧
      (∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j →
        Disjoint (coordBall (ℚ_[3]) 1 (ce3B_a i) 1) (coordBall (ℚ_[3]) 1 (ce3B_a j) 1)) ∧
      (∀ z ∈ coordBall (ℚ_[3]) 1 0 0,
        z ∈ ce3B_S ∨ ∃ i : Fin 3, i ≠ 0 ∧ z ∈ coordBall (ℚ_[3]) 1 (ce3B_a i) 1) :=
  ⟨ce3B_S_clopen, ce3B_S_sub, ce3B_a_sub, ce3B_disj_S, ce3B_disj_a, ce3B_cov_ball⟩

/-- Second overlapping depth-0 chart `U₁ = ({0} × 3ℤ_3) ∪ ({1} × ℤ_3) ∪ ({2} × ℤ_3)` in
Counterexample 3B. -/
@[expose]
noncomputable def ce3B_chart1 :
    OpenPartialHomeomorph (DisjointPolydisc (ℚ_[3]) 3 1) (Fin 1 → ℚ_[3]) :=
  overlapPrimeChart1 3 3 ce3B_S ce3B_a ce3B_hP

lemma ce3B_props : ce3B_chart1.target = coordBall (ℚ_[3]) 1 0 0 ∧
    (∀ i : Fin 3, i ≠ 0 → ∀ v, (i, v) ∈ ce3B_chart1.source) ∧
    (∀ q ∈ ce3B_chart1.source, q.1 = 0 →
      ce3B_chart1 q = disjointPolydiscChart (ℚ_[3]) 3 1 0 q) ∧
    (∀ z, ce3B_chart1.symm z ∈ (disjointPolydiscChart (ℚ_[3]) 3 1 0).source →
      ce3B_chart1.symm z = (disjointPolydiscChart (ℚ_[3]) 3 1 0).symm z) :=
  overlapPrimeChart1_props 3 3 ce3B_S ce3B_a ce3B_hP

/-- Overlapping `ChartedSpace` instance on `DisjointPolydisc (ℚ_[3]) 3 1`. -/
noncomputable local instance instChartedSpaceCE3B :
    ChartedSpace (Fin 1 → ℚ_[3]) (DisjointPolydisc (ℚ_[3]) 3 1) :=
  overlapChartedSpace (ℚ_[3]) 3 ce3B_chart1 ce3B_props

local instance instHasGroupoidCE3B :
    HasGroupoid (DisjointPolydisc (ℚ_[3]) 3 1) (analyticGroupoid (ℚ_[3]) 1) :=
  overlapHasGroupoid (ℚ_[3]) 3 ce3B_chart1 ce3B_props

lemma ce3B_coeff_ne_zero : (3⁻¹ : ℚ_[3]) ≠ 0 := inv_ne_zero (by norm_num)

lemma ce3B_abs_3inv : (TauCeti.normalizedAbsoluteValue (ℚ_[3]) (3⁻¹ : ℚ_[3]) : ℝ) = 3 := by
  rw [map_inv₀, NNRat.cast_inv, show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num,
    padic_abs_prime 3]; norm_num

lemma ce3B_hcExp : (TauCeti.normalizedAbsoluteValue (ℚ_[3]) (3⁻¹ : ℚ_[3]) : ℚ) =
    (Nat.card 𝓀[ℚ_[3]] : ℚ) ^ (-(-1 : ℤ)) :=
  Rat.cast_injective (α := ℝ) <| by
    push_cast; rw [ce3B_abs_3inv, Padic.natCard_residueField 3]; norm_num

/-- Constant top-form `ω` (`coeff = 3⁻¹`, `|ω| = 3`) for Counterexample 3B. -/
@[expose]
noncomputable def ce3B_topForm :
    NowhereVanishingAnalyticForm (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 3 1) :=
  overlapConstTopForm (ℚ_[3]) 3 ce3B_chart1 ce3B_props (3⁻¹) ce3B_coeff_ne_zero

/-- Glued volume measure `μ_ω` for Counterexample 3B (`μ(U₀) = μ(U₁) = 3`, `μ(U₀ ∩ U₁) = 1`). -/
@[expose]
noncomputable def ce3B_volumeMeasure : AnalyticVolumeMeasure (ℚ_[3]) ce3B_topForm :=
  overlapPrimeVolumeMeasure 3 3 ce3B_S ce3B_a ce3B_hP (3⁻¹) ce3B_coeff_ne_zero

lemma ce3B_distinct :
    (disjointPolydiscChart (ℚ_[3]) 3 1 0).source ≠ ce3B_chart1.source := fun hEq ↦ by
  have h0 : ((1 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]])) ∉
      (disjointPolydiscChart (ℚ_[3]) 3 1 0).source := by rw [disjointPolydiscChart_source]; decide
  exact h0 (hEq ▸ ce3B_props.2.1 1 (by decide) 0)

/-- Explicit connected-nerve overlapping `EqualisingAtlas` for Counterexample 3B. -/
@[expose]
noncomputable def ce3B_equalisingAtlas :
    EqualisingAtlas (ℚ_[3]) 1 (DisjointPolydisc (ℚ_[3]) 3 1) ce3B_volumeMeasure :=
  overlapEqualisingAtlas (ℚ_[3]) 3 ce3B_chart1 ce3B_props ce3B_distinct (3⁻¹) ce3B_coeff_ne_zero
    (-1) ce3B_hcExp ce3B_volumeMeasure

/-- `Fintype` instance on the index type of `ce3B_equalisingAtlas`. -/
noncomputable local instance instFintypeCE3BIndex : Fintype ce3B_equalisingAtlas.Index :=
  ce3B_equalisingAtlas.fintypeIndex

/-- Nerve connectedness holds for `ce3B_equalisingAtlas`. -/
theorem counterexample_overlapping_no_hcont_nerveConnected :
    NerveConnected (ℚ_[3]) ce3B_equalisingAtlas :=
  overlapPrime_nerveConnected 3 3 ce3B_chart1 ce3B_props ce3B_distinct (3⁻¹) ce3B_coeff_ne_zero
    (-1) ce3B_hcExp ce3B_volumeMeasure
    ⟨((0 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]])),
      (disjointPolydiscChart_source (ℚ_[3]) 3 1 0).symm ▸ rfl,
      Or.inl ⟨rfl, fun _ ↦ by
        rw [disjointPolydiscChart_apply, Pi.zero_apply, sub_zero]
        change ((0 : 𝒪[ℚ_[3]]) : ℚ_[3]) ∈ _
        rw [ZeroMemClass.coe_zero]; exact UnitaryDoubling.zero_mem_valBall 1⟩⟩

private lemma ce3B_x_not_mem_chart1 :
    ((0 : Fin 3), (1 : Fin 1 → 𝒪[ℚ_[3]])) ∉ ce3B_chart1.source := by
  rintro (⟨_, hS⟩ | hne)
  · exact padic3_one_not_mem_ball1 <| by simpa [ce3B_S, disjointPolydiscChart_apply] using hS 0
  · exact hne rfl

/-- In Counterexample 3B, `largestBall x = U₀` IS an atlas ball (`IsAtlasBall ... 0`), so `hU`
holds even though `hcont` fails. -/
theorem counterexample_overlapping_no_hcont_largestBall_isAtlasBall :
    IsAtlasBall (ℚ_[3]) ce3B_equalisingAtlas
      (largestBall (ℚ_[3]) ce3B_equalisingAtlas ((0 : Fin 3), (1 : Fin 1 → 𝒪[ℚ_[3]]))) 0 := by
  let 𝒜 := ce3B_equalisingAtlas
  let x : DisjointPolydisc (ℚ_[3]) 3 1 := ((0 : Fin 3), (1 : Fin 1 → 𝒪[ℚ_[3]]))
  have hU0 := eqAtlas_chart_source_isAtlasBall (ℚ_[3]) 𝒜 rfl (0 : Fin 2)
    (disjointPolydiscChart_target (ℚ_[3]) 3 1 0)
  have hx0 : x ∈ (𝒜.chart (0 : Fin 2)).source := by
    change x ∈ (disjointPolydiscChart (ℚ_[3]) 3 1 0).source
    rw [disjointPolydiscChart_source]; rfl
  rw [show largestBall (ℚ_[3]) 𝒜 x = (𝒜.chart (0 : Fin 2)).source from Subset.antisymm
    (fun p hp ↦ by
      obtain ⟨_, ⟨_, ⟨_, k, b, hsub, rfl⟩, hxB'⟩, hpB'⟩ := (mem_sUnion).mp hp
      have hxk : x ∈ (𝒜.chart k).source := by
        obtain ⟨zx, hzx, hzx_eq⟩ := hxB'; exact hzx_eq ▸ (𝒜.chart k).map_target (hsub hzx)
      rcases fin2_eq_zero_or_eq_one k with rfl | rfl
      · obtain ⟨zp, hzp, rfl⟩ := hpB'; exact (𝒜.chart (0 : Fin 2)).map_target (hsub hzp)
      · exact absurd hxk ce3B_x_not_mem_chart1)
    (isAtlasBall_subset_largestBall (ℚ_[3]) hU0 hx0)]
  exact hU0

private lemma ce3B_one_mem_ball0 :
    (fun _ : Fin 1 ↦ (1 : ℚ_[3])) ∈ coordBall (ℚ_[3]) 1 0 0 := fun _ ↦ by
  rw [Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero]; exact one_mem _

/-- Explicit Kozyrev wavelet `ψ` on `B = U₀` (`depth = 0`) in Counterexample 3B. -/
@[expose]
noncomputable def ce3B_wavelet : LocallyConstant (DisjointPolydisc (ℚ_[3]) 3 1) ℂ :=
  manifoldKozyrevWavelet (ℚ_[3]) ce3B_equalisingAtlas
    (padicCanonicalAddChar_conductor_zero 3).1 0 (padic_uniformizer_val 3) (0 : Fin 2)
    (fun _ ↦ 1) (fun _ hz ↦ by
      rw [show (ce3B_equalisingAtlas.chart (0 : Fin 2)).target = coordBall (ℚ_[3]) 1 0 0 from
          disjointPolydiscChart_target (ℚ_[3]) 3 1 0,
        ← coordBall_zero_eq_of_mem (ℚ_[3]) ce3B_one_mem_ball0]
      exact hz) (fun _ ↦ 1)

/-- `IsKozyrevWavelet` witness packaging `ce3B_wavelet` around `x = (0, 1)` and `B = U₀`. -/
@[expose]
noncomputable def ce3B_isKozyrevWavelet :
    IsKozyrevWavelet (ℚ_[3]) ce3B_equalisingAtlas ce3B_wavelet
      ((0 : Fin 3), (1 : Fin 1 → 𝒪[ℚ_[3]]))
      ((disjointPolydiscChart (ℚ_[3]) 3 1 0).symm '' coordBall (ℚ_[3]) 1 (fun _ ↦ 1) 0) :=
  { χ := padicCanonicalAddChar 3, cond := 0, hc := (padicCanonicalAddChar_conductor_zero 3).1,
    hc_nontriv := (padicCanonicalAddChar_conductor_zero 3).2,
    ϖ := Units.mk0 (3 : ℚ_[3]) (by norm_num), hϖ := padic_uniformizer_val 3,
    chartIdx := (0 : Fin 2), center := fun _ ↦ 1, depth := 0, depth_ge := le_rfl,
    ball_subset_target := fun _ hz ↦ by
      rw [show (ce3B_equalisingAtlas.chart (0 : Fin 2)).target = coordBall (ℚ_[3]) 1 0 0 from
          disjointPolydiscChart_target (ℚ_[3]) 3 1 0,
        ← coordBall_zero_eq_of_mem (ℚ_[3]) ce3B_one_mem_ball0]
      exact hz,
    freq := fun _ ↦ 1, freq_ne_zero := fun h0 ↦ one_ne_zero (congrFun h0 0),
    x_eq := by
      let d₀ := disjointPolydiscChart (ℚ_[3]) 3 1 0
      have hx0 : d₀ ((0 : Fin 3), (1 : Fin 1 → 𝒪[ℚ_[3]])) = fun _ ↦ 1 := funext fun j ↦ by
        rw [disjointPolydiscChart_apply]; simp
      rw [← hx0]
      exact (d₀.left_inv ((disjointPolydiscChart_source (ℚ_[3]) 3 1 0).symm ▸ rfl)).symm,
    ball_eq := rfl, eq_wavelet := rfl }

/-- **Counterexample 3B:** Even when BOTH `NerveConnected` and `hU` hold, omitting `hcont` breaks
Proposition 3.2 off-support vanishing: at `z = (1, 0) ∉ U₀`, `ψ z = 0`, yet
`Δ_0^1 ψ z = (2 / 3) * ψ (0, 0) ≠ (waveletEigenvalue 1 x B) * ψ z = 0`. -/
theorem counterexample_overlapping_no_hcont_off_support_ne_zero :
    ce3B_wavelet ((1 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]])) = 0 ∧
    ce3B_wavelet ((0 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]])) = 1 ∧
    vladimirovZunigaOp (ℚ_[3]) ce3B_equalisingAtlas 1 ce3B_wavelet
        ((1 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]])) =
      ((2 / 3 : ℝ) : ℂ) * ce3B_wavelet ((0 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]])) ∧
    vladimirovZunigaOp (ℚ_[3]) ce3B_equalisingAtlas 1 ce3B_wavelet
        ((1 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]])) ≠
      (waveletEigenvalue (ℚ_[3]) ce3B_equalisingAtlas 1
        ((0 : Fin 3), (1 : Fin 1 → 𝒪[ℚ_[3]]))
        ((disjointPolydiscChart (ℚ_[3]) 3 1 0).symm ''
          coordBall (ℚ_[3]) 1 (fun _ ↦ 1) 0) : ℂ) *
        ce3B_wavelet ((1 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]])) := by
  classical
  let 𝒜 := ce3B_equalisingAtlas; let d₀ := disjointPolydiscChart (ℚ_[3]) 3 1 0
  let ψ := ce3B_wavelet; let hψ := ce3B_isKozyrevWavelet
  let B : Set (DisjointPolydisc (ℚ_[3]) 3 1) := d₀.symm '' coordBall (ℚ_[3]) 1 (fun _ ↦ 1) 0
  let z : DisjointPolydisc (ℚ_[3]) 3 1 := ((1 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]]))
  let p₀ : DisjointPolydisc (ℚ_[3]) 3 1 := ((0 : Fin 3), (0 : Fin 1 → 𝒪[ℚ_[3]]))
  let I₀ : Set (DisjointPolydisc (ℚ_[3]) 3 1) := d₀.symm '' ce3B_S
  let D₀ : Set (DisjointPolydisc (ℚ_[3]) 3 1) := d₀.source \ I₀
  let O₁ : Set (DisjointPolydisc (ℚ_[3]) 3 1) := Set.univ \ d₀.source
  have hB_eq : B = d₀.source := by
    rw [dChart_source_image]; dsimp only [B]
    rw [coordBall_zero_eq_of_mem (ℚ_[3]) ce3B_one_mem_ball0]
  have hψ_notB : ∀ {y : DisjointPolydisc (ℚ_[3]) 3 1}, y ∉ d₀.source → ψ y = 0 := fun hy ↦ by
    by_contra hne; exact hy (hB_eq ▸ hψ.support_subset (ℚ_[3]) hne)
  have hz_not0 : z ∉ d₀.source := by
    change z ∉ (disjointPolydiscChart (ℚ_[3]) 3 1 0).source
    rw [disjointPolydiscChart_source]; decide
  have hz_zero : ψ z = 0 := hψ_notB hz_not0
  have hI₀_sub : I₀ ⊆ d₀.source := fun _ ⟨_, hw, hp⟩ ↦
    hp ▸ d₀.map_target ((disjointPolydiscChart_target (ℚ_[3]) 3 1 0).symm ▸ ce3B_S_sub hw)
  have hψ_I₀ : EqOn ψ (fun _ ↦ 1) I₀ := by
    rintro y ⟨w, hw, rfl⟩
    have hw0 : w ∈ coordBall (ℚ_[3]) 1 (fun _ ↦ 1) 0 := by
      rw [coordBall_zero_eq_of_mem (ℚ_[3]) ce3B_one_mem_ball0]; exact ce3B_S_sub hw
    have hyB : d₀.symm w ∈ (𝒜.chart (0 : Fin 2)).symm '' coordBall (ℚ_[3]) 1 (fun _ ↦ 1) 0 :=
      ⟨w, hw0, rfl⟩
    change manifoldKozyrevWaveletFn (ℚ_[3]) 𝒜 (padicCanonicalAddChar 3) 0 0
      (Units.mk0 (3 : ℚ_[3]) (by norm_num)) (0 : Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) (d₀.symm w) = 1
    rw [manifoldKozyrevWaveletFn_apply_of_mem (ℚ_[3]) 𝒜 _ _ _ _ _ _ _ hyB]
    change kozyrevWaveletFn (ℚ_[3]) 1 (padicCanonicalAddChar 3) 0 0
      (Units.mk0 (3 : ℚ_[3]) (by norm_num)) (fun _ ↦ 1) (fun _ ↦ 1) (d₀ (d₀.symm w)) = 1
    rw [d₀.right_inv ((disjointPolydiscChart_target (ℚ_[3]) 3 1 0).symm ▸ ce3B_S_sub hw)]
    rw [kozyrevWaveletFn_apply_of_mem (ℚ_[3]) _ _ _ _ _ _ hw0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_self, zero_sub]
    have hhaar : (haarProd (ℚ_[3]) 1).real (coordBall (ℚ_[3]) 1 (fun _ ↦ 1) 0) = 1 := by
      rw [coordBall_zero_eq_of_mem (ℚ_[3]) ce3B_one_mem_ball0, haarProd_real_coordBall]; simp
    have hw1 : w 0 ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 := by simpa [ce3B_S] using hw 0
    rw [UnitaryDoubling.valBall_eq_smul_integer
      ((TauCeti.isUniformizer_def _).mpr (padic_uniformizer_val 3)) 1, mem_smul_set] at hw1
    obtain ⟨u, hu, huw⟩ := hw1
    have hphase : ((Units.mk0 (3 : ℚ_[3]) (by norm_num) ^ (-1 : ℤ) : (ℚ_[3])ˣ) : ℚ_[3]) *
        (residueSection (ℚ_[3]) (1 : 𝓀[ℚ_[3]]) : ℚ_[3]) * w 0 ∈
        UnitaryDoubling.valBall (ℚ_[3]) 0 := by
      rw [UnitaryDoubling.valBall_zero, zpow_neg, zpow_one, Units.val_inv_eq_inv_val,
        Units.val_mk0, ← huw, smul_eq_mul, zpow_one, Units.val_mk0, Nat.cast_ofNat,
        show (3 : ℚ_[3])⁻¹ * (residueSection (ℚ_[3]) (1 : 𝓀[ℚ_[3]]) : ℚ_[3]) * (3 * u) =
          (residueSection (ℚ_[3]) (1 : 𝓀[ℚ_[3]]) : ℚ_[3]) * u from by
            have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
            field_simp [h3]]
      exact mul_mem (residueSection (ℚ_[3]) 1).2 hu
    rw [hhaar, Real.one_rpow, Complex.ofReal_one, one_mul,
      (padicCanonicalAddChar_conductor_zero 3).1 _ hphase]
  have hp₀_one : ψ p₀ = 1 :=
    hψ_I₀ ⟨0, fun _ ↦ by simp, disjointPolydiscChart_symm_zero (ℚ_[3]) 3 1 0⟩
  have hI₀_meas : MeasurableSet I₀ := openPartialHomeomorph_measurableSet_image d₀.symm
    ce3B_S_clopen.isClosed.measurableSet (show ce3B_S ⊆ d₀.target from
      (disjointPolydiscChart_target (ℚ_[3]) 3 1 0).symm ▸ ce3B_S_sub)
  have hU₀_meas : MeasurableSet d₀.source := (disjointPolydiscChart_source (ℚ_[3]) 3 1 0).symm ▸
    ((MeasurableSet.singleton (0 : Fin 3)).preimage measurable_fst)
  have hD₀_meas : MeasurableSet D₀ := hU₀_meas.diff hI₀_meas
  have hO₁_meas : MeasurableSet O₁ := MeasurableSet.univ.diff hU₀_meas
  have hI₀_vol : ce3B_volumeMeasure.measure.real I₀ = 1 := by
    rw [show ce3B_volumeMeasure.measure = overlapPrimeRawMeasure 3 3 (3⁻¹) from rfl,
      overlapPrimeMeasure_d0_real 3 3 (3⁻¹) ce3B_S_clopen.isClosed.measurableSet ce3B_S_sub,
      ce3B_abs_3inv]; dsimp only [ce3B_S]
    rw [haarProd_real_coordBall, Padic.natCard_residueField 3]; norm_num
  have hU₁_vol : ce3B_volumeMeasure.measure.real ce3B_chart1.source = 3 := by
    have h := overlapPrimeMeasure_chart1_real 3 3 ce3B_S ce3B_a ce3B_hP (3⁻¹) ce3B_coeff_ne_zero
    have hrhs : (TauCeti.normalizedAbsoluteValue (ℚ_[3]) (3⁻¹ : ℚ_[3]) : ℝ) *
        ((haarProd (ℚ_[3]) 1).real ce3B_S + ((3 - 1 : ℕ) : ℝ) / (3 : ℕ)) = 3 := by
      rw [ce3B_abs_3inv]; dsimp only [ce3B_S]
      rw [haarProd_real_coordBall, Padic.natCard_residueField 3]; norm_num
    rw [hrhs] at h; change (overlapPrimeRawMeasure 3 3 (3⁻¹)).real ce3B_chart1.source = 3
    dsimp only [ce3B_chart1]; exact h
  have hU1_ball := eqAtlas_chart_source_isAtlasBall (ℚ_[3]) 𝒜 rfl (1 : Fin 2) ce3B_props.1
  have hI₀_join : ∀ y ∈ I₀, CommonBallExists (ℚ_[3]) 𝒜 z y ∧
      pointJoin (ℚ_[3]) 𝒜 z y = ce3B_chart1.source := by
    rintro y ⟨w, hw, rfl⟩
    have hy1 : d₀.symm w ∈ ce3B_chart1.source :=
      Or.inl ⟨disjointPolydiscChart_symm_fst (ℚ_[3]) 3 1 0 w, by
        rwa [d₀.right_inv ((disjointPolydiscChart_target (ℚ_[3]) 3 1 0).symm ▸ ce3B_S_sub hw)]⟩
    have hcz : ce3B_chart1 z = fun _ ↦ 1 := by
      have hz1 : z.1 ≠ 0 := by decide
      change (if z.1 = 0 then d₀ z else
        fun j ↦ ce3B_a z.1 j + (3 : ℚ_[3]) * (z.2 j : ℚ_[3])) = fun _ ↦ 1
      ext j; simp [hz1, ce3B_a, z]
    have hcy : ce3B_chart1 (d₀.symm w) = w := by
      rw [ce3B_props.2.2.1 _ hy1 (disjointPolydiscChart_symm_fst (ℚ_[3]) 3 1 0 w),
        d₀.right_inv ((disjointPolydiscChart_target (ℚ_[3]) 3 1 0).symm ▸ ce3B_S_sub hw)]
    refine eqAtlas_pointJoin_eq_source (ℚ_[3]) 𝒜 rfl (1 : Fin 2) hU1_ball ce3B_props.1
      (Or.inr (by decide)) hy1 (fun k hk ↦ by
        rcases fin2_eq_zero_or_eq_one k with rfl | rfl <;>
          [exact Or.inl hz_not0; exact absurd rfl hk])
      fun hd ↦ by
        change ce3B_chart1 z 0 - ce3B_chart1 (d₀.symm w) 0 ∈ _ at hd; rw [hcz, hcy] at hd
        have h1 := UnitaryDoubling.add_mem_valBall hd (by simpa [ce3B_S] using hw 0)
        rw [sub_add_cancel] at h1; exact padic3_one_not_mem_ball1 h1
  have hD₀_not : ∀ y ∈ D₀, ¬ CommonBallExists (ℚ_[3]) 𝒜 z y := by
    rintro y ⟨hy0, hy_notI⟩ ⟨_, _, ⟨_, k, _, hsub, rfl⟩, ⟨_, hzb, hz_eq⟩, ⟨_, hyb, hy_eq⟩⟩
    rcases fin2_eq_zero_or_eq_one k with rfl | rfl
    · exact hz_not0 (hz_eq ▸ (𝒜.chart (0 : Fin 2)).map_target (hsub hzb))
    · rcases (hy_eq ▸ (𝒜.chart (1 : Fin 2)).map_target (hsub hyb) :
          y ∈ ce3B_chart1.source) with ⟨_, hyS⟩ | hyn
      · exact hy_notI ⟨d₀ y, hyS, d₀.left_inv hy0⟩
      · exact hyn (by rwa [disjointPolydiscChart_source] at hy0)
  let g : DisjointPolydisc (ℚ_[3]) 3 1 → ℂ :=
    fun y ↦ (vladimirovZunigaKernel (ℚ_[3]) 𝒜 1 z y : ℂ) * (ψ z - ψ y)
  have hg_I₀ : EqOn g (fun _ ↦ -(3⁻¹ : ℂ)) I₀ := fun y hy ↦ by
    obtain ⟨hc, hj⟩ := hI₀_join y hy; dsimp only [g]
    rw [vladimirovZunigaKernel_of_commonBall (ℚ_[3]) 𝒜 1 hc, hj, hU₁_vol, hψ_I₀ hy, hz_zero]
    push_cast; norm_num
  have hg_D₀ : EqOn g (fun y ↦ -ψ y) D₀ := fun y hy ↦ by
    dsimp only [g]; rw [vladimirovZunigaKernel_of_not_commonBall (ℚ_[3]) 𝒜 1 (hD₀_not y hy),
      Complex.ofReal_one, one_mul, hz_zero, zero_sub]
  have hg_O₁ : EqOn g (fun _ ↦ 0) O₁ := fun y hy ↦ by
    dsimp only [g]; rw [hz_zero, hψ_notB hy.2, sub_self, mul_zero]
  have : IsFiniteMeasure ce3B_volumeMeasure.measure := ce3B_volumeMeasure.isFiniteMeasure
  have hint_ψ : Integrable ψ ce3B_volumeMeasure.measure :=
    ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_I₀ : IntegrableOn g I₀ ce3B_volumeMeasure.measure :=
    (integrableOn_const (hs := measure_ne_top _ _)).congr_fun hg_I₀.symm hI₀_meas
  have hint_D₀ : IntegrableOn g D₀ ce3B_volumeMeasure.measure :=
    hint_ψ.neg.integrableOn.congr_fun hg_D₀.symm hD₀_meas
  have hint_O₁ : IntegrableOn g O₁ ce3B_volumeMeasure.measure :=
    (integrableOn_const (hs := measure_ne_top _ _)).congr_fun hg_O₁.symm hO₁_meas
  have hψ_split : (∫ y in D₀, ψ y ∂ce3B_volumeMeasure.measure) +
      (∫ y in I₀, ψ y ∂ce3B_volumeMeasure.measure) = 0 := by
    rw [← setIntegral_union disjoint_sdiff_self_left hI₀_meas hint_ψ.integrableOn
        hint_ψ.integrableOn, sdiff_union_of_subset hI₀_sub,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hy ↦ hψ_notB hy),
      hψ.integral_eq_zero (ℚ_[3])]
  have hψ_I₀_int : ∫ y in I₀, ψ y ∂ce3B_volumeMeasure.measure = 1 := by
    rw [setIntegral_congr_fun hI₀_meas hψ_I₀, setIntegral_const, Complex.real_smul, hI₀_vol]; simp
  have hpart_D₀ : ∫ y in D₀, g y ∂ce3B_volumeMeasure.measure = 1 := by
    rw [setIntegral_congr_fun hD₀_meas hg_D₀, integral_neg]; linear_combination -hψ_split +
      hψ_I₀_int
  have hpart_I₀ : ∫ y in I₀, g y ∂ce3B_volumeMeasure.measure = -(3⁻¹ : ℂ) := by
    rw [setIntegral_congr_fun hI₀_meas hg_I₀, setIntegral_const, Complex.real_smul, hI₀_vol]; simp
  have hop : vladimirovZunigaOp (ℚ_[3]) 𝒜 1 ψ z = ((2 / 3 : ℝ) : ℂ) * ψ p₀ := by
    have huniv : (Set.univ : Set (DisjointPolydisc (ℚ_[3]) 3 1)) = (D₀ ∪ I₀) ∪ O₁ := by
      ext y; by_cases hy : y ∈ d₀.source <;> simp [D₀, O₁, hy]
    have hdisj_DO : Disjoint (D₀ ∪ I₀) O₁ :=
      Set.disjoint_left.mpr fun _ hp ho ↦ ho.2 (hp.elim (fun h ↦ h.1) (fun h ↦ hI₀_sub h))
    change ∫ y : DisjointPolydisc (ℚ_[3]) 3 1, g y ∂ce3B_volumeMeasure.measure = _
    rw [← setIntegral_univ, huniv,
      setIntegral_union hdisj_DO hO₁_meas (hint_D₀.union hint_I₀) hint_O₁,
      setIntegral_union disjoint_sdiff_self_left hI₀_meas hint_D₀ hint_I₀, hpart_D₀, hpart_I₀,
      setIntegral_congr_fun hO₁_meas hg_O₁, setIntegral_const, smul_zero, hp₀_one]
    push_cast; norm_num
  refine ⟨hz_zero, hp₀_one, hop, ?_⟩
  rw [hop, hz_zero, mul_zero, hp₀_one, mul_one]; norm_num

end OverlappingCounterexample3B

end Papers.arxiv_2511_20631
