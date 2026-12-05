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

public import Papers.arxiv_2511_20631.EllipticManifold
public import Papers.arxiv_2511_20631.SerreSpectrumCore
public import Papers.arxiv_2511_20631.TateCurveManifold

import Papers.arxiv_2511_20631.PadicCharacter
import Papers.arxiv_2511_20631.SerreSpectrumPolydisc
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Equalising Atlas, Vanishing Serre Invariant, and Spectrum of Tate Elliptic Curves

This module builds on `Papers.arxiv_2511_20631.TateCurveManifold` to formalize the explicit
non-vacuous `EqualisingAtlas`, the vanishing modulo $q - 1$ of the Serre invariant and wavelet
eigenvalues (Corollary 4.6, `SerreNumber.tex`, Section 4.2, lines 630–641) of Bradley and Morán
Ledezma, *Hearing the Serre invariant of a compact $p$-adic analytic manifold*
(`arXiv:2511.20631`), and an unconditional joint non-vacuity witness on `ℚ_[3]`, under standard
Lean axioms:

1. **Topological and Borel instances on $E_{\tilde{q}}(K)$**:
   `tateCurve_t2Space`, `tateCurve_compactSpace`, `tateCurve_borelSpace`,
   `isQAdicRat_tateCurve_univ`, and `serreInvariant_tateCurve_eq_zero`.
2. **Non-vacuous `EqualisingAtlas`, explicit Kozyrev wavelets, and Corollary 4.6**:
   `tateCurveEqualisingAtlas`, `tateCurveEqualisingAtlas_pairwiseDisjoint`,
   `tateCurve_waveletEigenvalue_modEq_zero`, `tateCurve_waveletEigenvalue_forall_modEq_zero`,
   `tateCurveWavelet`, `tateCurveIsKozyrevWavelet`, `tateCurve_largestBall_isAtlasBall`, and
   `tateCurve_waveletEigenvalue_modEq_zero_of_atlas`.
3. **Unconditional joint non-vacuity witness on $\mathbb{Q}_3$**:
   `corollary_4_6_unconditional_witness`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

/-! ### 1. Non-Vacuous `EqualisingAtlas`, Vanishing Serre Invariant, and Corollary 4.6 -/

section TateCurveSerreInvariant

open scoped NormedField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Normalized nontrivially normed field structure on `K`. -/
noncomputable local instance instNormedFieldTateSec3 : NontriviallyNormedField K :=
  TauCeti.normalizedNontriviallyNormedField K

local instance instCompleteSpaceTateSec3 : CompleteSpace K :=
  TauCeti.normalizedNormedField_completeSpace K

local instance instUltrametricDistTateSec3 : IsUltrametricDist K :=
  TauCeti.normalizedNormedField_isUltrametricDist K

local instance instSecondCountableValuationSubringTate : SecondCountableTopology 𝒪[K] :=
  inferInstanceAs (SecondCountableTopology {x : K // x ∈ (𝒪[K] : Set K)})

omit [MeasurableSpace K] [BorelSpace K] in
/-- Transported Hausdorff topology on $E_{\tilde{q}}(K)$. -/
theorem tateCurve_t2Space (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    @T2Space _ (transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)) := by
  let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
  exact (transportHomeomorph (tateCurveEquiv K qtilde hm hqt hϖ)).t2Space

omit [MeasurableSpace K] [BorelSpace K] in
/-- Transported compactness on $E_{\tilde{q}}(K)$. -/
theorem tateCurve_compactSpace (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    @CompactSpace _ (transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)) := by
  let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
  exact (transportHomeomorph (tateCurveEquiv K qtilde hm hqt hϖ)).compactSpace

/-- Transported Borel measurability on $E_{\tilde{q}}(K)$. -/
theorem tateCurve_borelSpace (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    @BorelSpace _ (transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ))
      (transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)) := by
  let e := tateCurveEquiv K qtilde hm hqt hϖ
  let _ := transportTopologicalSpace e
  let _ := transportMeasurableSpace e
  refine ⟨le_antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)⟩
  · have hs' : MeasurableSet[borel (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1)]
        (e ⁻¹' s) := by
      rwa [← BorelSpace.measurable_eq (α := DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1)]
    have hpre : s = (transportHomeomorph e).symm ⁻¹' (e ⁻¹' s) := by
      ext y; simp only [Set.mem_preimage]
      exact iff_of_eq (congrArg (· ∈ s) (Equiv.apply_symm_apply e y).symm)
    rw [hpre]; exact (transportHomeomorph e).symm.continuous.borel_measurable hs'
  · change MeasurableSet (e ⁻¹' s)
    rw [BorelSpace.measurable_eq (α := DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1)]
    exact (transportHomeomorph e).continuous.borel_measurable hs

/-- Transported Hausdorff, compact, and Borel instances on $E_{\tilde{q}}(K)$. -/
theorem tateCurve_instances (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ
    let _ := transportTopologicalSpace e
    let _ := transportMeasurableSpace e
    T2Space
        (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point ∧
      CompactSpace
        (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point ∧
      BorelSpace
        (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point :=
  ⟨tateCurve_t2Space K qtilde hm hqt hϖ, tateCurve_compactSpace K qtilde hm hqt hϖ,
    tateCurve_borelSpace K qtilde hm hqt hϖ⟩

/-- The total analytic volume `(tateCurveVolumeMeasure ...).measure.real Set.univ` is a $q$-adic
rational. -/
theorem isQAdicRat_tateCurve_univ (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    IsQAdicRat K ((tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure.real Set.univ) := by
  intro _ _ _ _
  rw [isQAdicRat_def]
  refine ⟨((m * (Nat.card 𝓀[K] - 1) : ℕ) : ℤ), 1, ?_⟩
  rw [measure_tateCurve_analyticVolume_eq, pow_one, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_one]

omit [MeasurableSpace K] [BorelSpace K] in
/-- Under the canonical algebraic formal-group $p$-adic analytic $1$-manifold structure
(`ellipticPointChartedSpace`), the Serre invariant of the Tate curve $E_{\tilde{q}}(K)$
vanishes modulo $q - 1$ by Theorem 2.2 (`serreInvariant_ellipticCurve_eq`) and Remark 4.7. -/
theorem serreInvariant_tateCurve_ellipticManifold_eq_zero [DecidableEq K] (qtilde : Kˣ)
    {m : ℕ} (hm : 1 ≤ m) (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
    let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
      isIntegral_valuationSubring_tateCurve K qtilde hm hqt
    let _ : WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E :=
      isMinimal_valuationSubring_tateCurve K qtilde hm hqt
    let _ := ellipticPointTopologicalSpace K E
    let _ := ellipticPoint_t2Space K E
    let _ := ellipticPoint_compactSpace K E
    let _ := ellipticPointChartedSpace K E hϖ
    manifoldSerreInvariant K 1 E.toAffine.Point = 0 := by
  dsimp only
  let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
  have : E.IsElliptic := inferInstance
  have : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
    isIntegral_valuationSubring_tateCurve K qtilde hm hqt
  have : WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E :=
    isMinimal_valuationSubring_tateCurve K qtilde hm hqt
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPoint_t2Space K E
  let _ := ellipticPoint_compactSpace K E
  let _ := ellipticPointChartedSpace K E hϖ
  rw [serreInvariant_ellipticCurve_eq K E hϖ, ellipticNonsingularSubgroup_index_eq K E,
    tateCurve_index_nonsingularReduction K qtilde hm hqt,
    tateCurve_card_nonsingularReduction_residue K qtilde hm hqt,
    Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'),
    natCard_residueField_cast_zmod, Nat.cast_one, sub_self, mul_zero]

/-- The Serre invariant of the Tate elliptic curve $E_{\tilde{q}}(K)$ vanishes modulo $q - 1$
(Corollary 4.6, `SerreNumber.tex` lines 630–641, line 633), both on the glued $du/u$ analytic
manifold (`tateCurveChartedSpace`) and on the formal-group algebraic manifold
(`ellipticPointChartedSpace`), matching `measure_tateCurve_eq` and
`serreInvariant_ellipticCurve_eq` (Theorem 2.2). -/
theorem serreInvariant_tateCurve_eq_zero (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (huniv :
      let e := tateCurveEquiv K qtilde hm hqt hϖ
      let _ := transportTopologicalSpace e; let _ := transportMeasurableSpace e
      let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
      let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
      IsQAdicRat K ((tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure.real Set.univ)) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ
    let _ := transportTopologicalSpace e; let _ := tateCurve_t2Space K qtilde hm hqt hϖ
    let _ := tateCurve_compactSpace K qtilde hm hqt hϖ; let _ := transportMeasurableSpace e
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    serreInvariant K (tateCurveVolumeMeasure K qtilde hm hqt hϖ) huniv = 0 ∧
      manifoldSerreInvariant K 1
        (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point =
          0 ∧
      (let _ : DecidableEq K := Classical.decEq K
       let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
       let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
         isIntegral_valuationSubring_tateCurve K qtilde hm hqt
       let _ : WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E :=
         isMinimal_valuationSubring_tateCurve K qtilde hm hqt
       let _ := ellipticPointTopologicalSpace K E
       let _ := ellipticPoint_t2Space K E
       let _ := ellipticPoint_compactSpace K E
       let _ := ellipticPointChartedSpace K E hϖ
       manifoldSerreInvariant K 1 E.toAffine.Point = 0) ∧
      (let _ : DecidableEq K := Classical.decEq K
       let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
       let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
         isIntegral_valuationSubring_tateCurve K qtilde hm hqt
       (tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure.real Set.univ =
         (ellipticCurveVolumeMeasure K E).real Set.univ) := by
  intro _ _ _ _ _ _ _
  let _ := tateCurve_borelSpace K qtilde hm hqt hϖ
  have hvol :
      let _ : DecidableEq K := Classical.decEq K
      let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
      let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
        isIntegral_valuationSubring_tateCurve K qtilde hm hqt
      (tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure.real Set.univ =
        (ellipticCurveVolumeMeasure K E).real Set.univ := by
    intro _ E _
    rw [measure_tateCurve_analyticVolume_eq, measure_tateCurve_eq K qtilde hm hqt]
  have hmeas : (tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure.real Set.univ =
      ((m * (Nat.card 𝓀[K] - 1) : ℕ) : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ 1 := by
    let _ : DecidableEq K := Classical.decEq K
    let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
    let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
      isIntegral_valuationSubring_tateCurve K qtilde hm hqt
    rw [hvol, measure_tateCurve_eq K qtilde hm hqt, pow_one, Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_one]
  have hinv : serreInvariant K (tateCurveVolumeMeasure K qtilde hm hqt hϖ) huniv = 0 := by
    rw [serreInvariant_eq_of_univ_eq K (tateCurveVolumeMeasure K qtilde hm hqt hϖ) huniv
      (m * (Nat.card 𝓀[K] - 1)) 1 hmeas]
    simp
  refine ⟨hinv,
    (serreInvariant_eq_manifoldSerreInvariant K
      (tateCurveVolumeMeasure K qtilde hm hqt hϖ) huniv).symm.trans hinv, ?_, hvol⟩
  let _ : DecidableEq K := Classical.decEq K
  exact serreInvariant_tateCurve_ellipticManifold_eq_zero K qtilde hm hqt hϖ

omit [MeasurableSpace K] [BorelSpace K] in
/-- The transported fundamental-domain charts cover $E_{\tilde{q}}(K)$. -/
theorem tateCurveEqualisingAtlas_iUnion_source (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ
    let _ := transportTopologicalSpace e
    (⋃ i : Fin (m * (Nat.card 𝓀[K] - 1)),
      (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)).source) =
      Set.univ := by
  let e := tateCurveEquiv K qtilde hm hqt hϖ
  let _ := transportTopologicalSpace e
  ext P; simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨(e.symm P).1, ?_⟩
  change e.symm P ∈ (disjointPolydiscChart K _ 1 (e.symm P).1).source
  rw [disjointPolydiscChart_source]; rfl

omit [MeasurableSpace K] [BorelSpace K] in
/-- Distinct chart indices give distinct chart sources in `tateCurveEqualisingAtlas`. -/
theorem tateCurveEqualisingAtlas_distinct_sources (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i j : Fin (m * (Nat.card 𝓀[K] - 1))) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ
    let _ := transportTopologicalSpace e
    (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)).source =
      (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 j)).source →
      i = j := by
  intro e _ hij
  have hmem : e (i, (0 : Fin 1 → 𝒪[K])) ∈
      (transportChart K e (disjointPolydiscChart K _ 1 i)).source := by
    change e.symm (e (i, 0)) ∈ (disjointPolydiscChart K _ 1 i).source
    rw [e.symm_apply_apply, disjointPolydiscChart_source]; rfl
  rw [hij] at hmem
  change e.symm (e (i, (0 : Fin 1 → 𝒪[K]))) ∈ (disjointPolydiscChart K _ 1 j).source at hmem
  rw [e.symm_apply_apply, disjointPolydiscChart_source] at hmem
  exact hmem

omit [MeasurableSpace K] [BorelSpace K] in
/-- Equalising property of the transported fundamental-domain charts on $E_{\tilde{q}}(K)$. -/
theorem tateCurveEqualisingAtlas_equalising (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i j : Fin (m * (Nat.card 𝓀[K] - 1))) (a : Fin 1 → K) (m' : ℤ) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ
    let _ := transportTopologicalSpace e
    coordBall K 1 a m' ⊆
        (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)).target →
      (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)).symm ''
          coordBall K 1 a m' ⊆
        (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 j)).source →
      ∃ b : Fin 1 → K,
        (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 j)) ''
          ((transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)).symm ''
            coordBall K 1 a m') = coordBall K 1 b m' := by
  let N := m * (Nat.card 𝓀[K] - 1)
  intro e _ hsub himg
  have hij : i = j := by
    have hmem := himg (mem_image_of_mem _ (self_mem_coordBall K 1 a m'))
    have h1 : (e.symm ((transportChart K e (disjointPolydiscChart K N 1 i)).symm a)).1 = i := by
      have he1 : (transportChart K e (disjointPolydiscChart K N 1 i)).symm a =
          e ((disjointPolydiscChart K N 1 i).symm a) := rfl
      rw [he1, e.symm_apply_apply]; exact disjointPolydiscChart_symm_fst K N 1 i a
    have h2' : e.symm ((transportChart K e (disjointPolydiscChart K N 1 i)).symm a) ∈
        (disjointPolydiscChart K N 1 j).source := hmem
    rw [disjointPolydiscChart_source] at h2'
    exact h1.symm.trans h2'
  subst hij
  refine ⟨a, ?_⟩
  ext z; simp only [mem_image]
  refine ⟨?_, fun hz ↦ ⟨(transportChart K e (disjointPolydiscChart K N 1 i)).symm z,
    ⟨z, hz, rfl⟩, (transportChart K e (disjointPolydiscChart K N 1 i)).right_inv (hsub hz)⟩⟩
  rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rwa [(transportChart K e (disjointPolydiscChart K N 1 i)).right_inv (hsub hw)]

omit [MeasurableSpace K] [BorelSpace K] in
/-- On each transported chart of $E_{\tilde{q}}(K)$, $|du/u|_K = q^{-1}$ identically. -/
theorem tateCurveEqualisingAtlas_coeff_abs (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : Fin (m * (Nat.card 𝓀[K] - 1))) (a : Fin 1 → K) (m' : ℤ)
    (hsub : coordBall K 1 a m' ⊆
      (transportChart K (tateCurveEquiv K qtilde hm hqt hϖ)
        (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)).target) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ
    let _ := transportTopologicalSpace e
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    ∃ c : ℤ, ∀ z ∈ coordBall K 1 a m',
      (TauCeti.normalizedAbsoluteValue K
        ((tateCurveTopForm K qtilde hm hqt hϖ).coeff
          (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)) z) : ℚ) =
        (Nat.card 𝓀[K] : ℚ) ^ (-c) := by
  let N := m * (Nat.card 𝓀[K] - 1)
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K N 1) := disjointPolydiscChartedSpace K N 1
  let _ : HasGroupoid (DisjointPolydisc K N 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K N 1
  let e := tateCurveEquiv K qtilde hm hqt hϖ
  let _ := transportTopologicalSpace e
  let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
  let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
  refine ⟨1, fun z hz ↦ ?_⟩
  have hz_tgt : z ∈ coordBall K 1 0 0 := (disjointPolydiscChart_target K N 1 i) ▸ hsub hz
  rw [tateCurveTopForm_coeff_transportChart K qtilde hm hqt hϖ i z, tateFundamentalTopForm_coeff,
    tateChartCoeff_abs_eq K hϖ (tateChartResidue K m i) hz_tgt, NNRat.coe_inv, NNRat.coe_natCast,
    zpow_neg_one]

/-- Explicit finite equalising atlas on $E_{\tilde{q}}(K)$ consisting of the
`m * (Nat.card 𝓀[K] - 1)` pairwise-disjoint fundamental-domain charts transported along
`tateCurveEquiv`, on each of which `|du/u|_K = q⁻¹` identically (`c = 1`). -/
@[expose] noncomputable def tateCurveEqualisingAtlas (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    EqualisingAtlas K 1
      (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point
      (tateCurveVolumeMeasure K qtilde hm hqt hϖ) :=
  let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
  let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
  let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
  let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
  { Index := Fin (m * (Nat.card 𝓀[K] - 1))
    fintypeIndex := inferInstance
    nonemptyIndex :=
      Fin.pos_iff_nonempty.mp (mul_pos (by omega) (Nat.sub_pos_of_lt Finite.one_lt_card))
    chart := fun i ↦ transportChart K (tateCurveEquiv K qtilde hm hqt hϖ)
      (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)
    chart_mem_atlas :=
      fun i ↦ ⟨disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i, ⟨i, rfl⟩, rfl⟩
    iUnion_source := tateCurveEqualisingAtlas_iUnion_source K qtilde hm hqt hϖ
    distinct_sources := tateCurveEqualisingAtlas_distinct_sources K qtilde hm hqt hϖ
    equalising_depth := 0
    equalising := fun i j a m' _ hsub himg ↦
      tateCurveEqualisingAtlas_equalising K qtilde hm hqt hϖ i j a m' hsub himg
    coeff_abs_const_on_ball := fun i a m' _ hsub ↦
      tateCurveEqualisingAtlas_coeff_abs K qtilde hm hqt hϖ i a m' hsub }

/-- Chart evaluation lemma for `tateCurveEqualisingAtlas`. -/
theorem tateCurveEqualisingAtlas_chart (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : Fin (m * (Nat.card 𝓀[K] - 1))) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    (tateCurveEqualisingAtlas K qtilde hm hqt hϖ).chart i =
      transportChart K (tateCurveEquiv K qtilde hm hqt hϖ)
        (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i) :=
  rfl

/-- The chart domains of `tateCurveEqualisingAtlas` are pairwise disjoint. -/
theorem tateCurveEqualisingAtlas_pairwiseDisjoint (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    Pairwise (Function.onFun Disjoint fun i : (tateCurveEqualisingAtlas K qtilde hm hqt hϖ).Index ↦
      ((tateCurveEqualisingAtlas K qtilde hm hqt hϖ).chart i).source) := by
  intro _ _ _ _ i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro P hPi hPj
  let i' : Fin (m * (Nat.card 𝓀[K] - 1)) := i
  let j' : Fin (m * (Nat.card 𝓀[K] - 1)) := j
  have h1 : (tateCurveEquiv K qtilde hm hqt hϖ).symm P ∈
      (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i').source := hPi
  have h2 : (tateCurveEquiv K qtilde hm hqt hϖ).symm P ∈
      (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 j').source := hPj
  rw [disjointPolydiscChart_source] at h1 h2
  exact hij (h1.symm.trans h2)

/-- **Corollary 4.6 (`SerreNumber.tex` lines 630–641, pointwise):**
For any equalising atlas `𝒜` on $E_{\tilde{q}}(K)$, any integer exponent $s \in \mathbb{Z}$, and
any Kozyrev wavelet $\psi$ supported in $B \ni x$ with `IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r`,
$\Delta_0^s \psi(x) = \lambda_\psi \psi(x)$ and $\lambda_\psi \equiv 0 \pmod{q - 1}$. -/
theorem tateCurve_waveletEigenvalue_modEq_zero (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ; let _ := transportTopologicalSpace e
    let _ := transportMeasurableSpace e; let ⟨_, _, _⟩ := tateCurve_instances K qtilde hm hqt hϖ
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
    ∀ (𝒜 : EqualisingAtlas K 1 E.toAffine.Point (tateCurveVolumeMeasure K qtilde hm hqt hϖ))
      (s : ℤ) {ψ : LocallyConstant E.toAffine.Point ℂ} {x : E.toAffine.Point}
      {B : Set E.toAffine.Point} (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
      (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer),
      vladimirovZunigaOp K 𝒜 (s : ℝ) ψ x = (waveletEigenvalue K 𝒜 (s : ℝ) x B : ℂ) * ψ x ∧
        qRatMod K (isQAdicRat_waveletEigenvalue K 𝒜 s hψ hU) = 0 := by
  intro e _ _
  rcases tateCurve_instances K qtilde hm hqt hϖ with ⟨_, _, _⟩
  intro 𝒜 s ψ x B hψ r_outer hU
  let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
  let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
  have hmod := waveletEigenvalue_modEq_serreInvariant K 𝒜 s hψ hU
  exact ⟨hmod.1, hmod.2.trans (serreInvariant_tateCurve_eq_zero K qtilde hm hqt hϖ
    (isQAdicRat_tateCurve_univ K qtilde hm hqt hϖ)).2.1⟩

/-- **Corollary 4.6 (`SerreNumber.tex` lines 630–641, global):**
When the chart domains of `𝒜` are pairwise disjoint, $\Delta_0^s \psi(z) = \lambda_\psi \psi(z)$
holds for all $z \in E_{\tilde{q}}(K)$ and $\lambda_\psi \equiv 0 \pmod{q - 1}$. -/
theorem tateCurve_waveletEigenvalue_forall_modEq_zero (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ; let _ := transportTopologicalSpace e
    let _ := transportMeasurableSpace e; let ⟨_, _, _⟩ := tateCurve_instances K qtilde hm hqt hϖ
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
    ∀ (𝒜 : EqualisingAtlas K 1 E.toAffine.Point (tateCurveVolumeMeasure K qtilde hm hqt hϖ))
      (s : ℤ), Pairwise (Function.onFun Disjoint fun i : 𝒜.Index ↦ (𝒜.chart i).source) →
      ∀ {ψ : LocallyConstant E.toAffine.Point ℂ} {x : E.toAffine.Point}
        {B : Set E.toAffine.Point} (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
        (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer),
      (∀ z, vladimirovZunigaOp K 𝒜 (s : ℝ) ψ z =
          (waveletEigenvalue K 𝒜 (s : ℝ) x B : ℂ) * ψ z) ∧
        qRatMod K (isQAdicRat_waveletEigenvalue K 𝒜 s hψ hU) = 0 := by
  intro e _ _
  rcases tateCurve_instances K qtilde hm hqt hϖ with ⟨_, _, _⟩
  intro 𝒜 s hdisj ψ x B hψ r_outer hU
  let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
  let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
  have hmod := waveletEigenvalue_forall_modEq_of_pairwiseDisjoint K 𝒜 s hdisj hψ hU
  exact ⟨hmod.1, hmod.2.trans (serreInvariant_tateCurve_eq_zero K qtilde hm hqt hϖ
    (isQAdicRat_tateCurve_univ K qtilde hm hqt hϖ)).2.1⟩

/-- Explicit Kozyrev wavelet on $E_{\tilde{q}}(K)$ relative to `tateCurveEqualisingAtlas`. -/
@[expose] noncomputable def tateCurveWavelet (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    {χ : AddChar K ℂ} {c : ℤ} (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (d : ℕ) (i₀ : Fin (m * (Nat.card 𝓀[K] - 1))) (j : Fin 1 → 𝓀[K]) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    LocallyConstant
      (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point ℂ :=
  let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
  let _ := tateCurve_t2Space K qtilde hm hqt hϖ
  let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
  let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
  let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
  manifoldKozyrevWavelet K (tateCurveEqualisingAtlas K qtilde hm hqt hϖ) hc (d : ℤ) hϖ i₀ 0
    ((disjointPolydiscChart_target K (m * (Nat.card 𝓀[K] - 1)) 1 i₀).symm ▸
      coordBall_antitone K 1 0 (Int.natCast_nonneg d)) j

/-- Genuine `IsKozyrevWavelet` witness for `tateCurveWavelet` on `tateCurveEqualisingAtlas`. -/
noncomputable def tateCurveIsKozyrevWavelet (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    {χ : AddChar K ℂ} (c : ℤ) (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (hc_nontriv : ∃ x₀ ∈ UnitaryDoubling.valBall K (c - 1), χ x₀ ≠ 1)
    (d : ℕ) (i₀ : Fin (m * (Nat.card 𝓀[K] - 1))) {j : Fin 1 → 𝓀[K]} (hj : j ≠ 0) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurve_t2Space K qtilde hm hqt hϖ
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    let 𝒜 := tateCurveEqualisingAtlas K qtilde hm hqt hϖ
    IsKozyrevWavelet K 𝒜
      (tateCurveWavelet K qtilde hm hqt hϖ hc d i₀ j)
      ((𝒜.chart i₀).symm 0)
      ((𝒜.chart i₀).symm '' coordBall K 1 0 (d : ℤ)) :=
  let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
  let _ := tateCurve_t2Space K qtilde hm hqt hϖ
  let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
  let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
  let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
  { χ := χ
    cond := c
    hc := hc
    hc_nontriv := hc_nontriv
    ϖ := ϖ
    hϖ := hϖ
    chartIdx := i₀
    center := 0
    depth := (d : ℤ)
    depth_ge := Int.natCast_nonneg d
    ball_subset_target :=
      (disjointPolydiscChart_target K (m * (Nat.card 𝓀[K] - 1)) 1 i₀).symm ▸
        coordBall_antitone K 1 0 (Int.natCast_nonneg d)
    freq := j
    freq_ne_zero := hj
    x_eq := rfl
    ball_eq := rfl
    eq_wavelet := rfl }

/-- In `tateCurveEqualisingAtlas`, the largest atlas ball around `(𝒜.chart i₀).symm 0` is the
entire `i₀`-th chart image of depth `0`. -/
theorem tateCurve_largestBall_isAtlasBall (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i₀ : Fin (m * (Nat.card 𝓀[K] - 1))) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    let 𝒜 := tateCurveEqualisingAtlas K qtilde hm hqt hϖ
    IsAtlasBall K 𝒜 (largestBall K 𝒜 ((𝒜.chart i₀).symm 0)) 0 := by
  intro _ _ _ _ 𝒜
  have htgt0 : coordBall K 1 0 0 ⊆ (𝒜.chart i₀).target :=
    (disjointPolydiscChart_target K (m * (Nat.card 𝓀[K] - 1)) 1 i₀).symm ▸ Subset.rfl
  have hU : largestBall K 𝒜 ((𝒜.chart i₀).symm 0) = (𝒜.chart i₀).symm '' coordBall K 1 0 0 := by
    refine Subset.antisymm (fun P hP ↦ ?_) fun P hP ↦ ?_
    · rw [mem_largestBall_iff] at hP
      obtain ⟨B, m', ⟨_, i, a, hsub, rfl⟩, ⟨zx, _, hzx_eq⟩, ⟨zp, hzp, rfl⟩⟩ := hP
      have hfst (k : Fin (m * (Nat.card 𝓀[K] - 1))) (z : Fin 1 → K) :
          ((tateCurveEquiv K qtilde hm hqt hϖ).symm ((𝒜.chart k).symm z)).1 = k := by
        have hch : (𝒜.chart k).symm z =
            tateCurveEquiv K qtilde hm hqt hϖ
              ((disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 k).symm z) := rfl
        rw [hch, Equiv.symm_apply_apply]
        exact disjointPolydiscChart_symm_fst K _ _ _ _
      have hi : i = i₀ := by rw [← hfst i zx, hzx_eq, hfst i₀ 0]
      subst hi
      exact ⟨zp, (disjointPolydiscChart_target K (m * (Nat.card 𝓀[K] - 1)) 1 i) ▸ hsub hzp, rfl⟩
    · rw [mem_largestBall_iff]
      exact ⟨(𝒜.chart i₀).symm '' coordBall K 1 0 0, 0, ⟨le_rfl, i₀, 0, htgt0, rfl⟩,
        ⟨0, self_mem_coordBall K 1 0 0, rfl⟩, hP⟩
  exact hU ▸ ⟨le_rfl, i₀, 0, htgt0, rfl⟩

/-- Concrete **Corollary 4.6** on `tateCurveEqualisingAtlas`: for any integer exponent `s : ℤ`
and any Kozyrev wavelet `ψ` on `tateCurveEqualisingAtlas`,
$\Delta_0^s \psi(z) = \lambda_\psi \psi(z)$ for all $z \in E_{\tilde{q}}(K)$ and
$\lambda_\psi \equiv 0 \pmod{q - 1}$. -/
theorem tateCurve_waveletEigenvalue_modEq_zero_of_atlas (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (s : ℤ) :
    let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
    let e := tateCurveEquiv K qtilde hm hqt hϖ; let _ := transportTopologicalSpace e
    let _ := transportMeasurableSpace e; let ⟨_, _, _⟩ := tateCurve_instances K qtilde hm hqt hϖ
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    let 𝒜 := tateCurveEqualisingAtlas K qtilde hm hqt hϖ
    ∀ {ψ : LocallyConstant E.toAffine.Point ℂ} {x : E.toAffine.Point}
      {B : Set E.toAffine.Point} (hψ : IsKozyrevWavelet K 𝒜 ψ x B) {r_outer : ℤ}
      (hU : IsAtlasBall K 𝒜 (largestBall K 𝒜 x) r_outer),
      (∀ z, vladimirovZunigaOp K 𝒜 (s : ℝ) ψ z =
          (waveletEigenvalue K 𝒜 (s : ℝ) x B : ℂ) * ψ z) ∧
        qRatMod K (isQAdicRat_waveletEigenvalue K 𝒜 s hψ hU) = 0 := by
  intro E e _ _
  rcases tateCurve_instances K qtilde hm hqt hϖ with ⟨_, _, _⟩
  intro ψ x B hψ r_outer hU
  let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
  let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
  exact tateCurve_waveletEigenvalue_forall_modEq_zero K qtilde hm hqt hϖ
    (tateCurveEqualisingAtlas K qtilde hm hqt hϖ) s
    (tateCurveEqualisingAtlas_pairwiseDisjoint K qtilde hm hqt hϖ) hψ hU

end TateCurveSerreInvariant

/-! ### 2. Unconditional Joint Non-Vacuity Witness on `ℚ_[3]` -/

section UnconditionalWitness

/-- Borel measurable space on `ℚ_[3]` used for the unconditional Tate curve witness. -/
noncomputable local instance instMeasurableSpacePadic3Tate : MeasurableSpace ℚ_[3] := borel ℚ_[3]

local instance instBorelSpacePadic3Tate : BorelSpace ℚ_[3] := ⟨rfl⟩

/-- **Unconditional joint non-vacuity witness for Corollary 4.6 and Remark 4.7:**
Over $K = \mathbb{Q}_3$ ($q = 3$, $\tilde{q} = \varpi = 3$, $m = 1$, canonical character
`padicCanonicalAddChar 3`, $s = 2$), there exist a genuine nonzero Kozyrev wavelet
$\psi$ on $E_3(\mathbb{Q}_3)$ (`ψ x ≠ 0`) and an atlas ball `largestBall ... x` such that
jointly with zero extra hypotheses:
1. $\Delta_0^2 \psi(z) = \lambda_\psi \psi(z)$ for all $z \in E_3(\mathbb{Q}_3)$,
2. $\lambda_\psi \equiv 0 \pmod{3 - 1}$,
3. $i(E_3(\mathbb{Q}_3)) = 0 \in \mathrm{ZMod}\ (3 - 1)$,
4. $\mu_\omega(E_3(\mathbb{Q}_3)) = 2 / 3$ (analytic glued $du/u$ volume), and
5. $\mu_E(E_3(\mathbb{Q}_3)) = 2 / 3$ (algebraic Néron differential volume). -/
theorem corollary_4_6_unconditional_witness :
    let _ : DecidableEq ℚ_[3] := Classical.decEq _
    let qtilde : (ℚ_[3])ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    have hqt : TauCeti.normalizedValuation (ℚ_[3]) qtilde = .ofAdd (1 : ℤ) := by
      have hadd : (TauCeti.normalizedValuation (ℚ_[3]) qtilde).toAdd = 1 := by simp [qtilde]
      rw [← ofAdd_toAdd (TauCeti.normalizedValuation (ℚ_[3]) qtilde), hadd]
    let e := tateCurveEquiv (ℚ_[3]) qtilde le_rfl hqt hqt
    let _ := transportTopologicalSpace e; let _ := tateCurve_t2Space (ℚ_[3]) qtilde le_rfl hqt hqt
    let _ := tateCurve_compactSpace (ℚ_[3]) qtilde le_rfl hqt hqt
    let _ := transportMeasurableSpace e; let _ := tateCurve_borelSpace (ℚ_[3]) qtilde le_rfl hqt hqt
    let _ := tateCurveChartedSpace (ℚ_[3]) qtilde le_rfl hqt hqt
    let _ := tateCurve_hasGroupoid (ℚ_[3]) qtilde le_rfl hqt hqt
    let E := @TauCeti.tateCurveAt (ℚ_[3])
      (TauCeti.normalizedNontriviallyNormedField ℚ_[3]).toNormedCommRing
      (TauCeti.normalizedNormedField_completeSpace ℚ_[3])
      (TauCeti.normalizedNormedField_isUltrametricDist ℚ_[3])
      qtilde (norm_tateParam_lt_one (ℚ_[3]) qtilde le_rfl hqt)
    let _ : E.IsElliptic := @TauCeti.isElliptic_tateCurveAt (ℚ_[3])
      (TauCeti.normalizedNontriviallyNormedField ℚ_[3]).toNormedCommRing
      (TauCeti.normalizedNormedField_completeSpace ℚ_[3])
      (TauCeti.normalizedNormedField_isUltrametricDist ℚ_[3]) qtilde _
    let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation ℚ_[3]).valuationSubring E :=
      isIntegral_valuationSubring_tateCurve (ℚ_[3]) qtilde le_rfl hqt
    let 𝒜 := tateCurveEqualisingAtlas (ℚ_[3]) qtilde le_rfl hqt hqt
    ∃ (ψ : LocallyConstant E.toAffine.Point ℂ)
      (x : E.toAffine.Point)
      (B : Set E.toAffine.Point)
      (hψ : IsKozyrevWavelet (ℚ_[3]) 𝒜 ψ x B)
      (hU : IsAtlasBall (ℚ_[3]) 𝒜 (largestBall (ℚ_[3]) 𝒜 x) 0)
      (huniv : IsQAdicRat (ℚ_[3])
        ((tateCurveVolumeMeasure (ℚ_[3]) qtilde le_rfl hqt hqt).measure.real Set.univ)),
      ψ x ≠ 0 ∧
      (∀ z, vladimirovZunigaOp (ℚ_[3]) 𝒜 2 ψ z =
        (waveletEigenvalue (ℚ_[3]) 𝒜 2 x B : ℂ) * ψ z) ∧
      qRatMod (ℚ_[3]) (isQAdicRat_waveletEigenvalue (ℚ_[3]) 𝒜 2 hψ hU) = 0 ∧
      serreInvariant (ℚ_[3]) (tateCurveVolumeMeasure (ℚ_[3]) qtilde le_rfl hqt hqt) huniv = 0 ∧
      (tateCurveVolumeMeasure (ℚ_[3]) qtilde le_rfl hqt hqt).measure.real Set.univ = 2 / 3 ∧
      (ellipticCurveVolumeMeasure (ℚ_[3]) E).real Set.univ = 2 / 3 := by
  intro _ qtilde hqt _ _ _ _ _ _ _ _ E _ _ 𝒜
  have hc := (padicCanonicalAddChar_conductor_zero 3).1
  have hc_nontriv := (padicCanonicalAddChar_conductor_zero 3).2
  let i₀ : Fin (1 * (Nat.card 𝓀[ℚ_[3]] - 1)) :=
    ⟨0, mul_pos Nat.one_pos (Nat.sub_pos_of_lt Finite.one_lt_card)⟩
  let j : Fin 1 → 𝓀[ℚ_[3]] := fun _ ↦ 1
  have hj : j ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  let ψ := tateCurveWavelet (ℚ_[3]) qtilde le_rfl hqt hqt hc 1 i₀ j
  let x := (𝒜.chart i₀).symm 0
  let B := (𝒜.chart i₀).symm '' coordBall (ℚ_[3]) 1 0 (1 : ℤ)
  let hψ := tateCurveIsKozyrevWavelet (ℚ_[3]) qtilde le_rfl hqt hqt 0 hc hc_nontriv 1 i₀ hj
  let hU := tateCurve_largestBall_isAtlasBall (ℚ_[3]) qtilde le_rfl hqt hqt i₀
  let huniv := isQAdicRat_tateCurve_univ (ℚ_[3]) qtilde le_rfl hqt hqt
  have hspec := tateCurve_waveletEigenvalue_modEq_zero_of_atlas
    (ℚ_[3]) qtilde le_rfl hqt hqt 2 hψ hU
  have hserre := (serreInvariant_tateCurve_eq_zero (ℚ_[3]) qtilde le_rfl hqt hqt huniv).1
  have hvol_ana : (tateCurveVolumeMeasure (ℚ_[3]) qtilde le_rfl hqt hqt).measure.real Set.univ =
      2 / 3 := by
    rw [measure_tateCurve_analyticVolume_eq, Padic.natCard_residueField 3]; norm_num
  have hvol_alg : (ellipticCurveVolumeMeasure (ℚ_[3]) E).real Set.univ = 2 / 3 := by
    rw [measure_tateCurve_eq (ℚ_[3]) qtilde le_rfl hqt, Padic.natCard_residueField 3]; norm_num
  exact ⟨ψ, x, B, hψ, hU, huniv, hψ.apply_center_ne_zero (ℚ_[3]), hspec.1, hspec.2,
    hserre, hvol_ana, hvol_alg⟩

end UnconditionalWitness

end Papers.arxiv_2511_20631
