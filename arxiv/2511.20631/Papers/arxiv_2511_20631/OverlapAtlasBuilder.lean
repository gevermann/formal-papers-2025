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

public import Papers.arxiv_2511_20631.AnalyticTransition
public import Papers.arxiv_2511_20631.SerreSpectrumPolydisc
public import TauCeti.NumberTheory.LocalField.Padic

/-!
# Overlapping Connected-Nerve Equalising Atlas Builders

This module provides builder infrastructure for two-chart overlapping connected-nerve equalising
atlases on `DisjointPolydisc K r 1` ($r \ge 1$) over nonarchimedean local fields, supporting the
boundary-hypothesis counterexamples documented in `Papers/arxiv_2511_20631/README.md`
(`## Formalization Notes`, `arXiv:2511.20631`, `SerreNumber.tex`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20631.haarProd_image_affine_one`: affine scaling of `haarProd K 1`.
* `Papers.arxiv_2511_20631.overlapChartedSpace`,
  `Papers.arxiv_2511_20631.overlapHasGroupoid`,
  `Papers.arxiv_2511_20631.overlapConstTopForm`,
  `Papers.arxiv_2511_20631.overlapEqualisingAtlas`: generic two-chart analytic equalising atlas
  builder on `DisjointPolydisc K r 1`.
* `Papers.arxiv_2511_20631.overlapPrimeChart1`,
  `Papers.arxiv_2511_20631.overlapPrimeVolumeMeasure`,
  `Papers.arxiv_2511_20631.overlapPrime_nerveConnected`: $p$-adic partition chart, analytic
  volume measure, and connected-nerve builder over `ℚ_[p]`.
-/

public section

namespace Papers.arxiv_2511_20631

open PaperLib
open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

/-- Affine transformation `z ↦ a + c • z` scales `haarProd K 1` by `|c|_K`. -/
theorem haarProd_image_affine_one {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (a : Fin 1 → K) {c : K} (hc : c ≠ 0) (s : Set (Fin 1 → K)) :
    (haarProd K 1) ((fun z : Fin 1 → K ↦ fun j ↦ a j + c * z j) '' s) =
      ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K c) * haarProd K 1 s := by
  let L : (Fin 1 → K) ≃ₗ[K] (Fin 1 → K) :=
    { toFun := fun z j ↦ c * z j, invFun := fun z j ↦ z j / c
      left_inv := fun z ↦ funext fun j ↦ mul_div_cancel_left₀ (z j) hc
      right_inv := fun z ↦ funext fun j ↦ mul_div_cancel₀ (z j) hc
      map_add' := fun x y ↦ funext fun j ↦ mul_add c (x j) (y j)
      map_smul' := fun r x ↦ funext fun j ↦ by simp [mul_left_comm] }
  have himg : (fun z : Fin 1 → K ↦ fun j ↦ a j + c * z j) '' s = a +ᵥ (L '' s) := by
    ext w; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ ⟨L z, ⟨z, hz, rfl⟩, funext fun j ↦ congrFun hzw j⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hzw⟩ ↦ ⟨z, hz, funext fun j ↦ congrFun hzw j⟩⟩
  have hdet : (L : (Fin 1 → K) →ₗ[K] (Fin 1 → K)).toMatrix'.det = c := by
    rw [Matrix.det_fin_one, LinearMap.toMatrix'_apply]; simp [L]
  have _ : (haarProd K 1).IsAddHaarMeasure := LocalField.isAddHaarMeasure_haarProd K 1
  rw [himg, measure_vadd, LocalField.haarProd_image_linearEquiv K L s, hdet]

theorem padic_abs_prime (p : ℕ) [Fact (Nat.Prime p)] :
    (TauCeti.normalizedAbsoluteValue (ℚ_[p]) (p : ℚ_[p]) : ℝ) = 1 / p := by
  have h1 : ((TauCeti.normalizedAbsoluteValue (ℚ_[p]) (p : ℚ_[p]) : NNReal) : ℝ) =
      ((‖(p : ℚ_[p])‖₊ : NNReal) : ℝ) :=
    congrArg ((↑) : NNReal → ℝ) (Padic.normalizedAbsoluteValue_eq_nnnorm p p)
  rwa [coe_nnNorm, Padic.norm_p, ← one_div] at h1

theorem padic_uniformizer_val (p : ℕ) [Fact (Nat.Prime p)] :
    TauCeti.normalizedValuation (ℚ_[p])
        (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)) =
      .ofAdd 1 := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  exact (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd (by
    simpa using Padic.toAdd_normalizedValuation_mk0_natCast_pow p 1 (pow_ne_zero 1 hp)))

theorem padic_one_not_mem_ball1 (p : ℕ) [Fact (Nat.Prime p)] :
    (1 : ℚ_[p]) ∉ UnitaryDoubling.valBall (ℚ_[p]) 1 := fun h ↦ by
  have h1 := LocalField.mem_valBall_iff_normalizedAbsoluteValue_le.mp h
  simp only [AbsoluteValue.map_one, zpow_neg, zpow_one, Padic.natCard_residueField p] at h1
  have hp1 : (1 : ℚ) < p := Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt
  have hle : (1 : ℚ) ≤ ((p : ℕ) : ℚ)⁻¹ := by exact_mod_cast NNRat.coe_le_coe.mpr h1
  rw [le_inv_comm₀ zero_lt_one (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos),
    inv_one] at hle
  linarith

theorem padic_div_prime_mem (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 1 → ℚ_[p])
    {z : Fin 1 → ℚ_[p]} (hz : z ∈ coordBall (ℚ_[p]) 1 a 1) :
    (fun j : Fin 1 ↦ (z j - a j) / p) ∈ coordBall (ℚ_[p]) 1 0 0 := fun j ↦ by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hzj : z j - a j ∈ UnitaryDoubling.valBall (ℚ_[p]) 1 := hz j
  rw [UnitaryDoubling.valBall_eq_smul_integer
    ((TauCeti.isUniformizer_def _).mpr (padic_uniformizer_val p)) 1, mem_smul_set] at hzj
  obtain ⟨u, hu, huv⟩ := hzj; rw [smul_eq_mul, zpow_one, Units.val_mk0] at huv; dsimp only
  rwa [Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero, ← huv, mul_div_cancel_left₀ _ hp]

theorem padic_mul_prime_mem (p : ℕ) [Fact (Nat.Prime p)] (a : Fin 1 → ℚ_[p])
    {z : Fin 1 → ℚ_[p]} (hz : z ∈ coordBall (ℚ_[p]) 1 0 0) :
    (fun j : Fin 1 ↦ a j + (p : ℚ_[p]) * z j) ∈ coordBall (ℚ_[p]) 1 a 1 := fun j ↦ by
  have hzj : z j ∈ 𝒪[ℚ_[p]] := by
    have h0 := hz j; rwa [Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero] at h0
  rw [UnitaryDoubling.valBall_eq_smul_integer
    ((TauCeti.isUniformizer_def _).mpr (padic_uniformizer_val p)) 1, mem_smul_set]
  exact ⟨z j, hzj, by simp [smul_eq_mul]⟩

theorem dChart_source_image {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (r n : ℕ) (i : Fin r) :
    (disjointPolydiscChart K r n i).source =
      (disjointPolydiscChart K r n i).symm '' coordBall K n 0 0 := by
  ext p; simp only [mem_image]
  exact ⟨fun hp ↦ ⟨disjointPolydiscChart K r n i p,
      (disjointPolydiscChart_target K r n i) ▸ (disjointPolydiscChart K r n i).map_source hp,
      (disjointPolydiscChart K r n i).left_inv hp⟩,
    fun ⟨z, hz, hp⟩ ↦ hp ▸ (disjointPolydiscChart K r n i).map_target
      ((disjointPolydiscChart_target K r n i).symm ▸ hz)⟩

theorem dChart_map_apply {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (r n : ℕ) (i : Fin r) {S : Set (DisjointPolydisc K r n)} (hS : MeasurableSet S) :
    Measure.map (disjointPolydiscChart K r n i).symm
        ((haarProd K n).restrict (coordBall K n 0 0)) S =
      haarProd K n (disjointPolydiscChart K r n i ''
        (S ∩ (disjointPolydiscChart K r n i).source)) := by
  let d := disjointPolydiscChart K r n i
  have himg : d.symm ⁻¹' S ∩ coordBall K n 0 0 = d '' (S ∩ d.source) := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_image]
    exact ⟨fun ⟨hzS, hz0⟩ ↦ ⟨d.symm z, ⟨hzS, d.map_target
        ((disjointPolydiscChart_target K r n i).symm ▸ hz0)⟩,
        d.right_inv ((disjointPolydiscChart_target K r n i).symm ▸ hz0)⟩,
      fun ⟨p, ⟨hpS, hps⟩, hpz⟩ ↦ hpz ▸ ⟨by rwa [d.left_inv hps],
        (disjointPolydiscChart_target K r n i) ▸ d.map_source hps⟩⟩
  rw [Measure.map_apply (measurable_disjointPolydiscChart_symm K r n i) hS,
    Measure.restrict_apply (measurable_disjointPolydiscChart_symm K r n i hS), himg]

lemma dChart_symm_mem_image_iff {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {r n : ℕ} {i : Fin r} {s : Set (Fin n → K)}
    (hs : s ⊆ coordBall K n 0 0) {z : Fin n → K} (hz : z ∈ coordBall K n 0 0) :
    (disjointPolydiscChart K r n i).symm z ∈
      (disjointPolydiscChart K r n i).symm '' s ↔ z ∈ s := by
  refine ⟨fun ⟨w, hws, hwz⟩ ↦ ?_, fun hzs ↦ ⟨z, hzs, rfl⟩⟩
  have h := congrArg (disjointPolydiscChart K r n i) hwz
  rw [(disjointPolydiscChart K r n i).right_inv ((disjointPolydiscChart_target K r n i).symm ▸
    hs hws), (disjointPolydiscChart K r n i).right_inv
      ((disjointPolydiscChart_target K r n i).symm ▸ hz), eq_comm] at h
  exact h ▸ hws

theorem dChart_image_source {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (r n : ℕ) (i : Fin r) :
    disjointPolydiscChart K r n i '' (disjointPolydiscChart K r n i).source =
      coordBall K n 0 0 := by
  ext z; simp only [mem_image]
  exact ⟨fun ⟨p, hp, hpz⟩ ↦ hpz ▸ ((disjointPolydiscChart_target K r n i) ▸
      (disjointPolydiscChart K r n i).map_source hp),
    fun hz ↦ ⟨(disjointPolydiscChart K r n i).symm z,
      (disjointPolydiscChart K r n i).map_target ((disjointPolydiscChart_target K r n i).symm ▸ hz),
      (disjointPolydiscChart K r n i).right_inv
        ((disjointPolydiscChart_target K r n i).symm ▸ hz)⟩⟩

theorem openPartialHomeomorph_measurableSet_image {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  have himg : e '' s = e.target ∩ e.symm ⁻¹' s := by
    ext y; simp only [mem_image, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨e.map_source (hsub hx), by rwa [e.left_inv (hsub hx)]⟩,
      fun ⟨hy, hys⟩ ↦ ⟨e.symm y, hys, e.right_inv hy⟩⟩
  have hsub_eq : ((↑) : e.target → Y) '' ((e.target.domRestrict e.symm) ⁻¹' s) =
      e.target ∩ e.symm ⁻¹' s := by
    ext y; simp only [mem_image, mem_preimage, mem_inter_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x.2, hx⟩, fun ⟨hy, hys⟩ ↦ ⟨⟨y, hy⟩, hys, rfl⟩⟩
  rw [himg, ← hsub_eq]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr
    ((continuousOn_iff_continuous_domRestrict.mp e.continuousOn_invFun).measurable hs)

section OverlapAtlasBuilder

lemma fin2_eq_zero_or_eq_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (r : ℕ) [NeZero r]
  (c₁ : OpenPartialHomeomorph (DisjointPolydisc K r 1) (Fin 1 → K))

/-- Two-chart `ChartedSpace (Fin 1 → K)` structure on `DisjointPolydisc K r 1` built from the
zeroth canonical chart and an overlapping chart `c₁`. -/
@[expose, instance_reducible] noncomputable def overlapChartedSpace
    (hc₁ : c₁.target = coordBall K 1 0 0 ∧ (∀ i : Fin r, i ≠ 0 → ∀ v, (i, v) ∈ c₁.source) ∧
      (∀ p ∈ c₁.source, p.1 = 0 → c₁ p = disjointPolydiscChart K r 1 0 p) ∧
      (∀ z, c₁.symm z ∈ (disjointPolydiscChart K r 1 0).source →
        c₁.symm z = (disjointPolydiscChart K r 1 0).symm z)) :
    ChartedSpace (Fin 1 → K) (DisjointPolydisc K r 1) where
  atlas := Set.range ![disjointPolydiscChart K r 1 0, c₁]
  chartAt p := if p.1 = 0 then disjointPolydiscChart K r 1 0 else c₁
  mem_chart_source p := by
    rcases p with ⟨i, v⟩
    by_cases hi : i = 0
    · subst hi; simp only [ite_true]; rw [disjointPolydiscChart_source]; rfl
    · simp only [hi, ite_false]; exact hc₁.2.1 i hi v
  chart_mem_atlas p := by
    by_cases hp : p.1 = 0 <;> [exact ⟨0, by simp [hp]⟩; exact ⟨1, by simp [hp]⟩]

theorem overlap_trans_eqOn_id
    (hc₁ : c₁.target = coordBall K 1 0 0 ∧ (∀ i : Fin r, i ≠ 0 → ∀ v, (i, v) ∈ c₁.source) ∧
      (∀ p ∈ c₁.source, p.1 = 0 → c₁ p = disjointPolydiscChart K r 1 0 p) ∧
      (∀ z, c₁.symm z ∈ (disjointPolydiscChart K r 1 0).source →
        c₁.symm z = (disjointPolydiscChart K r 1 0).symm z))
    (i j : Fin 2) (z : Fin 1 → K) (h1 : z ∈ (![disjointPolydiscChart K r 1 0, c₁] i).target)
    (h2 : (![disjointPolydiscChart K r 1 0, c₁] i).symm z ∈
      (![disjointPolydiscChart K r 1 0, c₁] j).source) :
    (![disjointPolydiscChart K r 1 0, c₁] j)
      ((![disjointPolydiscChart K r 1 0, c₁] i).symm z) = z := by
  rcases fin2_eq_zero_or_eq_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one j with rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
  · exact (disjointPolydiscChart K r 1 0).right_inv h1
  · rw [hc₁.2.2.1 _ h2 (disjointPolydiscChart_symm_fst K r 1 0 z)]
    exact (disjointPolydiscChart K r 1 0).right_inv h1
  · rw [hc₁.2.2.2 z h2]
    exact (disjointPolydiscChart K r 1 0).right_inv
      ((disjointPolydiscChart_target K r 1 0).symm ▸ (hc₁.1 ▸ h1))
  · exact c₁.right_inv h1

theorem overlapHasGroupoid
    (hc₁ : c₁.target = coordBall K 1 0 0 ∧ (∀ i : Fin r, i ≠ 0 → ∀ v, (i, v) ∈ c₁.source) ∧
      (∀ p ∈ c₁.source, p.1 = 0 → c₁ p = disjointPolydiscChart K r 1 0 p) ∧
      (∀ z, c₁.symm z ∈ (disjointPolydiscChart K r 1 0).source →
        c₁.symm z = (disjointPolydiscChart K r 1 0).symm z)) :
    @HasGroupoid (Fin 1 → K) _ (DisjointPolydisc K r 1) _
      (overlapChartedSpace K r c₁ hc₁) (analyticGroupoid K 1) := by
  let _ := overlapChartedSpace K r c₁ hc₁
  refine ⟨fun {e₁ e₂} ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩; subst hi hj
  have htr : ∀ z ∈ ((![disjointPolydiscChart K r 1 0, c₁] i).symm ≫ₕ
      ![disjointPolydiscChart K r 1 0, c₁] j).source,
      ((![disjointPolydiscChart K r 1 0, c₁] i).symm ≫ₕ
        ![disjointPolydiscChart K r 1 0, c₁] j) z = z :=
    fun z hz ↦ overlap_trans_eqOn_id K r c₁ hc₁ i j z hz.1 hz.2
  exact (mem_analyticGroupoid_iff K).mpr
    ⟨isPadicAnalyticOn_of_eqOn_id K (_ ≫ₕ _).open_source htr,
     isPadicAnalyticOn_of_eqOn_id K (_ ≫ₕ _).open_target fun z hz ↦
      (htr _ ((_ ≫ₕ _).map_target hz)).symm.trans ((_ ≫ₕ _).right_inv hz)⟩

/-- Constant nowhere-vanishing analytic top form with coefficient `coeffVal` on
`overlapChartedSpace K r c₁ hc₁`. -/
@[expose]
noncomputable def overlapConstTopForm
    (hc₁ : c₁.target = coordBall K 1 0 0 ∧ (∀ i : Fin r, i ≠ 0 → ∀ v, (i, v) ∈ c₁.source) ∧
      (∀ p ∈ c₁.source, p.1 = 0 → c₁ p = disjointPolydiscChart K r 1 0 p) ∧
      (∀ z, c₁.symm z ∈ (disjointPolydiscChart K r 1 0).source →
        c₁.symm z = (disjointPolydiscChart K r 1 0).symm z))
    (coeffVal : K) (hval : coeffVal ≠ 0) :
    @NowhereVanishingAnalyticForm K _ _ _ _ 1 (DisjointPolydisc K r 1) _
      (overlapChartedSpace K r c₁ hc₁) (overlapHasGroupoid K r c₁ hc₁) :=
  let _ := overlapChartedSpace K r c₁ hc₁; let _ := overlapHasGroupoid K r c₁ hc₁
  { coeff := fun _ _ ↦ coeffVal
    analyticOn_coeff := fun e _ ↦ analyticOnNhd_const_localField K coeffVal e.target
    coeff_ne_zero := fun _ _ _ _ ↦ hval
    cocycle := fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ z hz ↦ by
      subst hi hj
      have hev : (↑((![disjointPolydiscChart K r 1 0, c₁] i).symm ≫ₕ
          ![disjointPolydiscChart K r 1 0, c₁] j) : (Fin 1 → K) → Fin 1 → K) =ᶠ[𝓝 z] id :=
        Filter.eventuallyEq_of_mem ((_ ≫ₕ _).open_source.mem_nhds hz) fun w hw ↦
          overlap_trans_eqOn_id K r c₁ hc₁ i j w hw.1 hw.2
      dsimp only; rw [fderiv_det_eq_one_of_eventuallyEq_id K hev, mul_one] }

/-- Equalising atlas of depth `0` on `DisjointPolydisc K r 1` formed by the zeroth canonical
chart and `c₁`, equipped with the constant top form of coefficient `coeffVal`. -/
@[expose]
noncomputable def overlapEqualisingAtlas [MeasurableSpace K] [BorelSpace K]
    (hc₁ : c₁.target = coordBall K 1 0 0 ∧ (∀ i : Fin r, i ≠ 0 → ∀ v, (i, v) ∈ c₁.source) ∧
      (∀ p ∈ c₁.source, p.1 = 0 → c₁ p = disjointPolydiscChart K r 1 0 p) ∧
      (∀ z, c₁.symm z ∈ (disjointPolydiscChart K r 1 0).source →
        c₁.symm z = (disjointPolydiscChart K r 1 0).symm z))
    (hdistinct : (disjointPolydiscChart K r 1 0).source ≠ c₁.source)
    (coeffVal : K) (hval : coeffVal ≠ 0) (cExp : ℤ)
    (hcExp : (TauCeti.normalizedAbsoluteValue K coeffVal : ℚ) = (Nat.card 𝓀[K] : ℚ) ^ (-cExp))
    (μω : @AnalyticVolumeMeasure K _ _ _ _ _ _ 1 (DisjointPolydisc K r 1) _ _
      (overlapChartedSpace K r c₁ hc₁) (overlapHasGroupoid K r c₁ hc₁)
      (overlapConstTopForm K r c₁ hc₁ coeffVal hval)) :
    @EqualisingAtlas K _ _ _ _ _ _ 1 (DisjointPolydisc K r 1) _ _
      (overlapChartedSpace K r c₁ hc₁) (overlapHasGroupoid K r c₁ hc₁)
      (overlapConstTopForm K r c₁ hc₁ coeffVal hval) μω :=
  let _ := overlapChartedSpace K r c₁ hc₁; let _ := overlapHasGroupoid K r c₁ hc₁
  { Index := Fin 2, fintypeIndex := inferInstance, nonemptyIndex := ⟨0⟩
    chart := ![disjointPolydiscChart K r 1 0, c₁], chart_mem_atlas := fun i ↦ ⟨i, rfl⟩
    iUnion_source := Subset.antisymm (subset_univ _) fun ⟨i, v⟩ _ ↦ by
      by_cases hi : i = 0
      · subst hi; exact mem_iUnion.mpr ⟨0, (disjointPolydiscChart_source K r 1 0).symm ▸ rfl⟩
      · exact mem_iUnion.mpr ⟨1, hc₁.2.1 i hi v⟩
    distinct_sources := fun i j hij ↦ by
      rcases fin2_eq_zero_or_eq_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_eq_one j with rfl | rfl <;>
        first | rfl | exact absurd hij hdistinct | exact absurd hij.symm hdistinct
    equalising_depth := 0
    equalising := fun i j a m _ hsub himg ↦ ⟨a, by
      ext z; simp only [mem_image]
      refine ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by
          rwa [← h, overlap_trans_eqOn_id K r c₁ hc₁ i j w (hsub hw) (himg ⟨w, hw, rfl⟩)],
        fun hz ↦ ⟨(![disjointPolydiscChart K r 1 0, c₁] i).symm z, ⟨z, hz, rfl⟩,
          overlap_trans_eqOn_id K r c₁ hc₁ i j z (hsub hz) (himg ⟨z, hz, rfl⟩)⟩⟩⟩
    coeff_abs_const_on_ball := fun _ _ _ _ _ ↦ ⟨cExp, fun _ _ ↦ hcExp⟩ }

lemma eqAtlas_diff_mem_of_ball [MeasurableSpace K] [BorelSpace K] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)] {ω : NowhereVanishingAnalyticForm K n X}
    {μω : AnalyticVolumeMeasure K ω} (𝒜 : EqualisingAtlas K n X μω) (i : 𝒜.Index)
    (b : Fin n → K) (m : ℤ) {x y : X}
    (hx : x ∈ (𝒜.chart i).symm '' coordBall K n b m)
    (hy : y ∈ (𝒜.chart i).symm '' coordBall K n b m)
    (hsub : coordBall K n b m ⊆ (𝒜.chart i).target) :
    ∀ j : Fin n, 𝒜.chart i x j - 𝒜.chart i y j ∈ UnitaryDoubling.valBall K m := by
  obtain ⟨zx, hzx, hzx_eq⟩ := hx; obtain ⟨zy, hzy, hzy_eq⟩ := hy
  have hcx := congrArg (𝒜.chart i) hzx_eq; rw [(𝒜.chart i).right_inv (hsub hzx)] at hcx
  have hcy := congrArg (𝒜.chart i) hzy_eq; rw [(𝒜.chart i).right_inv (hsub hzy)] at hcy
  intro j; rw [← hcx, ← hcy]
  simpa using UnitaryDoubling.add_mem_valBall (hzx j) (UnitaryDoubling.neg_mem_valBall (hzy j))

lemma eqAtlas_coordBall_subset_of_mem [MeasurableSpace K] [BorelSpace K] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)] {ω : NowhereVanishingAnalyticForm K n X}
    {μω : AnalyticVolumeMeasure K ω} (𝒜 : EqualisingAtlas K n X μω) (i : 𝒜.Index)
    (b : Fin n → K) {m' m₀ : ℤ} {x : X} (hsub : coordBall K n b m' ⊆ (𝒜.chart i).target)
    (hx : x ∈ (𝒜.chart i).symm '' coordBall K n b m') (hm : m' ≤ m₀) :
    coordBall K n (𝒜.chart i x) m₀ ⊆ coordBall K n b m' := by
  obtain ⟨zx, hzx, hzx_eq⟩ := hx
  have h := congrArg (𝒜.chart i) hzx_eq; rw [(𝒜.chart i).right_inv (hsub hzx)] at h
  exact (coordBall_antitone K n _ hm).trans_eq (LocalField.coordBall_eq_of_mem K (h ▸ hzx)).symm

lemma eqAtlas_pointJoin_eq_source [MeasurableSpace K] [BorelSpace K] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (Fin 1 → K) X]
    [HasGroupoid X (analyticGroupoid K 1)] {ω : NowhereVanishingAnalyticForm K 1 X}
    {μω : AnalyticVolumeMeasure K ω} (𝒜 : EqualisingAtlas K 1 X μω)
    (heq0 : 𝒜.equalising_depth = 0) (i : 𝒜.Index) (hUi : IsAtlasBall K 𝒜 (𝒜.chart i).source 0)
    (hT : (𝒜.chart i).target = coordBall K 1 0 0) {x y : X}
    (hx : x ∈ (𝒜.chart i).source) (hy : y ∈ (𝒜.chart i).source)
    (honly : ∀ k : 𝒜.Index, k ≠ i → x ∉ (𝒜.chart k).source ∨ y ∉ (𝒜.chart k).source)
    (hfar : 𝒜.chart i x 0 - 𝒜.chart i y 0 ∉ UnitaryDoubling.valBall K 1) :
    CommonBallExists K 𝒜 x y ∧ pointJoin K 𝒜 x y = (𝒜.chart i).source := by
  refine ⟨⟨0, (𝒜.chart i).source, hUi, hx, hy⟩, Subset.antisymm
    (fun p hp ↦ (mem_pointJoin_iff K 𝒜 x y p).mp hp (𝒜.chart i).source 0 hUi hx hy) fun p hp ↦ ?_⟩
  rw [mem_pointJoin_iff]; rintro B' m' ⟨hm', k, b, hsub, rfl⟩ hxB' hyB'
  obtain rfl : k = i := by_contra fun hne ↦ by
    obtain ⟨_, hzx, hx_eq⟩ := hxB'; obtain ⟨_, hzy, hy_eq⟩ := hyB'
    exact (honly k hne).elim (fun h ↦ h (hx_eq ▸ (𝒜.chart k).map_target (hsub hzx)))
      (fun h ↦ h (hy_eq ▸ (𝒜.chart k).map_target (hsub hzy)))
  have hm0 : m' = 0 := le_antisymm (not_lt.mp fun hm'_gt ↦ hfar <|
    LocalField.valBall_antitone (K := K) (by omega : (1 : ℤ) ≤ m')
      (eqAtlas_diff_mem_of_ball K 𝒜 k b m' hxB' hyB' hsub 0)) (heq0 ▸ hm')
  subst hm0
  refine ⟨𝒜.chart k p, eqAtlas_coordBall_subset_of_mem K 𝒜 k b hsub hxB' le_rfl ?_,
    (𝒜.chart k).left_inv hp⟩
  rw [coordBall_zero_eq_of_mem K (hT ▸ (𝒜.chart k).map_source hx)]
  exact hT ▸ (𝒜.chart k).map_source hp

lemma eqAtlas_pointJoin_eq_inter [MeasurableSpace K] [BorelSpace K] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (Fin 1 → K) X]
    [HasGroupoid X (analyticGroupoid K 1)] {ω : NowhereVanishingAnalyticForm K 1 X}
    {μω : AnalyticVolumeMeasure K ω} (𝒜 : EqualisingAtlas K 1 X μω)
    (heq0 : 𝒜.equalising_depth = 0) (i₀ i₁ : 𝒜.Index)
    (hU0 : IsAtlasBall K 𝒜 (𝒜.chart i₀).source 0)
    (hU1 : IsAtlasBall K 𝒜 (𝒜.chart i₁).source 0)
    (hT0 : (𝒜.chart i₀).target = coordBall K 1 0 0) (hcov : ∀ k : 𝒜.Index, k = i₀ ∨ k = i₁)
    (hsame : ∀ k : 𝒜.Index, ∀ q ∈ (𝒜.chart i₀).source ∩ (𝒜.chart i₁).source,
      𝒜.chart k q = 𝒜.chart i₀ q)
    {x y : X} (hx0 : x ∈ (𝒜.chart i₀).source) (hx1 : x ∈ (𝒜.chart i₁).source)
    (hy0 : y ∈ (𝒜.chart i₀).source) (hy1 : y ∈ (𝒜.chart i₁).source)
    (hfar : 𝒜.chart i₀ x 0 - 𝒜.chart i₀ y 0 ∉ UnitaryDoubling.valBall K 1) :
    CommonBallExists K 𝒜 x y ∧
      pointJoin K 𝒜 x y = (𝒜.chart i₀).source ∩ (𝒜.chart i₁).source := by
  refine ⟨⟨0, (𝒜.chart i₀).source, hU0, hx0, hy0⟩, Subset.antisymm
    (fun p hp ↦ ⟨(mem_pointJoin_iff K 𝒜 x y p).mp hp _ 0 hU0 hx0 hy0,
      (mem_pointJoin_iff K 𝒜 x y p).mp hp _ 0 hU1 hx1 hy1⟩) fun p hp ↦ ?_⟩
  rw [mem_pointJoin_iff]; rintro B' m' ⟨hm', k, b, hsub, rfl⟩ hxB' hyB'
  have hm0 : m' = 0 := le_antisymm (not_lt.mp fun hm'_gt ↦ by
    have hd := LocalField.valBall_antitone (K := K) (by omega : (1 : ℤ) ≤ m')
      (eqAtlas_diff_mem_of_ball K 𝒜 k b m' hxB' hyB' hsub 0)
    rw [hsame k x ⟨hx0, hx1⟩, hsame k y ⟨hy0, hy1⟩] at hd; exact hfar hd) (heq0 ▸ hm')
  subst hm0
  refine ⟨𝒜.chart k p, eqAtlas_coordBall_subset_of_mem K 𝒜 k b hsub hxB' le_rfl ?_,
    (𝒜.chart k).left_inv (by rcases hcov k with rfl | rfl <;> [exact hp.1; exact hp.2])⟩
  rw [coordBall_zero_eq_of_mem K
      (by rw [hsame k x ⟨hx0, hx1⟩]; exact hT0 ▸ (𝒜.chart i₀).map_source hx0),
    hsame k p hp]
  exact hT0 ▸ (𝒜.chart i₀).map_source hp.1

lemma eqAtlas_chart_source_isAtlasBall [MeasurableSpace K] [BorelSpace K] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (Fin 1 → K) X]
    [HasGroupoid X (analyticGroupoid K 1)] {ω : NowhereVanishingAnalyticForm K 1 X}
    {μω : AnalyticVolumeMeasure K ω} (𝒜 : EqualisingAtlas K 1 X μω)
    (heq0 : 𝒜.equalising_depth = 0) (i : 𝒜.Index)
    (hT : (𝒜.chart i).target = coordBall K 1 0 0) :
    IsAtlasBall K 𝒜 (𝒜.chart i).source 0 := by
  refine ⟨heq0.le, i, 0, hT.symm ▸ Subset.rfl, ?_⟩; ext p; simp only [mem_image]
  exact ⟨fun hp ↦ ⟨𝒜.chart i p, hT ▸ (𝒜.chart i).map_source hp, (𝒜.chart i).left_inv hp⟩,
    fun ⟨z, hz, hp⟩ ↦ hp ▸ (𝒜.chart i).map_target (hT.symm ▸ hz)⟩

end OverlapAtlasBuilder

section OverlapPrimeBuilder

variable (p : ℕ) [Fact (Nat.Prime p)] (r : ℕ) [NeZero r]
  (S : Set (Fin 1 → ℚ_[p])) (a : Fin r → Fin 1 → ℚ_[p])

section WithPartition

variable (hP : IsClopen S ∧ S ⊆ coordBall (ℚ_[p]) 1 0 0 ∧
  (∀ i : Fin r, i ≠ 0 → a i ∈ coordBall (ℚ_[p]) 1 0 0) ∧
  (∀ i : Fin r, i ≠ 0 → Disjoint S (coordBall (ℚ_[p]) 1 (a i) 1)) ∧
  (∀ i j : Fin r, i ≠ 0 → j ≠ 0 → i ≠ j →
    Disjoint (coordBall (ℚ_[p]) 1 (a i) 1) (coordBall (ℚ_[p]) 1 (a j) 1)) ∧
  (∀ z ∈ coordBall (ℚ_[p]) 1 0 0,
    z ∈ S ∨ ∃ i : Fin r, i ≠ 0 ∧ z ∈ coordBall (ℚ_[p]) 1 (a i) 1))

/-- Overlapping chart onto the unit ball of `ℚ_[p]` sending the `S`-piece of component `0` via
`disjointPolydiscChart` and each nonzero component `i` affinely by `z ↦ a i + p * z`. -/
@[expose]
noncomputable def overlapPrimeChart1 :
    OpenPartialHomeomorph (DisjointPolydisc (ℚ_[p]) r 1) (Fin 1 → ℚ_[p]) :=
  let d₀ := disjointPolydiscChart (ℚ_[p]) r 1 0
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  { toFun := fun q ↦ if q.1 = 0 then d₀ q else fun j ↦ a q.1 j + (p : ℚ_[p]) * (q.2 j : ℚ_[p])
    invFun := fun z ↦ by
      classical
      exact if z ∈ S then d₀.symm z
        else if h : ∃ i : Fin r, i ≠ 0 ∧ z ∈ coordBall (ℚ_[p]) 1 (a i) 1 then
          (disjointPolydiscChart (ℚ_[p]) r 1 h.choose).symm (fun j ↦ (z j - a h.choose j) / p)
        else d₀.symm z
    source := {q : DisjointPolydisc (ℚ_[p]) r 1 | (q.1 = 0 ∧ d₀ q ∈ S) ∨ q.1 ≠ 0}
    target := coordBall (ℚ_[p]) 1 0 0
    map_source' := fun q hq ↦ by
      rcases hq with ⟨hq0, hqS⟩ | hqn
      · simp only [hq0, ↓reduceIte]; exact hP.2.1 hqS
      · simp only [hqn, ↓reduceIte]
        rw [← coordBall_zero_eq_of_mem (ℚ_[p]) (hP.2.2.1 q.1 hqn)]
        exact coordBall_antitone (ℚ_[p]) 1 (a q.1) zero_le_one <| padic_mul_prime_mem p (a q.1)
          fun j ↦ by rw [Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero]; exact (q.2 j).2
    map_target' := fun z hz ↦ by
      classical
      by_cases hzS : z ∈ S
      · simp only [hzS, ↓reduceIte, mem_ofPred_eq]
        exact Or.inl ⟨disjointPolydiscChart_symm_fst (ℚ_[p]) r 1 0 z, by
          rwa [d₀.right_inv ((disjointPolydiscChart_target (ℚ_[p]) r 1 0).symm ▸ hP.2.1 hzS)]⟩
      · have hex := (hP.2.2.2.2.2 z hz).resolve_left hzS
        simp only [hzS, ↓reduceIte, hex, ↓reduceDIte, mem_ofPred_eq]
        exact Or.inr (by rw [disjointPolydiscChart_symm_fst]; exact hex.choose_spec.1)
    left_inv' := fun q hq ↦ by
      classical
      rcases hq with ⟨hq0, hqS⟩ | hqn
      · simp only [hq0, ↓reduceIte, hqS]
        exact d₀.left_inv (by rw [disjointPolydiscChart_source]; exact hq0)
      · have hw : (fun j ↦ a q.1 j + (p : ℚ_[p]) * (q.2 j : ℚ_[p])) ∈
            coordBall (ℚ_[p]) 1 (a q.1) 1 := padic_mul_prime_mem p (a q.1) fun j ↦ by
          rw [Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero]; exact (q.2 j).2
        have hwS := Set.disjoint_right.mp (hP.2.2.2.1 q.1 hqn) hw
        have hex : ∃ i : Fin r, i ≠ 0 ∧
            (fun j ↦ a q.1 j + (p : ℚ_[p]) * (q.2 j : ℚ_[p])) ∈ coordBall (ℚ_[p]) 1 (a i) 1 :=
          ⟨q.1, hqn, hw⟩
        have hch : hex.choose = q.1 := by_contra fun hne ↦ Set.disjoint_left.mp
          (hP.2.2.2.2.1 _ q.1 hex.choose_spec.1 hqn hne) hex.choose_spec.2 hw
        simp only [hqn, ↓reduceIte, hwS, hex, ↓reduceDIte]; rw [hch]
        rw [show (fun j : Fin 1 ↦ ((a q.1 j + (p : ℚ_[p]) * (q.2 j : ℚ_[p])) - a q.1 j) / p) =
            disjointPolydiscChart (ℚ_[p]) r 1 q.1 q from funext fun j ↦ by
          simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hp_ne,
            disjointPolydiscChart_apply]]
        exact (disjointPolydiscChart (ℚ_[p]) r 1 q.1).left_inv
          (by rw [disjointPolydiscChart_source]; rfl)
    right_inv' := fun z hz ↦ by
      classical
      by_cases hzS : z ∈ S
      · dsimp only [d₀]; simp only [hzS, ↓reduceIte, disjointPolydiscChart_symm_fst]
        exact d₀.right_inv ((disjointPolydiscChart_target (ℚ_[p]) r 1 0).symm ▸ hP.2.1 hzS)
      · have hex := (hP.2.2.2.2.2 z hz).resolve_left hzS
        have hdiv := padic_div_prime_mem p (a hex.choose) hex.choose_spec.2
        have hfst : ((disjointPolydiscChart (ℚ_[p]) r 1 hex.choose).symm
            (fun j ↦ (z j - a hex.choose j) / p)).1 = hex.choose :=
          disjointPolydiscChart_symm_fst (ℚ_[p]) r 1 hex.choose _
        simp only [hzS, ↓reduceIte, hex, ↓reduceDIte, hfst, hex.choose_spec.1]
        ext j; rw [disjointPolydiscChart_symm_snd_of_mem (ℚ_[p]) r 1 hex.choose hdiv j,
          mul_div_cancel₀ _ hp_ne, add_sub_cancel]
    open_source := by
      have hd₀ : Continuous d₀ := continuous_pi fun j ↦ (continuous_subtype_val.comp
        ((continuous_apply j).comp continuous_snd)).congr fun q ↦
        (disjointPolydiscChart_apply (ℚ_[p]) r 1 0 q j).symm
      exact (((isOpen_discrete {(0 : Fin r)}).preimage continuous_fst).inter
        (hP.1.isOpen.preimage hd₀)).union
        ((isOpen_discrete {i : Fin r | i ≠ 0}).preimage continuous_fst)
    open_target := (isClopen_coordBall (ℚ_[p]) 1 0 0).isOpen
    continuousOn_toFun := (continuous_prod_of_discrete_left.mpr fun i ↦ by
      by_cases hi : i = 0
      · subst hi
        exact (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)).congr
          fun v ↦ by dsimp only; simp only [↓reduceIte]; exact funext fun j ↦
            (disjointPolydiscChart_apply (ℚ_[p]) r 1 0 (0, v) j).symm
      · exact (continuous_pi fun j ↦ (continuous_const (y := a i j)).add
          ((continuous_const (y := (p : ℚ_[p]))).mul
            (continuous_subtype_val.comp (continuous_apply j)))).congr fun v ↦ by
          ext j; simp only [hi, ↓reduceIte, Pi.add_apply, Pi.mul_apply,
            Function.comp_apply]).continuousOn
    continuousOn_invFun := fun z hz ↦ by
      classical
      by_cases hzS : z ∈ S
      · refine ((continuous_disjointPolydiscChart_symm (ℚ_[p]) r 1
            0).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [d₀, hzS])
        filter_upwards [nhdsWithin_le_nhds (hP.1.isOpen.mem_nhds hzS)] with w hw; simp [d₀, hw]
      · obtain ⟨i, hi0, hzi⟩ := (hP.2.2.2.2.2 z hz).resolve_left hzS
        have hcont : ContinuousAt (fun w : Fin 1 → ℚ_[p] ↦
            (disjointPolydiscChart (ℚ_[p]) r 1 i).symm (fun j ↦ (w j - a i j) / p)) z :=
          ((continuous_disjointPolydiscChart_symm (ℚ_[p]) r 1 i).comp (continuous_pi fun j ↦
            ((continuous_apply j).sub continuous_const).div_const _)).continuousAt
        have hev : ∀ w ∈ coordBall (ℚ_[p]) 1 (a i) 1, (if w ∈ S then d₀.symm w else
              if h : ∃ k : Fin r, k ≠ 0 ∧ w ∈ coordBall (ℚ_[p]) 1 (a k) 1 then
                (disjointPolydiscChart (ℚ_[p]) r 1 h.choose).symm (fun j ↦ (w j - a h.choose j) / p)
              else d₀.symm w) =
            (disjointPolydiscChart (ℚ_[p]) r 1 i).symm (fun j ↦ (w j - a i j) / p) := fun w hw ↦ by
          have hwS := Set.disjoint_right.mp (hP.2.2.2.1 i hi0) hw
          have hex : ∃ k : Fin r, k ≠ 0 ∧ w ∈ coordBall (ℚ_[p]) 1 (a k) 1 := ⟨i, hi0, hw⟩
          have hch : hex.choose = i := by_contra fun hne ↦ Set.disjoint_left.mp
            (hP.2.2.2.2.1 _ i hex.choose_spec.1 hi0 hne) hex.choose_spec.2 hw
          simp only [hwS, ↓reduceIte, hex, ↓reduceDIte, hch]
        refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (hev z hzi)
        filter_upwards [nhdsWithin_le_nhds
          ((isClopen_coordBall (ℚ_[p]) 1 (a i) 1).isOpen.mem_nhds hzi)] with w hw; exact hev w hw }

lemma overlapPrimeChart1_props :
    let c₁ := overlapPrimeChart1 p r S a hP
    c₁.target = coordBall (ℚ_[p]) 1 0 0 ∧
    (∀ i : Fin r, i ≠ 0 → ∀ v, (i, v) ∈ c₁.source) ∧
    (∀ q ∈ c₁.source, q.1 = 0 → c₁ q = disjointPolydiscChart (ℚ_[p]) r 1 0 q) ∧
    (∀ z, c₁.symm z ∈ (disjointPolydiscChart (ℚ_[p]) r 1 0).source →
      c₁.symm z = (disjointPolydiscChart (ℚ_[p]) r 1 0).symm z) := by
  refine ⟨rfl, fun _ hi _ ↦ Or.inr hi, fun q _ hq ↦ ?_, fun z hz0 ↦ ?_⟩
  · change (if q.1 = 0 then disjointPolydiscChart (ℚ_[p]) r 1 0 q else _) = _
    simp only [hq, ↓reduceIte]
  · classical
    rw [disjointPolydiscChart_source] at hz0
    change (if z ∈ S then (disjointPolydiscChart (ℚ_[p]) r 1 0).symm z else
      if h : ∃ i : Fin r, i ≠ 0 ∧ z ∈ coordBall (ℚ_[p]) 1 (a i) 1 then
        (disjointPolydiscChart (ℚ_[p]) r 1 h.choose).symm (fun j ↦ (z j - a h.choose j) / p)
      else (disjointPolydiscChart (ℚ_[p]) r 1 0).symm z).1 = 0 at hz0
    change (if z ∈ S then (disjointPolydiscChart (ℚ_[p]) r 1 0).symm z else
      if h : ∃ i : Fin r, i ≠ 0 ∧ z ∈ coordBall (ℚ_[p]) 1 (a i) 1 then
        (disjointPolydiscChart (ℚ_[p]) r 1 h.choose).symm (fun j ↦ (z j - a h.choose j) / p)
      else (disjointPolydiscChart (ℚ_[p]) r 1 0).symm z) = _
    by_cases hzS : z ∈ S
    · simp only [hzS, ↓reduceIte]
    · by_cases hex : ∃ i : Fin r, i ≠ 0 ∧ z ∈ coordBall (ℚ_[p]) 1 (a i) 1
      · have hfst : ((disjointPolydiscChart (ℚ_[p]) r 1 hex.choose).symm
            (fun j ↦ (z j - a hex.choose j) / p)).1 = hex.choose :=
          disjointPolydiscChart_symm_fst (ℚ_[p]) r 1 hex.choose _
        simp only [hzS, ↓reduceIte, hex, ↓reduceDIte] at hz0
        exact absurd (hfst.symm.trans hz0) hex.choose_spec.1
      · simp only [hzS, ↓reduceIte, hex, ↓reduceDIte]

end WithPartition

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Pushforward of the restricted Haar measure on the unit ball to the `i`-th component of
`DisjointPolydisc (ℚ_[p]) r 1`. -/
@[expose]
noncomputable def overlapPrimeCompMeasure (i : Fin r) : Measure (DisjointPolydisc (ℚ_[p]) r 1) :=
  Measure.map (disjointPolydiscChart (ℚ_[p]) r 1 i).symm
    ((haarProd (ℚ_[p]) 1).restrict (coordBall (ℚ_[p]) 1 0 0))

omit [NeZero r] in
private lemma overlapPrimeCompMeasure_univ (i : Fin r) :
    overlapPrimeCompMeasure p r i Set.univ = 1 := by
  rw [overlapPrimeCompMeasure, dChart_map_apply r 1 i MeasurableSet.univ, univ_inter,
    dChart_image_source, haarProd_coordBall_zero_zero]

/-- Weighted sum of component measures on `DisjointPolydisc (ℚ_[p]) r 1`, weighting component `0`
by the normalized norm of `coeffVal` and nonzero components by `p⁻¹` times it. -/
@[expose]
noncomputable def overlapPrimeRawMeasure (coeffVal : ℚ_[p]) :
    Measure (DisjointPolydisc (ℚ_[p]) r 1) :=
  let C : ℝ≥0∞ := ENNReal.ofReal (TauCeti.normalizedAbsoluteValue (ℚ_[p]) coeffVal)
  C • overlapPrimeCompMeasure p r 0 + (C * (p : ℝ≥0∞)⁻¹) •
    Measure.sum fun i : {i : Fin r // i ≠ 0} ↦ overlapPrimeCompMeasure p r i.1

private lemma overlapPrime_raw_d0 (coeffVal : ℚ_[p]) {A : Set (DisjointPolydisc (ℚ_[p]) r 1)}
    (hA : MeasurableSet A) (hAsub : A ⊆ (disjointPolydiscChart (ℚ_[p]) r 1 0).source) :
    overlapPrimeRawMeasure p r coeffVal A =
      ENNReal.ofReal (TauCeti.normalizedAbsoluteValue (ℚ_[p]) coeffVal) *
        haarProd (ℚ_[p]) 1 (disjointPolydiscChart (ℚ_[p]) r 1 0 '' A) := by
  have hemp : ∀ i : {i : Fin r // i ≠ 0}, overlapPrimeCompMeasure p r i.1 A = 0 := fun ⟨i, hi0⟩ ↦ by
    have hdisj : A ∩ (disjointPolydiscChart (ℚ_[p]) r 1 i).source = ∅ :=
      eq_empty_of_forall_notMem fun q ⟨hqA, hqi⟩ ↦ by
        rw [disjointPolydiscChart_source] at hqi
        have hq0 := hAsub hqA
        rw [disjointPolydiscChart_source] at hq0; exact hi0 (hqi.symm.trans hq0)
    rw [overlapPrimeCompMeasure, dChart_map_apply r 1 i hA, hdisj, image_empty, measure_empty]
  dsimp only [overlapPrimeRawMeasure]; simp only [add_apply, smul_apply, smul_eq_mul]
  rw [Measure.sum_apply _ hA, tsum_fintype, Finset.sum_eq_zero (fun i _ ↦ hemp i),
    mul_zero, add_zero, overlapPrimeCompMeasure, dChart_map_apply r 1 0 hA, inter_eq_left.mpr hAsub]

section MeasureWithPartition

variable (hP : IsClopen S ∧ S ⊆ coordBall (ℚ_[p]) 1 0 0 ∧
  (∀ i : Fin r, i ≠ 0 → a i ∈ coordBall (ℚ_[p]) 1 0 0) ∧
  (∀ i : Fin r, i ≠ 0 → Disjoint S (coordBall (ℚ_[p]) 1 (a i) 1)) ∧
  (∀ i j : Fin r, i ≠ 0 → j ≠ 0 → i ≠ j →
    Disjoint (coordBall (ℚ_[p]) 1 (a i) 1) (coordBall (ℚ_[p]) 1 (a j) 1)) ∧
  (∀ z ∈ coordBall (ℚ_[p]) 1 0 0,
    z ∈ S ∨ ∃ i : Fin r, i ≠ 0 ∧ z ∈ coordBall (ℚ_[p]) 1 (a i) 1))

/-- `AnalyticVolumeMeasure` on `DisjointPolydisc (ℚ_[p]) r 1` for the constant top form
`overlapConstTopForm` over the overlapping `p`-adic partition chart `overlapPrimeChart1`. -/
@[expose]
noncomputable def overlapPrimeVolumeMeasure (coeffVal : ℚ_[p]) (hval : coeffVal ≠ 0) :
    @AnalyticVolumeMeasure (ℚ_[p]) _ _ _ _ _ _ 1 (DisjointPolydisc (ℚ_[p]) r 1) _ _
      (overlapChartedSpace (ℚ_[p]) r (overlapPrimeChart1 p r S a hP)
        (overlapPrimeChart1_props p r S a hP))
      (overlapHasGroupoid (ℚ_[p]) r _ (overlapPrimeChart1_props p r S a hP))
      (overlapConstTopForm (ℚ_[p]) r _ (overlapPrimeChart1_props p r S a hP) coeffVal hval) :=
  let c₁ := overlapPrimeChart1 p r S a hP; let hc₁ := overlapPrimeChart1_props p r S a hP
  let _ := overlapChartedSpace (ℚ_[p]) r c₁ hc₁; let _ := overlapHasGroupoid (ℚ_[p]) r c₁ hc₁
  let C : ℝ≥0∞ := ENNReal.ofReal (TauCeti.normalizedAbsoluteValue (ℚ_[p]) coeffVal)
  let μ_nz := Measure.sum fun i : {i : Fin r // i ≠ 0} ↦ overlapPrimeCompMeasure p r i.1
  { measure := overlapPrimeRawMeasure p r coeffVal
    isFiniteMeasure := ⟨by
      dsimp only [overlapPrimeRawMeasure]; simp only [add_apply, smul_apply, smul_eq_mul]
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
        Finset.sum_congr rfl (fun i _ ↦ overlapPrimeCompMeasure_univ p r i.1),
        Finset.sum_const, nsmul_eq_mul, mul_one, overlapPrimeCompMeasure_univ]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top,
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr
          (by exact_mod_cast (Fact.out : Nat.Prime p).pos))) (ENNReal.natCast_lt_top _)⟩⟩
    measure_eq_chart_integral := fun _ ⟨k, hk⟩ A hA hAsub ↦ by
      subst hk; dsimp only [overlapConstTopForm]; rw [setLIntegral_const]
      rcases fin2_eq_zero_or_eq_one k with rfl | rfl
      · simp only [Matrix.cons_val_zero] at hAsub ⊢; exact overlapPrime_raw_d0 p r coeffVal hA hAsub
      · simp only [Matrix.cons_val_one] at hAsub ⊢
        let Ap : Fin r → Set (DisjointPolydisc (ℚ_[p]) r 1) :=
          fun i ↦ A ∩ (disjointPolydiscChart (ℚ_[p]) r 1 i).source
        have hAp_m : ∀ i, MeasurableSet (Ap i) := fun i ↦ hA.inter
          ((disjointPolydiscChart_source (ℚ_[p]) r 1 i).symm ▸
            ((MeasurableSet.singleton i).preimage measurable_fst))
        have himg_split : c₁ '' A = ⋃ i : Fin r, c₁ '' Ap i := by
          rw [← image_iUnion]; congr 1; ext ⟨i, v⟩
          simp only [Ap, mem_iUnion, mem_inter_iff, disjointPolydiscChart_source]
          exact ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
        have himg0 : c₁ '' Ap 0 = disjointPolydiscChart (ℚ_[p]) r 1 0 '' Ap 0 :=
          image_congr fun q hq ↦ hc₁.2.2.1 q (hAsub hq.1)
            (by have h := hq.2; rw [disjointPolydiscChart_source] at h; exact h)
        have himg0_S : c₁ '' Ap 0 ⊆ S := by
          rintro z ⟨q, hq, rfl⟩
          have hq0 : q.1 = 0 := by have h := hq.2; rw [disjointPolydiscChart_source] at h; exact h
          rcases hAsub hq.1 with ⟨_, hqS⟩ | hqn
          · rwa [hc₁.2.2.1 q (hAsub hq.1) hq0]
          · exact absurd hq0 hqn
        have himg_nz : ∀ i : Fin r, i ≠ 0 → c₁ '' Ap i =
            (fun z : Fin 1 → ℚ_[p] ↦ fun j ↦ a i j + (p : ℚ_[p]) * z j) ''
              (disjointPolydiscChart (ℚ_[p]) r 1 i '' Ap i) := fun i hi ↦ by
          ext z; simp only [mem_image]
          refine ⟨fun ⟨q, hq, hqz⟩ ↦ ⟨disjointPolydiscChart (ℚ_[p]) r 1 i q, ⟨q, hq, rfl⟩, ?_⟩,
            fun ⟨_, ⟨q, hq, rfl⟩, hqz⟩ ↦ ⟨q, hq, ?_⟩⟩
          · have hqi : q.1 = i := by have h := hq.2; rw [disjointPolydiscChart_source] at h; exact h
            change (if q.1 = 0 then _ else _) = z at hqz; simp only [hqi, hi, ↓reduceIte] at hqz
            ext j; rw [disjointPolydiscChart_apply]; exact congrFun hqz j
          · have hqi : q.1 = i := by have h := hq.2; rw [disjointPolydiscChart_source] at h; exact h
            change (if q.1 = 0 then _ else _) = z; simp only [hqi, hi, ↓reduceIte]
            ext j; have h := congrFun hqz j; rwa [disjointPolydiscChart_apply] at h
        have himg_ball : ∀ i : Fin r, i ≠ 0 → c₁ '' Ap i ⊆ coordBall (ℚ_[p]) 1 (a i) 1 :=
          fun i hi z hz ↦ by
            rw [himg_nz i hi] at hz; obtain ⟨w, ⟨q, hq, hw⟩, rfl⟩ := hz
            exact padic_mul_prime_mem p (a i) <|
              hw ▸ ((disjointPolydiscChart_target (ℚ_[p]) r 1 i) ▸
                (disjointPolydiscChart (ℚ_[p]) r 1 i).map_source hq.2)
        have hdisj_img : Pairwise fun i j : Fin r ↦ Disjoint (c₁ '' Ap i) (c₁ '' Ap j) := by
          intro i j hij; by_cases hi : i = 0
          · subst hi; exact (hP.2.2.2.1 j hij.symm).mono himg0_S (himg_ball j hij.symm)
          · by_cases hj : j = 0
            · subst hj; exact (hP.2.2.2.1 i hi).symm.mono (himg_ball i hi) himg0_S
            · exact (hP.2.2.2.2.1 i j hi hj hij).mono (himg_ball i hi) (himg_ball j hj)
        have hscale : ∀ i : Fin r, i ≠ 0 → haarProd (ℚ_[p]) 1 (c₁ '' Ap i) =
            (p : ℝ≥0∞)⁻¹ * overlapPrimeCompMeasure p r i A := fun i hi ↦ by
          have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
          rw [himg_nz i hi, haarProd_image_affine_one (a i) hp_ne, padic_abs_prime p,
            overlapPrimeCompMeasure, dChart_map_apply r 1 i hA, ENNReal.ofReal_div_of_pos
              (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos), ENNReal.ofReal_one,
            ENNReal.ofReal_natCast, one_div]
        have hsum_eq : haarProd (ℚ_[p]) 1 (c₁ '' A) =
            overlapPrimeCompMeasure p r 0 A + (p : ℝ≥0∞)⁻¹ * μ_nz A := by
          rw [himg_split, measure_iUnion hdisj_img (fun i ↦
              openPartialHomeomorph_measurableSet_image c₁ (hAp_m i) (fun _ h ↦ hAsub h.1)),
            tsum_fintype, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin r)),
            himg0, overlapPrimeCompMeasure, dChart_map_apply r 1 0 hA]
          congr 1
          classical
          rw [Finset.sum_subtype (Finset.univ.erase (0 : Fin r)) (p := fun i : Fin r ↦ i ≠ 0)
              (fun _ ↦ by simp) (fun i ↦ haarProd (ℚ_[p]) 1 (c₁ '' Ap i)),
            Finset.sum_congr rfl (fun i _ ↦ hscale i.1 i.2), ← Finset.mul_sum,
            Measure.sum_apply _ hA, tsum_fintype]
        dsimp only [overlapPrimeRawMeasure]; simp only [add_apply, smul_apply, smul_eq_mul]
        change C * overlapPrimeCompMeasure p r 0 A + (C * (p : ℝ≥0∞)⁻¹) * μ_nz A =
          C * haarProd (ℚ_[p]) 1 (c₁ '' A)
        rw [hsum_eq, mul_add, ← mul_assoc] }

end MeasureWithPartition

lemma overlapPrimeMeasure_d0_real (coeffVal : ℚ_[p]) {E : Set (Fin 1 → ℚ_[p])}
    (hE : MeasurableSet E) (hEsub : E ⊆ coordBall (ℚ_[p]) 1 0 0) :
    (overlapPrimeRawMeasure p r coeffVal).real
        ((disjointPolydiscChart (ℚ_[p]) r 1 0).symm '' E) =
      (TauCeti.normalizedAbsoluteValue (ℚ_[p]) coeffVal : ℝ) * (haarProd (ℚ_[p]) 1).real E := by
  let d₀ := disjointPolydiscChart (ℚ_[p]) r 1 0
  have hsub : d₀.symm '' E ⊆ d₀.source := fun _ ⟨_, hz, hy⟩ ↦
    hy ▸ d₀.map_target ((disjointPolydiscChart_target (ℚ_[p]) r 1 0).symm ▸ hEsub hz)
  have hmeas : MeasurableSet (d₀.symm '' E) := openPartialHomeomorph_measurableSet_image d₀.symm hE
    (show E ⊆ d₀.target from (disjointPolydiscChart_target (ℚ_[p]) r 1 0).symm ▸ hEsub)
  have himg : d₀ '' (d₀.symm '' E) = E := by
    ext z; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by
        rwa [← h, d₀.right_inv ((disjointPolydiscChart_target (ℚ_[p]) r 1 0).symm ▸ hEsub hw)],
      fun hz ↦ ⟨d₀.symm z, ⟨z, hz, rfl⟩,
        d₀.right_inv ((disjointPolydiscChart_target (ℚ_[p]) r 1 0).symm ▸ hEsub hz)⟩⟩
  rw [Measure.real, overlapPrime_raw_d0 p r coeffVal hmeas hsub, himg, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]; rfl

lemma overlapPrimeMeasure_univ_real (coeffVal : ℚ_[p]) :
    (overlapPrimeRawMeasure p r coeffVal).real Set.univ =
      (TauCeti.normalizedAbsoluteValue (ℚ_[p]) coeffVal : ℝ) *
        (1 + ((r - 1 : ℕ) : ℝ) / p) := by
  have hcard : Fintype.card {i : Fin r // i ≠ 0} = r - 1 := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun i : Fin r ↦ i ≠ 0) =
      Finset.univ.erase 0 from by ext i; simp,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
  dsimp only [Measure.real, overlapPrimeRawMeasure]; simp only [add_apply, smul_apply, smul_eq_mul]
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
    Finset.sum_congr rfl (fun i _ ↦ overlapPrimeCompMeasure_univ p r i.1),
    Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
    overlapPrimeCompMeasure_univ, mul_one,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr
        (by exact_mod_cast (Fact.out : Nat.Prime p).pos)))
      (ENNReal.natCast_lt_top _)).ne,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  ring

lemma overlapPrimeMeasure_chart1_real
    (hP : IsClopen S ∧ S ⊆ coordBall (ℚ_[p]) 1 0 0 ∧
      (∀ i : Fin r, i ≠ 0 → a i ∈ coordBall (ℚ_[p]) 1 0 0) ∧
      (∀ i : Fin r, i ≠ 0 → Disjoint S (coordBall (ℚ_[p]) 1 (a i) 1)) ∧
      (∀ i j : Fin r, i ≠ 0 → j ≠ 0 → i ≠ j →
        Disjoint (coordBall (ℚ_[p]) 1 (a i) 1) (coordBall (ℚ_[p]) 1 (a j) 1)) ∧
      (∀ z ∈ coordBall (ℚ_[p]) 1 0 0,
        z ∈ S ∨ ∃ i : Fin r, i ≠ 0 ∧ z ∈ coordBall (ℚ_[p]) 1 (a i) 1))
    (coeffVal : ℚ_[p]) (hval : coeffVal ≠ 0) :
    (overlapPrimeRawMeasure p r coeffVal).real (overlapPrimeChart1 p r S a hP).source =
      (TauCeti.normalizedAbsoluteValue (ℚ_[p]) coeffVal : ℝ) *
        ((haarProd (ℚ_[p]) 1).real S + ((r - 1 : ℕ) : ℝ) / p) := by
  let c₁ := overlapPrimeChart1 p r S a hP; let hc₁ := overlapPrimeChart1_props p r S a hP
  let _ := overlapChartedSpace (ℚ_[p]) r c₁ hc₁; let _ := overlapHasGroupoid (ℚ_[p]) r c₁ hc₁
  let d₀ := disjointPolydiscChart (ℚ_[p]) r 1 0
  have hfin : IsFiniteMeasure (overlapPrimeRawMeasure p r coeffVal) :=
    (overlapPrimeVolumeMeasure p r S a hP coeffVal hval).isFiniteMeasure
  have hS_img : c₁.source = (d₀.symm '' S) ∪ (Set.univ \ d₀.source) := by
    ext ⟨i, v⟩
    simp only [c₁, overlapPrimeChart1, mem_union, Set.mem_sdiff, mem_univ, mem_image,
      mem_ofPred_eq, true_and]
    by_cases hi : i = 0
    · subst hi
      have hsrc0 : ((0 : Fin r), v) ∈ d₀.source := by
        dsimp only [d₀]; rw [disjointPolydiscChart_source]; rfl
      have hnot : ¬ ((0 : Fin r), v) ∉ d₀.source := not_not.mpr hsrc0
      simp only [true_and, ne_eq, not_true_eq_false, or_false, hnot]
      exact ⟨fun h ↦ ⟨d₀ (0, v), h, d₀.left_inv hsrc0⟩, fun ⟨z, hz, heq⟩ ↦ by
        rwa [← heq, d₀.right_inv ((disjointPolydiscChart_target (ℚ_[p]) r 1 0).symm ▸ hP.2.1 hz)]⟩
    · have hnot : ((i, v) ∉ d₀.source) := fun h ↦ by
        dsimp only [d₀] at h; rw [disjointPolydiscChart_source] at h; exact hi h
      simp only [hi, false_and, ne_eq, not_false_eq_true, hnot, or_true]
  have hdisj : Disjoint (d₀.symm '' S) (Set.univ \ d₀.source) := Set.disjoint_left.mpr
    fun _ ⟨z, hz, hy⟩ ⟨_, hnot⟩ ↦
      hnot (hy ▸ d₀.map_target ((disjointPolydiscChart_target (ℚ_[p]) r 1 0).symm ▸ hP.2.1 hz))
  have hmeas0 : MeasurableSet d₀.source := (disjointPolydiscChart_source (ℚ_[p]) r 1 0).symm ▸
    ((MeasurableSet.singleton (0 : Fin r)).preimage measurable_fst)
  have hd0_vol : (overlapPrimeRawMeasure p r coeffVal).real d₀.source =
      (TauCeti.normalizedAbsoluteValue (ℚ_[p]) coeffVal : ℝ) := by
    rw [dChart_source_image, overlapPrimeMeasure_d0_real p r coeffVal
      (measurableSet_coordBall (ℚ_[p]) 1 0 0) Subset.rfl, haarProd_real_coordBall]; simp
  have hdiff_vol : (overlapPrimeRawMeasure p r coeffVal).real (Set.univ \ d₀.source) =
      (overlapPrimeRawMeasure p r coeffVal).real Set.univ -
        (overlapPrimeRawMeasure p r coeffVal).real d₀.source := by
    rw [Measure.real, measure_sdiff (subset_univ _) hmeas0.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top _ _)]; rfl
  rw [hS_img, Measure.real, measure_union hdisj (MeasurableSet.univ.diff hmeas0),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change (overlapPrimeRawMeasure p r coeffVal).real (d₀.symm '' S) +
    (overlapPrimeRawMeasure p r coeffVal).real (Set.univ \ d₀.source) = _
  rw [overlapPrimeMeasure_d0_real p r coeffVal hP.1.isClosed.measurableSet hP.2.1,
    hdiff_vol, overlapPrimeMeasure_univ_real p r coeffVal, hd0_vol]; ring

lemma overlapPrime_nerveConnected
    (c₁ : OpenPartialHomeomorph (DisjointPolydisc (ℚ_[p]) r 1) (Fin 1 → ℚ_[p]))
    (hc₁ : c₁.target = coordBall (ℚ_[p]) 1 0 0 ∧ (∀ i : Fin r, i ≠ 0 → ∀ v, (i, v) ∈ c₁.source) ∧
      (∀ q ∈ c₁.source, q.1 = 0 → c₁ q = disjointPolydiscChart (ℚ_[p]) r 1 0 q) ∧
      (∀ z, c₁.symm z ∈ (disjointPolydiscChart (ℚ_[p]) r 1 0).source →
        c₁.symm z = (disjointPolydiscChart (ℚ_[p]) r 1 0).symm z))
    (hdistinct : (disjointPolydiscChart (ℚ_[p]) r 1 0).source ≠ c₁.source)
    (coeffVal : ℚ_[p]) (hval : coeffVal ≠ 0) (cExp : ℤ)
    (hcExp : (TauCeti.normalizedAbsoluteValue (ℚ_[p]) coeffVal : ℚ) =
      (Nat.card 𝓀[ℚ_[p]] : ℚ) ^ (-cExp))
    (μω : @AnalyticVolumeMeasure (ℚ_[p]) _ _ _ _ _ _ 1 (DisjointPolydisc (ℚ_[p]) r 1) _ _
      (overlapChartedSpace (ℚ_[p]) r c₁ hc₁) (overlapHasGroupoid (ℚ_[p]) r c₁ hc₁)
      (overlapConstTopForm (ℚ_[p]) r c₁ hc₁ coeffVal hval))
    (hover : ∃ q : DisjointPolydisc (ℚ_[p]) r 1,
      q ∈ (disjointPolydiscChart (ℚ_[p]) r 1 0).source ∧ q ∈ c₁.source) :
    @NerveConnected (ℚ_[p]) _ _ _ _ _ _ 1 (DisjointPolydisc (ℚ_[p]) r 1) _ _
      (overlapChartedSpace (ℚ_[p]) r c₁ hc₁) (overlapHasGroupoid (ℚ_[p]) r c₁ hc₁)
      (overlapConstTopForm (ℚ_[p]) r c₁ hc₁ coeffVal hval) μω
      (overlapEqualisingAtlas (ℚ_[p]) r c₁ hc₁ hdistinct coeffVal hval cExp hcExp μω) := by
  let _ := overlapChartedSpace (ℚ_[p]) r c₁ hc₁; let _ := overlapHasGroupoid (ℚ_[p]) r c₁ hc₁
  obtain ⟨q, hq0, hq1⟩ := hover
  intro i j; rcases fin2_eq_zero_or_eq_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one j with rfl | rfl <;>
    first | exact .refl | exact .single ⟨q, hq0, hq1⟩ | exact .single ⟨q, hq1, hq0⟩

end OverlapPrimeBuilder

end Papers.arxiv_2511_20631
