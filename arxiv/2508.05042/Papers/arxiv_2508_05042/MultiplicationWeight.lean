module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, M. S. Al Ghafri, "Composition
   operators on some semi-Hilbert spaces", arXiv:2508.05042 (v1),
   https://arxiv.org/abs/2508.05042v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05042.IntervalMaps
public import Papers.arxiv_2508_05042.WeightedOperators

/-!
# `M_u`-Normality, Quasinormality, Isometries, Partial Isometries, and Unitarity of `C_φ`

This module formalizes the characterizations of `M_u`-normality, `M_u`-quasinormality,
`M_u`-isometries, `M_u`-partial isometries, and `M_u`-unitarity for bounded composition operators
`C_φ` on `L²(μ)` with respect to positive multiplication operators `M_u` from Section 2 of
Y. Estaremi and M. S. Al Ghafri, *Composition operators on some semi-Hilbert spaces*
(`arXiv:2508.05042v1`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2508_05042.coeFn_compOp_comp_semiAdjoint_realMulOp_compOp`,
  `Papers.arxiv_2508_05042.isSemiNormal_realMulOp_compOp_iff`,
  `Papers.arxiv_2508_05042.isSemiNormal_realMulOp_compOp_ae_eq`,
  `Papers.arxiv_2508_05042.condExpL2Op_eq_id_of_isSemiNormal_realMulOp_compOp`:
  pointwise formula for `C_φ ∘L C_φ^{\sharp_{M_u}}`, exact characterization of `M_u`-normality of
  `C_φ`, necessary pointwise symbol equation, and collapse `E^φ = I` under a.e. strict positivity.
* `Papers.arxiv_2508_05042.isSemiQuasinormal_realMulOp_compOp_iff`:
  characterization of `M_u`-quasinormality of `C_φ` via `M_u`-adjoint existence and `φ`-invariance
  of `u⁻¹ χ_{S(u)} J`.
* `Papers.arxiv_2508_05042.isSemiIsometry_realMulOp_compOp_iff`,
  `Papers.arxiv_2508_05042.isSemiIsometry_realMulOp_compOp_iff_condExpQuotL2`:
  characterization of `M_u`-isometric composition operators via `J =ᵐ[μ] u`.
* `Papers.arxiv_2508_05042.l2Outside`,
  `Papers.arxiv_2508_05042.sq_deformedNorm_realMulOp_compOp`,
  `Papers.arxiv_2508_05042.semiKer_realMulOp_compOp`,
  `Papers.arxiv_2508_05042.semiOrthogonal_semiKer_realMulOp_compOp`,
  `Papers.arxiv_2508_05042.isSemiPartialIsometry_realMulOp_compOp_iff`:
  `M_u`-kernel `\mathcal{N}_{M_u}(C_φ) = L²(X \setminus S_J)`, its `M_u`-orthogonal complement
  `(u L²(X \setminus S_J))ᗮ`, and the integral criterion for `M_u`-partial isometries.
* `Papers.arxiv_2508_05042.isSemiUnitary_realMulOp_compOp_iff`,
  `Papers.arxiv_2508_05042.isSemiUnitary_realMulOp_compOp_iff_unpacked`,
  `Papers.arxiv_2508_05042.condExpL2Op_eq_id_of_isSemiUnitary_realMulOp_compOp`,
  `Papers.arxiv_2508_05042.range_realMulOp_le_range_compOp_of_isSemiUnitary`:
  characterizations of `M_u`-unitarity of `C_φ` and the resulting Douglas range inclusion
  `ran M_u ≤ ran C_φ ≤ L²(φ⁻¹(Σ))` and factorization `C_φ ∘L C = M_u`.

## Source correspondence

* Section 2, Theorem 2.4 (`e.a.tex`, lines 291–366): `M_u`-normality and `M_u`-quasinormality of
  `C_φ`.
* Section 2, Theorem 2.5 (`e.a.tex`, lines 386–414): `M_u`-isometries `C_φ`.
* Section 2, Lemma 2.6 and Theorem 2.7 (`e.a.tex`, lines 421–487): `\mathcal{N}_{M_u}(C_φ)` and
  `M_u`-partial isometries `C_φ`.
* Section 2, Theorem 2.8 and range-inclusion remark (`e.a.tex`, lines 490–532): `M_u`-unitarity of
  `C_φ` and Douglas factorization.

## Formalization Notes

* In Theorem 2.4(a) (`e.a.tex`, line 297, `arXiv:2508.05042v1`), the pointwise equation
  `((u⁻¹ χ_{S(u)} h_φ) ∘ φ) · u = u⁻¹ χ_{S(u)} J` is necessary for `M_u`-normality of `C_φ`
  (`isSemiNormal_realMulOp_compOp_ae_eq`), but is not sufficient: (1) on `(Fin 2, Measure.count)`
  with `u = ![1, 0]` and `φ ≡ 1`, line 297 holds identically while `C_φ` does not admit an
  `M_u`-adjoint (`exists_not_isSemiNormal_of_ae_eq_finTwo`); and (2) even when `C_φ` admits an
  `M_u`-adjoint and `u` has closed range, on `(I, volume)` with `u ≡ 1` and `φ = doublingMap`,
  line 297 holds almost everywhere while `E^φ ≠ I`, so `C_φ` is not `M_1`-normal
  (`not_isSemiNormal_realMulOp_one_compOp_doublingMap`).
* In Theorem 2.4(b) (`e.a.tex`, line 303, `arXiv:2508.05042v1`), `M_u`-quasinormality requires
  existence of the `M_u`-adjoint (`exists_not_isSemiQuasinormal_of_ae_eq_finTwo`), and passing from
  `a · (f ∘ φ) = (a ∘ φ) · (f ∘ φ)` to `a · h_φ = (a ∘ φ⁻¹) · h_φ` in lines 355–364 is not
  equivalent when `φ` is not injective: on `(Fin 2, Measure.count)` with `u = ![1, 1]`, `φ ≡ 1`,
  and right-inverse section `s ≡ 1` on `ran φ`, `HasSemiAdjoint` and `a · h_φ = (a ∘ s) · h_φ`
  hold everywhere while `a ∘ φ ≠ a` and `C_φ` is not `M_u`-quasinormal
  (`exists_hasSemiAdjoint_not_isSemiQuasinormal_section_finTwo`).
* In Theorem 2.8 (`e.a.tex`, line 493, `arXiv:2508.05042v1`), the scalar equations
  `u = J = (u · h_φ) ∘ φ` omit the conditional-expectation condition `u · E^φ(f) = u · f` in line
  512: on `(I, volume)` with `u ≡ 1` and `φ = doublingMap`, both `J =ᵐ u` and `(u · h_φ) ∘ φ =ᵐ u`
  hold while `C_φ` is not `M_1`-unitary (`not_isSemiUnitary_realMulOp_one_compOp_doublingMap`).
* In the remark after Theorem 2.8 (`e.a.tex`, lines 527–531, `arXiv:2508.05042v1`), `L²(φ⁻¹(Σ))`
  need not be contained in `R(C_φ)` (`exists_lpMeas_not_le_range_compOp`), and `R(M_u) ⊆ R(C_φ)`
  yields `∃ C, C_φ C = M_u` (`range_realMulOp_le_range_compOp_of_isSemiUnitary`) rather than
  `M_u C = C_φ` (`exists_isSemiUnitary_not_exists_realMulOp_comp_eq_compOp`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexInnerProductSpace InnerProduct InnerProductSpace ProbabilityTheory
  ComplexOrder ComplexConjugate unitInterval

namespace Papers.arxiv_2508_05042

/-! ### Private Measure, Operator, and Finite-Space Helpers -/

section PrivateHelpers

private theorem integrableOn_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {E : Type*} [NormedAddCommGroup E]
    {f : X → E} (hf : MemLp f p μ) {s : Set X} (hμs : μ s ≠ ⊤) :
    IntegrableOn f s μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simp [hμs.lt_top]⟩
  exact (hf.restrict s).integrable hp

private theorem preimage_measure_ne_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) {s : Set X} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) :
    μ (φ ⁻¹' s) ≠ ∞ := by
  rw [hasBoundedCompositionOp_iff] at hφ
  rcases hφ with ⟨hm, c, hc, hle⟩
  refine ne_of_lt ?_
  rw [← Measure.map_apply hm hs]
  exact (hle s).trans_lt (ENNReal.mul_lt_top hc.lt_top hμs.lt_top)

private theorem integrable_mul_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → ℝ} (hv : MemLp v ∞ μ) (f : Lp ℂ 2 μ) :
    Integrable (fun x ↦ v x * ‖f x‖ ^ 2) μ := by
  have hinner : Integrable (fun x ↦ ⟪f x, realMulOp μ v hv f x⟫_ℂ) μ :=
    L2.integrable_inner f (realMulOp μ v hv f)
  have hcongr : Integrable (fun x ↦ Complex.ofRealCLM (v x * ‖f x‖ ^ 2)) μ := by
    refine hinner.congr ?_
    filter_upwards [coeFn_realMulOp μ v hv f] with x hx
    change ⟪f x, realMulOp μ v hv f x⟫_ℂ = ((v x * ‖f x‖ ^ 2 : ℝ) : ℂ)
    rw [hx, RCLike.inner_apply, mul_assoc, mul_comm (f x), RCLike.conj_mul,
      ← RCLike.ofReal_pow, Complex.ofReal_mul]
    rfl
  exact Complex.reCLM.integrable_comp hcongr

private theorem condExpL2Op_apply_of_mem_lpMeas {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} {φ : X → X} (hφ : Measurable φ) {g : Lp ℂ 2 μ}
    (hg : g ∈ lpMeas ℂ ℂ (mX.comap φ) 2 μ) :
    condExpL2Op μ φ hφ g = g := by
  let _ : Fact (mX.comap φ ≤ mX) := ⟨hφ.comap_le⟩
  rw [condExpL2Op_def]
  exact (Submodule.starProjection_eq_self_iff (K := lpMeas ℂ ℂ (mX.comap φ) 2 μ)).mpr hg

private theorem realMulOp_one_eq_id {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hu : MemLp (fun _ : X ↦ (1 : ℝ)) ∞ μ) :
    realMulOp μ (fun _ ↦ 1) hu = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  ext f
  filter_upwards [coeFn_realMulOp μ (fun _ ↦ 1) hu f] with x hx
  simp [hx]

private theorem hasSemiAdjoint_realMulOp_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hu : MemLp (fun _ : X ↦ (1 : ℝ)) ∞ μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    (realMulOp μ (fun _ ↦ 1) hu).HasSemiAdjoint T := by
  rw [hasSemiAdjoint_def, realMulOp_one_eq_id]
  rintro _ ⟨ξ, rfl⟩
  exact ⟨T.adjoint ξ, rfl⟩

private def finTwoConstOne : Fin 2 → Fin 2 := fun _ ↦ 1

private theorem finTwo_memLp_top (u : Fin 2 → ℝ) :
    MemLp u ∞ (Measure.count : Measure (Fin 2)) :=
  memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable (max ‖u 0‖ ‖u 1‖)
    (Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp)

private theorem finTwo_hasBoundedCompositionOp (φ : Fin 2 → Fin 2) :
    HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) φ := by
  rw [hasBoundedCompositionOp_iff]
  refine ⟨Measurable.of_discrete, 2, ENNReal.ofNat_ne_top, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete hs, smul_apply, smul_eq_mul]
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have h1 : (1 : ℝ≥0∞) ≤ (Measure.count : Measure (Fin 2)) s := by
      calc (1 : ℝ≥0∞) = (Measure.count : Measure (Fin 2)) {x} := by simp
        _ ≤ (Measure.count : Measure (Fin 2)) s :=
          measure_mono (Set.singleton_subset_iff.mpr hx)
    have h2 : (Measure.count : Measure (Fin 2)) (φ ⁻¹' s) ≤ 2 := by
      calc (Measure.count : Measure (Fin 2)) (φ ⁻¹' s)
          ≤ (Measure.count : Measure (Fin 2)) Set.univ := measure_mono (Set.subset_univ _)
        _ = 2 := by simp
    exact h2.trans (by simpa using mul_le_mul_right h1 2)

private theorem finTwoConstOne_preimage_zero :
    finTwoConstOne ⁻¹' ({0} : Set (Fin 2)) = ∅ := by
  ext x
  fin_cases x <;> simp [finTwoConstOne]

private theorem finTwoConstOne_preimage_one :
    finTwoConstOne ⁻¹' ({1} : Set (Fin 2)) = Set.univ := by
  ext x
  fin_cases x <;> simp [finTwoConstOne]

private theorem finTwoConstOne_rnDensity :
    rnDensity (Measure.count : Measure (Fin 2)) finTwoConstOne 0 = 0 ∧
      rnDensity (Measure.count : Measure (Fin 2)) finTwoConstOne 1 = 2 := by
  let μc : Measure (Fin 2) := Measure.count
  have hφ := finTwo_hasBoundedCompositionOp finTwoConstOne
  have hrn_eq := Measure.ae_count_iff.mp (ofReal_rnDensity_ae_eq_rnDeriv hφ)
  have hval : ∀ i : Fin 2,
      ENNReal.ofReal (rnDensity μc finTwoConstOne i) = μc (finTwoConstOne ⁻¹' {i}) := fun i ↦ by
    calc ENNReal.ofReal (rnDensity μc finTwoConstOne i)
        = ∫⁻ x in ({i} : Set (Fin 2)),
            ENNReal.ofReal (rnDensity μc finTwoConstOne x) ∂μc := by
          simp [μc]
      _ = ∫⁻ x in ({i} : Set (Fin 2)),
            (μc.map finTwoConstOne).rnDeriv μc x ∂μc :=
          setLIntegral_congr_fun (MeasurableSet.singleton i) (fun x _ ↦ hrn_eq x)
      _ = (μc.map finTwoConstOne) {i} :=
          Measure.setLIntegral_rnDeriv hφ.absolutelyContinuous {i}
      _ = μc (finTwoConstOne ⁻¹' {i}) :=
          Measure.map_apply hφ.measurable (MeasurableSet.singleton i)
  have h0 : ENNReal.ofReal (rnDensity μc finTwoConstOne 0) = 0 := by
    rw [hval 0, finTwoConstOne_preimage_zero, measure_empty]
  have h1 : ENNReal.ofReal (rnDensity μc finTwoConstOne 1) = 2 := by
    rw [hval 1, finTwoConstOne_preimage_one]
    simp [μc]
  refine ⟨?_, ?_⟩
  · exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (rnDensity_nonneg μc finTwoConstOne 0)
  · simpa [ENNReal.toReal_ofReal (rnDensity_nonneg μc finTwoConstOne 1)] using
      congrArg ENNReal.toReal h1

private theorem finTwoConstOne_weightedJacobian {u : Fin 2 → ℝ} (hu : MemLp u ∞ Measure.count)
    (hu_nn : 0 ≤ᵐ[Measure.count] u) :
    weightedJacobian (Measure.count : Measure (Fin 2)) finTwoConstOne u 0 = 0 ∧
      weightedJacobian (Measure.count : Measure (Fin 2)) finTwoConstOne u 1 = u 0 + u 1 := by
  have hφ := finTwo_hasBoundedCompositionOp finTwoConstOne
  have h0 := setIntegral_weightedJacobian hu hu_nn hφ (MeasurableSet.singleton (0 : Fin 2))
    (by simp)
  rw [finTwoConstOne_preimage_zero, setIntegral_empty, integral_singleton] at h0
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul] at h0
  have h1 := setIntegral_weightedJacobian hu hu_nn hφ (MeasurableSet.singleton (1 : Fin 2))
    (by simp)
  rw [finTwoConstOne_preimage_one, setIntegral_univ, integral_singleton,
    integral_fintype (hu.integrable le_top), Fin.sum_univ_two] at h1
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul] at h1
  exact ⟨h0, h1⟩

private theorem finTwo_not_hasSemiAdjoint_one_zero :
    let u : Fin 2 → ℝ := ![1, 0]
    let hu := finTwo_memLp_top u
    let hφ := finTwo_hasBoundedCompositionOp finTwoConstOne
    ¬ (realMulOp (Measure.count : Measure (Fin 2)) u hu).HasSemiAdjoint
      (compOp (Measure.count : Measure (Fin 2)) finTwoConstOne hφ) := by
  intro u hu hφ hT
  have hμ0 : (Measure.count : Measure (Fin 2)) ({0} : Set (Fin 2)) ≠ ∞ := by simp
  have hμ1 : (Measure.count : Measure (Fin 2)) ({1} : Set (Fin 2)) ≠ ∞ := by simp
  let e₀ : Lp ℂ 2 (Measure.count : Measure (Fin 2)) :=
    indicatorConstLp 2 (MeasurableSet.singleton 0) hμ0 (1 : ℂ)
  let e₁ : Lp ℂ 2 (Measure.count : Measure (Fin 2)) :=
    indicatorConstLp 2 (MeasurableSet.singleton 1) hμ1 (1 : ℂ)
  obtain ⟨g, hg⟩ := hT ⟨e₀, rfl⟩
  have hg' : realMulOp Measure.count u hu g =
      ((compOp Measure.count finTwoConstOne hφ).adjoint ∘L realMulOp Measure.count u hu) e₀ := hg
  have hlhs : ⟪e₁, realMulOp Measure.count u hu g⟫_ℂ = 0 := by
    rw [L2.inner_indicatorConstLp_one (MeasurableSet.singleton 1) hμ1, integral_singleton]
    have hmul := Measure.ae_count_iff.mp (coeFn_realMulOp Measure.count u hu g) 1
    simp [u, hmul]
  have hrhs :
      ⟪e₁, ((compOp Measure.count finTwoConstOne hφ).adjoint ∘L
        realMulOp Measure.count u hu) e₀⟫_ℂ = 1 := by
    rw [comp_apply, adjoint_inner_right]
    have hcomp1 : compOp Measure.count finTwoConstOne hφ e₁ =
        indicatorConstLp 2 MeasurableSet.univ (by simp) (1 : ℂ) := by
      refine Lp.ext_iff.mpr (Measure.ae_count_iff.mpr fun x ↦ ?_)
      have hc := Measure.ae_count_iff.mp (coeFn_compOp Measure.count finTwoConstOne hφ e₁) x
      have he1 := Measure.ae_count_iff.mp
        (indicatorConstLp_coeFn (p := 2) (μ := Measure.count) (hs := MeasurableSet.singleton 1)
          (hμs := hμ1) (c := (1 : ℂ))) (finTwoConstOne x)
      have huniv := Measure.ae_count_iff.mp
        (indicatorConstLp_coeFn (p := 2) (μ := Measure.count) (hs := MeasurableSet.univ)
          (hμs := by simp) (c := (1 : ℂ))) x
      rw [hc, Function.comp_apply, he1, huniv]
      simp [finTwoConstOne]
    rw [hcomp1, L2.inner_indicatorConstLp_one MeasurableSet.univ (by simp),
      setIntegral_univ, integral_fintype ((Lp.memLp _).integrable one_le_two), Fin.sum_univ_two]
    have hm := Measure.ae_count_iff.mp (coeFn_realMulOp Measure.count u hu e₀)
    have he0 := Measure.ae_count_iff.mp
      (indicatorConstLp_coeFn (p := 2) (μ := Measure.count) (hs := MeasurableSet.singleton 0)
        (hμs := hμ0) (c := (1 : ℂ)))
    rw [hm 0, hm 1]
    dsimp only [e₀]
    rw [he0 0, he0 1]
    simp [Measure.real, u]
  rw [hg'] at hlhs
  exact one_ne_zero (hrhs.symm.trans hlhs)

end PrivateHelpers

/-! ### Part 1: `M_u`-Normality of `C_φ` (Theorem 2.4(a), `e.a.tex`, lines 295–299, 311–331) -/

section SemiNormal

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- Pointwise almost-everywhere formula for `C_φ ∘L C_φ^{\sharp_{M_u}}` when `0 ≤ᵐ[μ] u` and `C_φ`
admits an `M_u`-adjoint. -/
theorem coeFn_compOp_comp_semiAdjoint_realMulOp_compOp [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hT : (realMulOp μ u hu).HasSemiAdjoint (compOp μ φ hφ)) (f : Lp ℂ 2 μ) :
    (compOp μ φ hφ ∘L (realMulOp μ u hu).semiAdjoint (compOp μ φ hφ)) f =ᵐ[μ]
      fun x ↦ (if u (φ x) ≠ 0 then ((u (φ x))⁻¹ * rnDensity μ φ (φ x) : ℂ) else 0) *
        condExpL2Op μ φ hφ.1 (realMulOp μ u hu f) x := by
  have hsemi := hφ.quasiMeasurePreserving.ae_eq_comp
    (coeFn_semiAdjoint_realMulOp_compOp hu hu_nn hφ hT f)
  filter_upwards [coeFn_compOp μ φ hφ ((realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) f),
    hsemi, condExpQuotL2_comp_ae_eq μ φ hφ.1 (realMulOp μ u hu f)] with x hc hs hq
  rw [comp_apply, hc, hs]
  dsimp only [Function.comp_apply] at hq ⊢
  rw [hq]
  split_ifs with hux <;> simp [Complex.ofReal_inv, mul_assoc]

/-- Exact characterization of `M_u`-normality of `C_φ` on `L²(μ)`: `C_φ` is `M_u`-normal if and
only if `C_φ` admits an `M_u`-adjoint and `(u⁻¹ χ_{S(u)} J) · f` agrees almost everywhere with
`((u⁻¹ χ_{S(u)} h_φ) ∘ φ) · E^φ(M_u f)` for every `f ∈ L²(μ)`. -/
theorem isSemiNormal_realMulOp_compOp_iff [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiNormal (realMulOp μ u hu) (compOp μ φ hφ) ↔
      (realMulOp μ u hu).HasSemiAdjoint (compOp μ φ hφ) ∧
        ∀ f : Lp ℂ 2 μ,
          (fun x ↦ (if u x ≠ 0 then ((u x)⁻¹ * weightedJacobian μ φ u x : ℂ) else 0) * f x)
            =ᵐ[μ]
          fun x ↦ (if u (φ x) ≠ 0 then ((u (φ x))⁻¹ * rnDensity μ φ (φ x) : ℂ) else 0) *
            condExpL2Op μ φ hφ.1 (realMulOp μ u hu f) x := by
  rw [isSemiNormal_iff]
  refine and_congr_right fun hT ↦ ?_
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun f ↦ ?_
  rw [Lp.ext_iff]
  have hlhs := coeFn_compOp_comp_semiAdjoint_realMulOp_compOp hu hu_nn hφ hT f
  have hrhs := coeFn_semiAdjoint_realMulOp_compOp_compOp hu hu_nn hφ hT f
  exact ⟨fun h ↦ hrhs.symm.trans (h.symm.trans hlhs),
    fun h ↦ hlhs.trans (h.symm.trans hrhs.symm)⟩

/-- Necessary pointwise symbol equation for `M_u`-normality of `C_φ`: if `C_φ` is `M_u`-normal,
then `((u⁻¹ χ_{S(u)} h_φ) ∘ φ) · u =ᵐ[μ] u⁻¹ χ_{S(u)} J`. -/
theorem isSemiNormal_realMulOp_compOp_ae_eq [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (h : IsSemiNormal (realMulOp μ u hu) (compOp μ φ hφ)) :
    (fun x ↦ (if u (φ x) ≠ 0 then (u (φ x))⁻¹ * rnDensity μ φ (φ x) else 0) * u x) =ᵐ[μ]
      fun x ↦ if u x ≠ 0 then (u x)⁻¹ * weightedJacobian μ φ u x else 0 := by
  obtain ⟨hT, hnorm⟩ := (isSemiNormal_realMulOp_compOp_iff hu hu_nn hφ).mp h
  let umk : X → ℝ := hu.aestronglyMeasurable.mk u
  have humk_meas : Measurable umk := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have humk_ae : u =ᵐ[μ] umk := hu.aestronglyMeasurable.ae_eq_mk
  have humk_comp_ae : u ∘ φ =ᵐ[μ] umk ∘ φ := hφ.quasiMeasurePreserving.ae_eq_comp humk_ae
  have humk_nn_comp : ∀ᵐ x ∂μ, 0 ≤ umk (φ x) := by
    filter_upwards [hφ.quasiMeasurePreserving.ae hu_nn, humk_comp_ae] with x hx hux
    dsimp only [Function.comp_apply, Pi.zero_apply] at hx hux
    linarith
  let amk : X → ℝ := fun x ↦ if umk x ≠ 0 then (umk x)⁻¹ * weightedJacobian μ φ u x else 0
  let bmk : X → ℝ := fun y ↦ if umk y ≠ 0 then (umk y)⁻¹ * rnDensity μ φ y else 0
  have hamk_meas : Measurable amk :=
    Measurable.ite (humk_meas (measurableSet_singleton 0)).compl
      (humk_meas.inv.mul (measurable_weightedJacobian μ φ u)) measurable_const
  have hbmk_meas : Measurable bmk :=
    Measurable.ite (humk_meas (measurableSet_singleton 0)).compl
      (humk_meas.inv.mul (measurable_rnDensity μ φ)) measurable_const
  have hnorm_mk : ∀ f : Lp ℂ 2 μ,
      (fun x ↦ (amk x : ℂ) * f x) =ᵐ[μ]
        fun x ↦ (bmk (φ x) : ℂ) * condExpL2Op μ φ hφ.1 (realMulOp μ u hu f) x := fun f ↦ by
    filter_upwards [hnorm f, humk_ae, humk_comp_ae] with x hx hux huφx
    dsimp only [Function.comp_apply] at huφx
    have ha : (amk x : ℂ) =
        if u x ≠ 0 then ((u x)⁻¹ * weightedJacobian μ φ u x : ℂ) else 0 := by
      dsimp only [amk]
      rw [← hux]
      split_ifs <;> simp
    have hb : (bmk (φ x) : ℂ) =
        if u (φ x) ≠ 0 then ((u (φ x))⁻¹ * rnDensity μ φ (φ x) : ℂ) else 0 := by
      dsimp only [bmk]
      rw [← huφx]
      split_ifs <;> simp
    rw [ha, hb, hx]
  -- Step 1: On `Z_φ := φ ⁻¹' {y | umk y = 0}`, `amk = 0` almost everywhere.
  let Zφ : Set X := φ ⁻¹' {y : X | umk y = 0}
  have hZφ_meas : MeasurableSet Zφ := hφ.1 (humk_meas (measurableSet_singleton 0))
  have hZφ_zero : ∀ᵐ x ∂μ, x ∈ Zφ → amk x = 0 := by
    have hn : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ Zφ ∩ spanningSets μ n → amk x = 0 := fun n ↦ by
      let E := Zφ ∩ spanningSets μ n
      have hE : MeasurableSet E := hZφ_meas.inter (measurableSet_spanningSets μ n)
      have hμE : μ E ≠ ∞ :=
        ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
      let f : Lp ℂ 2 μ := indicatorConstLp 2 hE hμE (1 : ℂ)
      filter_upwards [hnorm_mk f,
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hE) (hμs := hμE) (c := (1 : ℂ))]
        with x hx hfx hxE
      have hb0 : bmk (φ x) = 0 := by
        have hz : umk (φ x) = 0 := hxE.1
        simp [bmk, hz]
      rw [hfx, Set.indicator_of_mem hxE, mul_one, hb0, Complex.ofReal_zero, zero_mul] at hx
      exact Complex.ofReal_eq_zero.mp hx
    filter_upwards [ae_all_iff.mpr hn] with x hx hxZ
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : x ∈ _)
    exact hx n ⟨hxZ, hxn⟩
  -- Step 2: On `T_n := φ ⁻¹' ({y | (n + 1)⁻¹ ≤ umk y} ∩ spanningSets μ n)`,
  -- `amk = (bmk ∘ φ) * umk` almost everywhere.
  let hLp := hφ.memLp_rnDensity_top.toLp (rnDensity μ φ)
  have hrn_bound0 : ∀ᵐ y ∂μ, ‖rnDensity μ φ y‖ ≤ ‖hLp‖ := by
    filter_upwards [hφ.memLp_rnDensity_top.coeFn_toLp, Lp.ae_norm_le_norm_top hLp]
      with y hcoe hle
    change hLp y = rnDensity μ φ y at hcoe
    rwa [← hcoe]
  have hrn_bound : ∀ᵐ x ∂μ, ‖rnDensity μ φ (φ x)‖ ≤ ‖hLp‖ :=
    hφ.quasiMeasurePreserving.ae hrn_bound0
  have hTn_eq : ∀ n : ℕ,
      let Sn : Set X := {y : X | ((n : ℝ) + 1)⁻¹ ≤ umk y} ∩ spanningSets μ n
      let Tn : Set X := φ ⁻¹' Sn
      Tn.indicator amk =ᵐ[μ] Tn.indicator (fun x ↦ bmk (φ x) * umk x) := fun n ↦ by
    intro Sn Tn
    have hSn : MeasurableSet Sn :=
      (measurableSet_le measurable_const humk_meas).inter (measurableSet_spanningSets μ n)
    have hμSn : μ Sn ≠ ∞ :=
      ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
    have hTn : MeasurableSet Tn := hφ.1 hSn
    have hμTn : μ Tn ≠ ∞ := preimage_measure_ne_top hφ hSn hμSn
    let qn : X → ℝ := Sn.indicator bmk
    have hqn_meas : Measurable qn := hbmk_meas.indicator hSn
    let Wn : X → ℝ := qn ∘ φ
    have hWn_eq : Wn = Tn.indicator (fun x ↦ bmk (φ x)) := by
      ext x
      dsimp only [Wn, qn, Tn, Function.comp_apply]
      by_cases hx : φ x ∈ Sn
      · have hxpre : x ∈ φ ⁻¹' Sn := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxpre]
      · have hxpre : x ∉ φ ⁻¹' Sn := hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxpre]
    have hWn_meas_comap : Measurable[mX.comap φ] Wn :=
      hqn_meas.comp (measurable_iff_comap_le.mpr le_rfl)
    have hWn_mem : MemLp Wn ∞ μ := by
      refine memLp_top_of_bound (hqn_meas.comp hφ.1).aestronglyMeasurable
        (((n : ℝ) + 1) * ‖hLp‖) ?_
      filter_upwards [hrn_bound] with x hrx
      rw [hWn_eq]
      by_cases hxT : x ∈ Tn
      · rw [Set.indicator_of_mem hxT]
        have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have hle_u : ((n : ℝ) + 1)⁻¹ ≤ umk (φ x) := hxT.1
        have hu_pos : 0 < umk (φ x) := hpos.trans_le hle_u
        have hinv_le : ‖(umk (φ x))⁻¹‖ ≤ (n : ℝ) + 1 := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
          exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hu_pos).mp hle_u
        dsimp only [bmk]
        rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hu_pos.ne' h0, norm_mul]
        exact mul_le_mul hinv_le hrx (norm_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hxT, norm_zero]
        positivity
    let eTn : Lp ℂ 2 μ := indicatorConstLp 2 hTn hμTn (1 : ℂ)
    let gn : Lp ℂ 2 μ := realMulOp μ Wn hWn_mem eTn
    have hgn_ae : (gn : X → ℂ) =ᵐ[μ] fun x ↦ (Wn x : ℂ) := by
      filter_upwards [coeFn_realMulOp μ Wn hWn_mem eTn,
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hTn) (hμs := hμTn) (c := (1 : ℂ))]
        with x hm hi
      rw [hm, hi, hWn_eq]
      by_cases hxT : x ∈ Tn <;> simp [hxT]
    have hgn_lpMeas : gn ∈ lpMeas ℂ ℂ (mX.comap φ) 2 μ := by
      rw [mem_lpMeas_iff_aestronglyMeasurable]
      have hsm : StronglyMeasurable[mX.comap φ] (fun x ↦ (Wn x : ℂ)) :=
        (Complex.continuous_ofReal.measurable.comp hWn_meas_comap).stronglyMeasurable
      exact hsm.aestronglyMeasurable.congr hgn_ae.symm
    have hamk_int : Integrable (Tn.indicator amk) μ := by
      let rhsLp := (compOp μ φ hφ ∘L (realMulOp μ u hu).semiAdjoint (compOp μ φ hφ)) eTn
      have hrhs_int : IntegrableOn (fun x ↦ (rhsLp x).re) Tn μ :=
        Complex.reCLM.integrable_comp (integrableOn_of_memLp one_le_two (Lp.memLp rhsLp) hμTn)
      rw [← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
      have hae : (fun x ↦ (amk x : ℂ) * eTn x) =ᵐ[μ] rhsLp := by
        filter_upwards [hnorm eTn,
          coeFn_compOp_comp_semiAdjoint_realMulOp_compOp hu hu_nn hφ hT eTn, humk_ae]
          with x h1 h2 hux
        have ha : (amk x : ℂ) =
            if u x ≠ 0 then ((u x)⁻¹ * weightedJacobian μ φ u x : ℂ) else 0 := by
          dsimp only [amk]
          rw [← hux]
          split_ifs <;> simp
        rw [ha, h1, h2]
      refine hrhs_int.congr_fun_ae (ae_restrict_of_ae ?_)
      filter_upwards [hae,
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hTn) (hμs := hμTn) (c := (1 : ℂ))]
        with x hx hi
      dsimp only [eTn] at hx
      rw [hi] at hx
      by_cases hxT : x ∈ Tn
      · rw [Set.indicator_of_mem hxT]
        rw [Set.indicator_of_mem hxT, mul_one] at hx
        simpa using (congrArg Complex.re hx).symm
      · rw [Set.indicator_of_notMem hxT]
        rw [Set.indicator_of_notMem hxT, mul_zero] at hx
        simpa using (congrArg Complex.re hx).symm
    have hrhs_int_all : Integrable (Tn.indicator (fun x ↦ bmk (φ x) * umk x)) μ := by
      have hmem : MemLp (fun x ↦ Wn x * u x) ∞ μ := hWn_mem.mul hu
      have hint := integrableOn_of_memLp le_top hmem hμTn
      rw [← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
      refine hint.congr_fun_ae (ae_restrict_of_ae ?_)
      filter_upwards [humk_ae] with x hux
      rw [hWn_eq, hux]
      by_cases hxT : x ∈ Tn <;> simp [hxT]
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hamk_int.integrableOn)
      (fun _ _ _ ↦ hrhs_int_all.integrableOn)
      fun s hs _ ↦ ?_
    let A := Tn ∩ s
    have hA : MeasurableSet A := hTn.inter hs
    have hμA : μ A ≠ ∞ := ((measure_mono Set.inter_subset_left).trans_lt hμTn.lt_top).ne
    let fA : Lp ℂ 2 μ := indicatorConstLp 2 hA hμA (1 : ℂ)
    have hind_lhs : ∫ x in s, Tn.indicator amk x ∂μ = ∫ x in A, amk x ∂μ := by
      rw [← integral_indicator hs, Set.indicator_indicator, Set.inter_comm, integral_indicator hA]
    have hind_rhs : ∫ x in s, Tn.indicator (fun x ↦ bmk (φ x) * umk x) x ∂μ =
        ∫ x in A, bmk (φ x) * umk x ∂μ := by
      rw [← integral_indicator hs, Set.indicator_indicator, Set.inter_comm, integral_indicator hA]
    rw [hind_lhs, hind_rhs]
    have heq_complex : ∫ x in A, (amk x : ℂ) ∂μ = ∫ x in A, (bmk (φ x) * umk x : ℂ) ∂μ := by
      have h1 : ∫ x in A, (amk x : ℂ) ∂μ =
          ⟪gn, condExpL2Op μ φ hφ.1 (realMulOp μ u hu fA)⟫_ℂ := by
        rw [L2.inner_def, ← integral_indicator hA]
        refine integral_congr_ae ?_
        filter_upwards [hnorm_mk fA, hgn_ae,
          indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA) (hμs := hμA) (c := (1 : ℂ))]
          with x hnf hgx hfx
        rw [RCLike.inner_apply, hgx, Complex.conj_ofReal, mul_comm]
        by_cases hxA : x ∈ A
        · have hxT : x ∈ Tn := hxA.1
          have hw : Wn x = bmk (φ x) := by rw [hWn_eq, Set.indicator_of_mem hxT]
          rw [Set.indicator_of_mem hxA, hw]
          dsimp only [fA] at hnf
          rwa [hfx, Set.indicator_of_mem hxA, mul_one] at hnf
        · rw [Set.indicator_of_notMem hxA]
          by_cases hxT : x ∈ Tn
          · have hfx0 : fA x = 0 := by
              dsimp only [fA]
              rw [hfx, Set.indicator_of_notMem hxA]
            have h0 : (bmk (φ x) : ℂ) * condExpL2Op μ φ hφ.1 (realMulOp μ u hu fA) x = 0 := by
              rw [← hnf, hfx0, mul_zero]
            have hw : Wn x = bmk (φ x) := by rw [hWn_eq, Set.indicator_of_mem hxT]
            rw [hw, h0]
          · have hw0 : Wn x = 0 := by rw [hWn_eq, Set.indicator_of_notMem hxT]
            rw [hw0, Complex.ofReal_zero, zero_mul]
      have h2 : ⟪gn, condExpL2Op μ φ hφ.1 (realMulOp μ u hu fA)⟫_ℂ =
          ⟪gn, realMulOp μ u hu fA⟫_ℂ := by
        rw [← adjoint_inner_left, adjoint_condExpL2Op, condExpL2Op_apply_of_mem_lpMeas hφ.1
          hgn_lpMeas]
      have h3 : ⟪gn, realMulOp μ u hu fA⟫_ℂ = ∫ x in A, (bmk (φ x) * umk x : ℂ) ∂μ := by
        rw [L2.inner_def, ← integral_indicator hA]
        refine integral_congr_ae ?_
        filter_upwards [hgn_ae, coeFn_realMulOp μ u hu fA, humk_ae,
          indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA) (hμs := hμA) (c := (1 : ℂ))]
          with x hgx hm hux hfx
        rw [RCLike.inner_apply, hgx, Complex.conj_ofReal, hm, hux]
        dsimp only [fA]
        rw [hfx]
        by_cases hxA : x ∈ A
        · have hw : Wn x = bmk (φ x) := by rw [hWn_eq, Set.indicator_of_mem hxA.1]
          rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA, hw]
          ring
        · simp [hxA]
      exact h1.trans (h2.trans h3)
    have hre1 : (∫ x in A, (amk x : ℂ) ∂μ).re = ∫ x in A, amk x ∂μ := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hre2 : (∫ x in A, (bmk (φ x) * umk x : ℂ) ∂μ).re =
        ∫ x in A, bmk (φ x) * umk x ∂μ := by
      have hcast : (fun x ↦ (bmk (φ x) * umk x : ℂ)) =
          fun x ↦ ((bmk (φ x) * umk x : ℝ) : ℂ) := by
        ext x
        simp
      rw [hcast, integral_complex_ofReal, Complex.ofReal_re]
    simpa [hre1, hre2] using congrArg Complex.re heq_complex
  -- Step 3: Combine `Z_φ` and `⋃ n, T_n` to conclude `(b ∘ φ) * u =ᵐ[μ] a`.
  filter_upwards [humk_ae, humk_comp_ae, humk_nn_comp, hZφ_zero, ae_all_iff.mpr hTn_eq]
    with x hux huφx hnn hZ hTns
  dsimp only [Function.comp_apply] at huφx
  have hmk_goal : bmk (φ x) * umk x = amk x := by
    rcases lt_or_eq_of_le hnn with hpos | hz
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : φ x ∈ _)
      let n := max k m
      have hle_n : ((n : ℝ) + 1)⁻¹ ≤ umk (φ x) := by
        have hk_le : ((n : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left k m) 1)
        rw [one_div] at hk
        exact hk_le.trans hk.le
      have hm_n : φ x ∈ spanningSets μ n := spanningSets_mono (le_max_right k m) hm
      have hxTn : x ∈ φ ⁻¹' ({y : X | ((n : ℝ) + 1)⁻¹ ≤ umk y} ∩ spanningSets μ n) :=
        ⟨hle_n, hm_n⟩
      have hxn := hTns n
      rw [Set.indicator_of_mem hxTn, Set.indicator_of_mem hxTn] at hxn
      exact hxn.symm
    · have hxZ : x ∈ Zφ := hz.symm
      have hb0 : bmk (φ x) = 0 := by simp [bmk, hz.symm]
      rw [hb0, zero_mul, hZ hxZ]
  dsimp only [amk, bmk] at hmk_goal
  rwa [← hux, ← huφx] at hmk_goal

/-- When `u` and `rnDensity μ φ` are strictly positive almost everywhere, `M_u`-normality of `C_φ`
forces the conditional expectation operator `E^φ` to be the identity on `L²(μ)`. -/
theorem condExpL2Op_eq_id_of_isSemiNormal_realMulOp_compOp [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu_pos : ∀ᵐ x ∂μ, 0 < u x) {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) (hrn_pos : ∀ᵐ x ∂μ, 0 < rnDensity μ φ x)
    (h : IsSemiNormal (realMulOp μ u hu) (compOp μ φ hφ)) :
    condExpL2Op μ φ hφ.1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  have hu_nn : 0 ≤ᵐ[μ] u := hu_pos.mono fun _ hx ↦ hx.le
  obtain ⟨-, hnorm⟩ := (isSemiNormal_realMulOp_compOp_iff hu hu_nn hφ).mp h
  have hsym := isSemiNormal_realMulOp_compOp_ae_eq hu hu_nn hφ h
  have huφ_pos : ∀ᵐ x ∂μ, 0 < u (φ x) := hφ.quasiMeasurePreserving.ae hu_pos
  have hrnφ_pos : ∀ᵐ x ∂μ, 0 < rnDensity μ φ (φ x) := hφ.quasiMeasurePreserving.ae hrn_pos
  have hfix : ∀ f : Lp ℂ 2 μ,
      condExpL2Op μ φ hφ.1 (realMulOp μ u hu f) = realMulOp μ u hu f := fun f ↦ by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [hnorm f, hsym, coeFn_realMulOp μ u hu f, huφ_pos, hrnφ_pos]
      with x hnf hsymx hmf hup hrp
    have hb_ne : ((u (φ x))⁻¹ * rnDensity μ φ (φ x) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hup.ne'))
        (Complex.ofReal_ne_zero.mpr hrp.ne')
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hup.ne' h0] at hnf hsymx
    have hlhs_eq : (if u x ≠ 0 then ((u x)⁻¹ * weightedJacobian μ φ u x : ℂ) else 0) * f x =
        ((u (φ x))⁻¹ * rnDensity μ φ (φ x) : ℂ) * realMulOp μ u hu f x := by
      have hcast : (if u x ≠ 0 then ((u x)⁻¹ * weightedJacobian μ φ u x : ℂ) else 0) =
          ((u (φ x))⁻¹ * rnDensity μ φ (φ x) : ℂ) * (u x : ℂ) := by
        have hc := congrArg Complex.ofReal hsymx.symm
        simpa [apply_ite Complex.ofReal] using hc
      rw [hcast, mul_assoc, ← hmf]
    rw [hlhs_eq] at hnf
    exact mul_left_cancel₀ hb_ne hnf.symm
  let S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    condExpL2Op μ φ hφ.1 - ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)
  have hS_comp : S ∘L realMulOp μ u hu = 0 := by
    ext f
    simp [S, sub_apply, hfix f]
  have hadj_comp : realMulOp μ u hu ∘L S.adjoint = 0 := by
    have h0 := congrArg ContinuousLinearMap.adjoint hS_comp
    rwa [adjoint_comp, adjoint_realMulOp, map_zero] at h0
  have hSadj : S.adjoint = 0 := by
    ext g
    rw [zero_apply]
    have hg0 : realMulOp μ u hu (S.adjoint g) = 0 := DFunLike.congr_fun hadj_comp g
    have hae0 : realMulOp μ u hu (S.adjoint g) =ᵐ[μ] (0 : Lp ℂ 2 μ) := by rw [hg0]
    filter_upwards [coeFn_realMulOp μ u hu (S.adjoint g), hae0, Lp.coeFn_zero ℂ 2 μ, hu_pos]
      with x hm hz h0 hux
    rw [h0, Pi.zero_apply] at hz ⊢
    rw [hm] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hux.ne')
  have hS0 : S = 0 := by rw [← adjoint_adjoint S, hSadj, map_zero]
  exact sub_eq_zero.mp hS0

/-- Counterexample showing that the pointwise symbol equation
`((u⁻¹ χ_{S(u)} h_φ) ∘ φ) · u = u⁻¹ χ_{S(u)} J` does not imply existence of an `M_u`-adjoint or
`M_u`-normality of `C_φ`: on `(Fin 2, Measure.count)` with `u = ![1, 0]` and `φ ≡ 1`, both sides
vanish identically while `C_φ` does not admit an `M_u`-adjoint. -/
theorem exists_not_isSemiNormal_of_ae_eq_finTwo :
    ∃ (u : Fin 2 → ℝ) (hu : MemLp u ∞ (Measure.count : Measure (Fin 2)))
      (φ : Fin 2 → Fin 2) (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) φ),
      (0 ≤ᵐ[Measure.count] u) ∧
        ((fun x ↦ (if u (φ x) ≠ 0 then
            (u (φ x))⁻¹ * rnDensity Measure.count φ (φ x) else 0) * u x)
          =ᵐ[Measure.count]
          fun x ↦ if u x ≠ 0 then
            (u x)⁻¹ * weightedJacobian Measure.count φ u x else 0) ∧
        ¬ (realMulOp Measure.count u hu).HasSemiAdjoint (compOp Measure.count φ hφ) ∧
        ¬ IsSemiNormal (realMulOp Measure.count u hu) (compOp Measure.count φ hφ) := by
  let u : Fin 2 → ℝ := ![1, 0]
  have hu := finTwo_memLp_top u
  have hu_nn : 0 ≤ᵐ[Measure.count] u :=
    Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [u]
  let φ := finTwoConstOne
  have hφ := finTwo_hasBoundedCompositionOp φ
  have hJ := finTwoConstOne_weightedJacobian hu hu_nn
  have hae : (fun x ↦ (if u (φ x) ≠ 0 then
      (u (φ x))⁻¹ * rnDensity Measure.count φ (φ x) else 0) * u x) =ᵐ[Measure.count]
      fun x ↦ if u x ≠ 0 then (u x)⁻¹ * weightedJacobian Measure.count φ u x else 0 := by
    refine Filter.Eventually.of_forall fun i ↦ ?_
    fin_cases i
    · simp [φ, finTwoConstOne, u, hJ.1]
    · simp [φ, finTwoConstOne, u]
  have hnot_adj : ¬ (realMulOp Measure.count u hu).HasSemiAdjoint (compOp Measure.count φ hφ) :=
    finTwo_not_hasSemiAdjoint_one_zero
  exact ⟨u, hu, φ, hφ, hu_nn, hae, hnot_adj, fun hn ↦ hnot_adj hn.1⟩

/-- Counterexample on `(I, volume)` with `u ≡ 1` and `φ = doublingMap`: `C_φ` admits an
`M_u`-adjoint and satisfies `((u⁻¹ χ_{S(u)} h_φ) ∘ φ) · u =ᵐ[volume] u⁻¹ χ_{S(u)} J`, yet `C_φ`
is not `M_u`-normal because `condExpL2Op` for `doublingMap` is not the identity. -/
theorem not_isSemiNormal_realMulOp_one_compOp_doublingMap
    (hu : MemLp (fun _ : I ↦ (1 : ℝ)) ∞ (volume : Measure I) := memLp_top_const 1)
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    let u : I → ℝ := fun _ ↦ 1
    (realMulOp (volume : Measure I) u hu).HasSemiAdjoint
        (compOp (volume : Measure I) doublingMap hφ) ∧
      ((fun x ↦ (if u (doublingMap x) ≠ 0 then
          (u (doublingMap x))⁻¹ * rnDensity (volume : Measure I) doublingMap (doublingMap x)
        else 0) * u x) =ᵐ[volume]
        fun x ↦ if u x ≠ 0 then
          (u x)⁻¹ * weightedJacobian (volume : Measure I) doublingMap u x else 0) ∧
      ¬ IsSemiNormal (realMulOp (volume : Measure I) u hu)
          (compOp (volume : Measure I) doublingMap hφ) := by
  intro u
  have hadj := hasSemiAdjoint_realMulOp_one (volume : Measure I) hu
    (compOp (volume : Measure I) doublingMap hφ)
  have hrn_comp : rnDensity (volume : Measure I) doublingMap ∘ doublingMap =ᵐ[volume] 1 :=
    measurePreserving_doublingMap.quasiMeasurePreserving.ae_eq_comp rnDensity_doublingMap_ae_eq_one
  have hJ : weightedJacobian (volume : Measure I) doublingMap u =ᵐ[volume] 1 := by
    filter_upwards [weightedJacobian_doublingMap_ae_eq aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)] with x hx
    rw [hx, Pi.one_apply]
    norm_num [u]
  have hae : (fun x ↦ (if u (doublingMap x) ≠ 0 then
      (u (doublingMap x))⁻¹ * rnDensity (volume : Measure I) doublingMap (doublingMap x)
    else 0) * u x) =ᵐ[volume]
      fun x ↦ if u x ≠ 0 then
        (u x)⁻¹ * weightedJacobian (volume : Measure I) doublingMap u x else 0 := by
    filter_upwards [hrn_comp, hJ] with x hrnx hJx
    dsimp only [Function.comp_apply, Pi.one_apply] at hrnx hJx ⊢
    rw [hrnx, hJx]
    simp [u]
  refine ⟨hadj, hae, fun hnorm ↦ ?_⟩
  have hrn_pos : ∀ᵐ x ∂(volume : Measure I), 0 < rnDensity (volume : Measure I) doublingMap x := by
    filter_upwards [rnDensity_doublingMap_ae_eq_one] with x hx
    rw [hx, Pi.one_apply]
    exact zero_lt_one
  have hid := condExpL2Op_eq_id_of_isSemiNormal_realMulOp_compOp hu
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) hφ hrn_pos hnorm
  exact condExpL2Op_doublingMap_ne_id hid

end SemiNormal

/-! ### Part 2: `M_u`-Quasinormality of `C_φ` (Theorem 2.4(b), `e.a.tex`, lines 301–306, 335–365) -/

section SemiQuasinormal

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- Exact characterization of `M_u`-quasinormality of `C_φ` on `L²(μ)`: `C_φ` is `M_u`-quasinormal
if and only if `C_φ` admits an `M_u`-adjoint and `u⁻¹ χ_{S(u)} J` is almost everywhere invariant
under precomposition with `φ`. -/
theorem isSemiQuasinormal_realMulOp_compOp_iff [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiQuasinormal (realMulOp μ u hu) (compOp μ φ hφ) ↔
      (realMulOp μ u hu).HasSemiAdjoint (compOp μ φ hφ) ∧
        (fun x ↦ if u x ≠ 0 then (u x)⁻¹ * weightedJacobian μ φ u x else 0) ∘ φ =ᵐ[μ]
          fun x ↦ if u x ≠ 0 then (u x)⁻¹ * weightedJacobian μ φ u x else 0 := by
  let a : X → ℝ := fun x ↦ if u x ≠ 0 then (u x)⁻¹ * weightedJacobian μ φ u x else 0
  have ha_cast : ∀ x : X,
      (if u x ≠ 0 then ((u x)⁻¹ * weightedJacobian μ φ u x : ℂ) else 0) = (a x : ℂ) := fun x ↦ by
    dsimp only [a]
    split_ifs <;> simp
  rw [isSemiQuasinormal_iff]
  refine and_congr_right fun hT ↦ ?_
  have hlhs : ∀ f : Lp ℂ 2 μ,
      (compOp μ φ hφ ∘L (realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) ∘L compOp μ φ hφ) f =ᵐ[μ]
        fun x ↦ (a (φ x) : ℂ) * f (φ x) := fun f ↦ by
    have hpull := hφ.quasiMeasurePreserving.ae_eq_comp
      (coeFn_semiAdjoint_realMulOp_compOp_compOp hu hu_nn hφ hT f)
    filter_upwards [coeFn_compOp μ φ hφ
      ((realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) (compOp μ φ hφ f)), hpull]
      with x hc hp
    simp only [comp_apply]
    rw [hc, hp]
    dsimp only [Function.comp_apply]
    rw [ha_cast (φ x)]
  have hrhs : ∀ f : Lp ℂ 2 μ,
      ((realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) ∘L (compOp μ φ hφ ∘L compOp μ φ hφ)) f
        =ᵐ[μ] fun x ↦ (a x : ℂ) * f (φ x) := fun f ↦ by
    filter_upwards [coeFn_semiAdjoint_realMulOp_compOp_compOp hu hu_nn hφ hT (compOp μ φ hφ f),
      coeFn_compOp μ φ hφ f] with x hs hc
    simp only [comp_apply]
    rw [hs, hc, Function.comp_apply, ha_cast x]
  refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · have hn : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ φ ⁻¹' spanningSets μ n → a (φ x) = a x := fun n ↦ by
      let sn := spanningSets μ n
      have hsn : MeasurableSet sn := measurableSet_spanningSets μ n
      have hμsn : μ sn ≠ ∞ := (measure_spanningSets_lt_top μ n).ne
      let fn : Lp ℂ 2 μ := indicatorConstLp 2 hsn hμsn (1 : ℂ)
      have hfn_eq : (compOp μ φ hφ ∘L (realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) ∘L
          compOp μ φ hφ) fn =ᵐ[μ]
          ((realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) ∘L
            (compOp μ φ hφ ∘L compOp μ φ hφ)) fn := by
        rw [heq]
      have hpull_ind := hφ.quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hsn) (hμs := hμsn) (c := (1 : ℂ)))
      filter_upwards [(hlhs fn).symm.trans (hfn_eq.trans (hrhs fn)), hpull_ind]
        with x hx hp hxmem
      have hφx : φ x ∈ sn := hxmem
      dsimp only [Function.comp_apply] at hp
      rw [hp, Set.indicator_of_mem hφx, mul_one, mul_one] at hx
      exact Complex.ofReal_injective hx
    filter_upwards [ae_all_iff.mpr hn] with x hx
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : φ x ∈ _)
    exact hx n hxn
  · ext f
    filter_upwards [hlhs f, hrhs f, hae] with x hl hr hx
    change a (φ x) = a x at hx
    rw [hl, hr, hx]

/-- Counterexample showing that `M_u`-quasinormality cannot omit existence of an `M_u`-adjoint: on
`(Fin 2, Measure.count)` with `u = ![1, 0]` and `φ ≡ 1`, `u⁻¹ χ_{S(u)} J` vanishes identically (so
both `a ∘ φ = a` and `a · h_φ = (a ∘ s) · h_φ` hold for every map `s`), yet `C_φ` does not admit an
`M_u`-adjoint and is not `M_u`-quasinormal. -/
theorem exists_not_isSemiQuasinormal_of_ae_eq_finTwo :
    ∃ (u : Fin 2 → ℝ) (hu : MemLp u ∞ (Measure.count : Measure (Fin 2)))
      (φ : Fin 2 → Fin 2) (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) φ),
      (0 ≤ᵐ[Measure.count] u) ∧
        (let a := fun x : Fin 2 ↦
          if u x ≠ 0 then (u x)⁻¹ * weightedJacobian Measure.count φ u x else 0
         a ∘ φ =ᵐ[Measure.count] a ∧
           ∀ s : Fin 2 → Fin 2,
             (fun x ↦ a x * rnDensity Measure.count φ x) =ᵐ[Measure.count]
               fun x ↦ a (s x) * rnDensity Measure.count φ x) ∧
        ¬ (realMulOp Measure.count u hu).HasSemiAdjoint (compOp Measure.count φ hφ) ∧
        ¬ IsSemiQuasinormal (realMulOp Measure.count u hu) (compOp Measure.count φ hφ) := by
  let u : Fin 2 → ℝ := ![1, 0]
  have hu := finTwo_memLp_top u
  have hu_nn : 0 ≤ᵐ[Measure.count] u :=
    Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [u]
  let φ := finTwoConstOne
  have hφ := finTwo_hasBoundedCompositionOp φ
  have hJ := finTwoConstOne_weightedJacobian hu hu_nn
  have ha0 : ∀ x : Fin 2,
      (if u x ≠ 0 then (u x)⁻¹ * weightedJacobian Measure.count φ u x else 0) = 0 := fun x ↦ by
    fin_cases x
    · simp [u, φ, hJ.1]
    · simp [u]
  have hnot_adj : ¬ (realMulOp Measure.count u hu).HasSemiAdjoint (compOp Measure.count φ hφ) :=
    finTwo_not_hasSemiAdjoint_one_zero
  refine ⟨u, hu, φ, hφ, hu_nn, ⟨?_, fun s ↦ ?_⟩, hnot_adj, fun hq ↦ hnot_adj hq.1⟩
  · exact Filter.Eventually.of_forall fun x ↦ by simp [Function.comp_apply, ha0]
  · exact Filter.Eventually.of_forall fun x ↦ by simp [ha0]

/-- Counterexample showing that even when `C_φ` admits an `M_u`-adjoint, multiplying by `h_φ` on
`ran φ` does not characterize `M_u`-quasinormality: on `(Fin 2, Measure.count)` with `u = ![1, 1]`,
`φ ≡ 1`, and right-inverse section `s ≡ 1` on `ran φ`, `a(x) h_φ(x) = a(s(x)) h_φ(x)` holds for
every `x : Fin 2`, whereas `a(φ 0) = 2 ≠ 0 = a 0` and `C_φ` is not `M_u`-quasinormal. -/
theorem exists_hasSemiAdjoint_not_isSemiQuasinormal_section_finTwo :
    ∃ (u : Fin 2 → ℝ) (hu : MemLp u ∞ (Measure.count : Measure (Fin 2)))
      (φ s : Fin 2 → Fin 2)
      (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) φ),
      (0 ≤ᵐ[Measure.count] u) ∧
        (∀ y ∈ Set.range φ, φ (s y) = y) ∧
        (realMulOp Measure.count u hu).HasSemiAdjoint (compOp Measure.count φ hφ) ∧
        (let a := fun x : Fin 2 ↦
          if u x ≠ 0 then (u x)⁻¹ * weightedJacobian Measure.count φ u x else 0
         (∀ x : Fin 2,
           a x * rnDensity Measure.count φ x = a (s x) * rnDensity Measure.count φ x) ∧
           a (φ 0) ≠ a 0) ∧
        ¬ IsSemiQuasinormal (realMulOp Measure.count u hu) (compOp Measure.count φ hφ) := by
  let u : Fin 2 → ℝ := fun _ ↦ 1
  have hu : MemLp u ∞ (Measure.count : Measure (Fin 2)) := memLp_top_const 1
  have hu_nn : 0 ≤ᵐ[Measure.count] u := Filter.Eventually.of_forall fun _ ↦ zero_le_one
  let φ := finTwoConstOne
  let s := finTwoConstOne
  have hφ := finTwo_hasBoundedCompositionOp φ
  have hsec : ∀ y ∈ Set.range φ, φ (s y) = y := by
    rintro y ⟨x, rfl⟩
    rfl
  have hadj := hasSemiAdjoint_realMulOp_one (Measure.count : Measure (Fin 2)) hu
    (compOp Measure.count φ hφ)
  have hrn := finTwoConstOne_rnDensity
  have hJ := finTwoConstOne_weightedJacobian hu hu_nn
  let a : Fin 2 → ℝ := fun x ↦
    if u x ≠ 0 then (u x)⁻¹ * weightedJacobian Measure.count φ u x else 0
  have ha0 : a 0 = 0 := by simp [a, u, φ, hJ.1]
  have ha1 : a 1 = 2 := by
    simp only [a, u, φ, hJ.2]
    norm_num
  have hprod : ∀ x : Fin 2,
      a x * rnDensity Measure.count φ x = a (s x) * rnDensity Measure.count φ x := fun x ↦ by
    fin_cases x
    · change a 0 * rnDensity Measure.count finTwoConstOne 0 =
        a (s 0) * rnDensity Measure.count finTwoConstOne 0
      rw [hrn.1, mul_zero, mul_zero]
    · rfl
  have hne : a (φ 0) ≠ a 0 := by
    change a 1 ≠ a 0
    rw [ha1, ha0]
    norm_num
  refine ⟨u, hu, φ, s, hφ, hu_nn, hsec, hadj, ⟨hprod, hne⟩, fun hq ↦ ?_⟩
  have hae := ((isSemiQuasinormal_realMulOp_compOp_iff hu hu_nn hφ).mp hq).2
  exact hne (Measure.ae_count_iff.mp hae 0)

end SemiQuasinormal

/-! ### Part 3: `M_u`-Isometric Composition Operators (Theorem 2.5, `e.a.tex`, lines 386–414) -/

section SemiIsometry

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- `C_φ` is an `M_u`-isometry on `L²(μ)` if and only if `weightedJacobian μ φ u =ᵐ[μ] u`. -/
theorem isSemiIsometry_realMulOp_compOp_iff [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiIsometry (realMulOp μ u hu) (compOp μ φ hφ) ↔ weightedJacobian μ φ u =ᵐ[μ] u := by
  rw [isSemiIsometry_iff_adjoint_comp_eq (nonneg_realMulOp_of_ae_nonneg hu hu_nn),
    adjoint_compOp_comp_realMulOp_comp_compOp hu hu_nn hφ, realMulOp_eq_iff_ae_eq]

/-- Conditional-expectation form of the `M_u`-isometry criterion when `u ∈ L^∞(μ) ∩ L²(μ)`: `C_φ`
is an `M_u`-isometry if and only if `h_φ · (E^φ(u) ∘ φ⁻¹) =ᵐ[μ] u`. -/
theorem isSemiIsometry_realMulOp_compOp_iff_condExpQuotL2 [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu2 : MemLp u 2 μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiIsometry (realMulOp μ u hu) (compOp μ φ hφ) ↔
      (fun x ↦ rnDensity μ φ x *
        (condExpQuotL2 μ φ hφ.1
          ((Complex.ofRealCLM.comp_memLp' hu2).toLp (Complex.ofRealCLM ∘ u)) x).re) =ᵐ[μ] u := by
  rw [isSemiIsometry_realMulOp_compOp_iff hu hu_nn hφ]
  have hJ := weightedJacobian_ae_eq_rnDensity_mul_condExpQuotL2 hu2 hu_nn hφ
  exact ⟨fun h ↦ hJ.symm.trans h, fun h ↦ hJ.trans h⟩

end SemiIsometry

/-! ### Part 4: `M_u`-Kernel and `M_u`-Partial Isometries (Lemma 2.6 & Theorem 2.7) -/

section SemiPartialIsometry

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- The subspace `L²(X \setminus S)` of `L²(μ)` consisting of classes vanishing `μ`-almost
everywhere on `S`. -/
def l2Outside (μ : Measure X) (S : Set X) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∈ S → f x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂μ, x ∈ S → (0 : Lp ℂ 2 μ) x = 0
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx _
    exact hx
  add_mem' {f g} hf hg := by
    change ∀ᵐ x ∂μ, x ∈ S → (f + g) x = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd hfx hgx hxS
    rw [hadd, Pi.add_apply, hfx hxS, hgx hxS, add_zero]
  smul_mem' c {f} hf := by
    change ∀ᵐ x ∂μ, x ∈ S → (c • f) x = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with x hsmul hfx hxS
    rw [hsmul, Pi.smul_apply, hfx hxS, smul_zero]

theorem l2Outside_def (μ : Measure X) (S : Set X) :
    (l2Outside μ S : Set (Lp ℂ 2 μ)) = {f : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∈ S → f x = 0} := rfl

@[simp, grind =]
theorem mem_l2Outside_iff {S : Set X} {f : Lp ℂ 2 μ} :
    f ∈ l2Outside μ S ↔ ∀ᵐ x ∂μ, x ∈ S → f x = 0 := Iff.rfl

/-- Change-of-variables identity for the squared `M_u`-seminorm of `C_φ f`:
`‖C_φ f‖_{M_u}² = ∫ weightedJacobian μ φ u x * ‖f x‖² dμ`. -/
theorem sq_deformedNorm_realMulOp_compOp [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    (realMulOp μ u hu).deformedNorm (compOp μ φ hφ f) ^ 2 =
      ∫ x, weightedJacobian μ φ u x * ‖f x‖ ^ 2 ∂μ := by
  have hA := nonneg_realMulOp_of_ae_nonneg hu hu_nn
  have hJ := memLp_weightedJacobian_top hu hφ
  have hJ_nn : 0 ≤ᵐ[μ] weightedJacobian μ φ u :=
    Filter.Eventually.of_forall (weightedJacobian_nonneg μ φ u)
  have hAJ := nonneg_realMulOp_of_ae_nonneg hJ hJ_nn
  rw [(realMulOp μ u hu).sq_deformedNorm hA (compOp μ φ hφ f),
    ← sq_deformedNorm_realMulOp hJ hJ_nn f,
    (realMulOp μ (weightedJacobian μ φ u) hJ).sq_deformedNorm hAJ f,
    ← adjoint_compOp_comp_realMulOp_comp_compOp hu hu_nn hφ hJ,
    comp_apply, comp_apply, adjoint_inner_right]

/-- The `M_u`-kernel `\mathcal{N}_{M_u}(C_φ)` equals
`l2Outside μ {x | weightedJacobian μ φ u x ≠ 0}`. -/
theorem semiKer_realMulOp_compOp [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    semiKer (realMulOp μ u hu) (compOp μ φ hφ) =
      l2Outside μ {x : X | weightedJacobian μ φ u x ≠ 0} := by
  ext f
  rw [mem_semiKer_iff_deformedNorm_eq_zero (nonneg_realMulOp_of_ae_nonneg hu hu_nn),
    mem_l2Outside_iff, ← sq_eq_zero_iff, sq_deformedNorm_realMulOp_compOp hu hu_nn hφ f]
  have hint := integrable_mul_norm_sq (memLp_weightedJacobian_top hu hφ) f
  have hnn : (0 : X → ℝ) ≤ᵐ[μ] fun x ↦ weightedJacobian μ φ u x * ‖f x‖ ^ 2 :=
    Filter.Eventually.of_forall fun x ↦ mul_nonneg (weightedJacobian_nonneg μ φ u x) (sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg_ae hnn hint]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  change weightedJacobian μ φ u x * ‖f x‖ ^ 2 = 0 ↔
    (weightedJacobian μ φ u x ≠ 0 → f x = 0)
  rw [mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h hne ↦ h.resolve_left hne, fun h ↦ ?_⟩
  by_cases h0 : weightedJacobian μ φ u x = 0
  · exact Or.inl h0
  · exact Or.inr (h h0)

/-- The `M_u`-orthogonal complement `\mathcal{N}_{M_u}(C_φ)^{\perp_{M_u}}` equals the Hilbert-space
orthogonal complement `(u · L²(X \setminus S_J))ᗮ`. -/
theorem semiOrthogonal_semiKer_realMulOp_compOp [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    semiOrthogonal (realMulOp μ u hu)
        (semiKer (realMulOp μ u hu) (compOp μ φ hφ) : Set (Lp ℂ 2 μ)) =
      ((l2Outside μ {x : X | weightedJacobian μ φ u x ≠ 0}).map
        (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ))ᗮ := by
  let K := l2Outside μ {x : X | weightedJacobian μ φ u x ≠ 0}
  rw [semiKer_realMulOp_compOp hu hu_nn hφ, semiOrthogonal_eq_orthogonal_image]
  have himg : Submodule.span ℂ (realMulOp μ u hu '' (K : Set (Lp ℂ 2 μ))) =
      K.map (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) := by
    change Submodule.span ℂ ((realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) '' (K : Set _)) = _
    rw [← LinearMap.map_span, Submodule.span_eq]
  rw [himg]

/-- Integral characterization of `M_u`-partial isometric composition operators: `C_φ` is an
`M_u`-partial isometry on `L²(μ)` if and only if `∫ (J - u) ‖f‖² dμ = 0` for every
`f ∈ (u · L²(X \setminus S_J))ᗮ`. -/
theorem isSemiPartialIsometry_realMulOp_compOp_iff [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiPartialIsometry (realMulOp μ u hu) (compOp μ φ hφ) ↔
      ∀ f ∈ ((l2Outside μ {x : X | weightedJacobian μ φ u x ≠ 0}).map
          (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ))ᗮ,
        ∫ x, (weightedJacobian μ φ u x - u x) * ‖f x‖ ^ 2 ∂μ = 0 := by
  rw [isSemiPartialIsometry_iff, semiOrthogonal_semiKer_realMulOp_compOp hu hu_nn hφ]
  refine forall₂_congr fun f _ ↦ ?_
  have hsq : (realMulOp μ u hu).deformedNorm (compOp μ φ hφ f) =
      (realMulOp μ u hu).deformedNorm f ↔
      (realMulOp μ u hu).deformedNorm (compOp μ φ hφ f) ^ 2 =
        (realMulOp μ u hu).deformedNorm f ^ 2 :=
    (sq_eq_sq₀ ((realMulOp μ u hu).deformedNorm_nonneg _)
      ((realMulOp μ u hu).deformedNorm_nonneg _)).symm
  rw [hsq, sq_deformedNorm_realMulOp_compOp hu hu_nn hφ f, sq_deformedNorm_realMulOp hu hu_nn f,
    ← sub_eq_zero,
    ← integral_sub (integrable_mul_norm_sq (memLp_weightedJacobian_top hu hφ) f)
      (integrable_mul_norm_sq hu f)]
  simp_rw [sub_mul]

end SemiPartialIsometry

/-! ### Part 5: `M_u`-Unitarity of `C_φ` and Range Inclusion (Theorem 2.8, lines 490–532) -/

section SemiUnitary

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- Pointwise characterization of `M_u`-unitarity of `C_φ` on `L²(μ)`: `C_φ` is `M_u`-unitary if
and only if `weightedJacobian μ φ u =ᵐ[μ] u` and `((u · h_φ) ∘ φ) · E^φ f =ᵐ[μ] u · f` for every
`f ∈ L²(μ)`. -/
theorem isSemiUnitary_realMulOp_compOp_iff [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiUnitary (realMulOp μ u hu) (compOp μ φ hφ) ↔
      weightedJacobian μ φ u =ᵐ[μ] u ∧
        ∀ f : Lp ℂ 2 μ,
          (fun x ↦ ((u (φ x) * rnDensity μ φ (φ x) : ℝ) : ℂ) * condExpL2Op μ φ hφ.1 f x)
            =ᵐ[μ] fun x ↦ (u x : ℂ) * f x := by
  rw [isSemiUnitary_iff_comp_eq (nonneg_realMulOp_of_ae_nonneg hu hu_nn),
    adjoint_compOp_comp_realMulOp_comp_compOp hu hu_nn hφ, realMulOp_eq_iff_ae_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun f ↦ ?_
  rw [Lp.ext_iff]
  have hlhs := coeFn_compOp_comp_realMulOp_comp_adjoint_compOp hu hφ f
  have hrhs := coeFn_realMulOp μ u hu f
  exact ⟨fun h ↦ hlhs.symm.trans (h.trans hrhs), fun h ↦ hlhs.trans (h.trans hrhs.symm)⟩

/-- Unpacked characterization of `M_u`-unitarity of `C_φ`: `C_φ` is `M_u`-unitary if and only if
`weightedJacobian μ φ u =ᵐ[μ] u`, `(u · h_φ) ∘ φ =ᵐ[μ] u`, and `u · E^φ f =ᵐ[μ] u · f` for every
`f ∈ L²(μ)`. -/
theorem isSemiUnitary_realMulOp_compOp_iff_unpacked [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiUnitary (realMulOp μ u hu) (compOp μ φ hφ) ↔
      weightedJacobian μ φ u =ᵐ[μ] u ∧
        (fun x ↦ u (φ x) * rnDensity μ φ (φ x)) =ᵐ[μ] u ∧
        ∀ f : Lp ℂ 2 μ,
          (fun x ↦ (u x : ℂ) * condExpL2Op μ φ hφ.1 f x) =ᵐ[μ] fun x ↦ (u x : ℂ) * f x := by
  rw [isSemiUnitary_realMulOp_compOp_iff hu hu_nn hφ]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hw, hcond⟩ f ↦ ?_⟩
  · have hw : (fun x ↦ u (φ x) * rnDensity μ φ (φ x)) =ᵐ[μ] u := by
      have hn : ∀ n : ℕ, ∀ᵐ x ∂μ,
          x ∈ φ ⁻¹' spanningSets μ n → u (φ x) * rnDensity μ φ (φ x) = u x := fun n ↦ by
        let sn := spanningSets μ n
        have hsn : MeasurableSet sn := measurableSet_spanningSets μ n
        have hμsn : μ sn ≠ ∞ := (measure_spanningSets_lt_top μ n).ne
        let en : Lp ℂ 2 μ := indicatorConstLp 2 hsn hμsn (1 : ℂ)
        let fn : Lp ℂ 2 μ := compOp μ φ hφ en
        have hcond_fn : condExpL2Op μ φ hφ.1 fn = fn :=
          DFunLike.congr_fun (condExpL2Op_comp_compOp μ hφ) en
        have hfn_eq := h fn
        rw [hcond_fn] at hfn_eq
        have hpull := hφ.quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hsn) (hμs := hμsn) (c := (1 : ℂ)))
        filter_upwards [hfn_eq, coeFn_compOp μ φ hφ en, hpull] with x hx hc hp hxmem
        have hφx : φ x ∈ sn := hxmem
        dsimp only [Function.comp_apply] at hc hp
        rw [hc, hp, Set.indicator_of_mem hφx, mul_one, mul_one] at hx
        exact Complex.ofReal_injective hx
      filter_upwards [ae_all_iff.mpr hn] with x hx
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : φ x ∈ _)
      exact hx n hxn
    refine ⟨hw, fun f ↦ ?_⟩
    filter_upwards [h f, hw] with x hfx hwx
    rwa [hwx] at hfx
  · filter_upwards [hcond f, hw] with x hfx hwx
    rwa [hwx]

/-- When `u` is strictly positive almost everywhere, `M_u`-unitarity of `C_φ` forces
`condExpL2Op μ φ hφ.1` to equal the identity operator on `L²(μ)`. -/
theorem condExpL2Op_eq_id_of_isSemiUnitary_realMulOp_compOp [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu_pos : ∀ᵐ x ∂μ, 0 < u x) {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ)
    (h : IsSemiUnitary (realMulOp μ u hu) (compOp μ φ hφ)) :
    condExpL2Op μ φ hφ.1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  have hu_nn : 0 ≤ᵐ[μ] u := hu_pos.mono fun _ hx ↦ hx.le
  obtain ⟨-, -, hcond⟩ := (isSemiUnitary_realMulOp_compOp_iff_unpacked hu hu_nn hφ).mp h
  ext f
  filter_upwards [hcond f, hu_pos] with x hfx hux
  rw [id_apply]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hux.ne') hfx

/-- Counterexample on `(I, volume)` with `u ≡ 1` and `φ = doublingMap`: both
`weightedJacobian (volume : Measure I) doublingMap u =ᵐ[volume] u` and
`(u · h_φ) ∘ doublingMap =ᵐ[volume] u` hold, yet `C_{doublingMap}` is not `M_1`-unitary. -/
theorem not_isSemiUnitary_realMulOp_one_compOp_doublingMap
    (hu : MemLp (fun _ : I ↦ (1 : ℝ)) ∞ (volume : Measure I) := memLp_top_const 1)
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    let u : I → ℝ := fun _ ↦ 1
    weightedJacobian (volume : Measure I) doublingMap u =ᵐ[volume] u ∧
      (fun x ↦ u (doublingMap x) *
        rnDensity (volume : Measure I) doublingMap (doublingMap x)) =ᵐ[volume] u ∧
      ¬ IsSemiUnitary (realMulOp (volume : Measure I) u hu)
          (compOp (volume : Measure I) doublingMap hφ) := by
  intro u
  have hJ : weightedJacobian (volume : Measure I) doublingMap u =ᵐ[volume] u := by
    filter_upwards [weightedJacobian_doublingMap_ae_eq aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)] with x hx
    rw [hx]
    norm_num [u]
  have hw : (fun x ↦ u (doublingMap x) *
      rnDensity (volume : Measure I) doublingMap (doublingMap x)) =ᵐ[volume] u := by
    filter_upwards [measurePreserving_doublingMap.quasiMeasurePreserving.ae_eq_comp
      rnDensity_doublingMap_ae_eq_one] with x hx
    dsimp only [Function.comp_apply, Pi.one_apply] at hx ⊢
    rw [hx]
    simp [u]
  refine ⟨hJ, hw, fun hunit ↦ ?_⟩
  have hid := condExpL2Op_eq_id_of_isSemiUnitary_realMulOp_compOp hu
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) hφ hunit
  exact condExpL2Op_doublingMap_ne_id hid

/-- Range inclusion and Douglas factorization consequence of `M_u`-unitarity of `C_φ`: if `C_φ` is
`M_u`-unitary, then `ran M_u ≤ ran C_φ ≤ lpMeas ℂ ℂ (mX.comap φ) 2 μ` and there exists a bounded
operator `C` on `L²(μ)` satisfying `C_φ ∘L C = M_u`. -/
theorem range_realMulOp_le_range_compOp_of_isSemiUnitary {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (h : IsSemiUnitary (realMulOp μ u hu) (compOp μ φ hφ)) :
    LinearMap.range (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) ≤
        LinearMap.range (compOp μ φ hφ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) ∧
      LinearMap.range (compOp μ φ hφ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) ≤
        lpMeas ℂ ℂ (mX.comap φ) 2 μ ∧
      ∃ C : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, compOp μ φ hφ ∘L C = realMulOp μ u hu := by
  have hcogram : compOp μ φ hφ ∘L realMulOp μ u hu ∘L (compOp μ φ hφ).adjoint =
      realMulOp μ u hu :=
    ((isSemiUnitary_iff_comp_eq (nonneg_realMulOp_of_ae_nonneg hu hu_nn)).mp h).2
  refine ⟨?_, ?_, realMulOp μ u hu ∘L (compOp μ φ hφ).adjoint, hcogram⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨(realMulOp μ u hu ∘L (compOp μ φ hφ).adjoint) f, ?_⟩
    exact DFunLike.congr_fun hcogram f
  · rintro _ ⟨f, rfl⟩
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    have hsm : StronglyMeasurable[mX.comap φ] (f ∘ φ) :=
      (Lp.stronglyMeasurable f).comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    exact hsm.aestronglyMeasurable.congr (coeFn_compOp μ φ hφ f).symm

/-- Counterexample showing that `M_u`-unitarity of `C_φ` yields `C_φ ∘L C = M_u` rather than
`M_u ∘L C = C_φ`: on `(Fin 2, Measure.count)` with `u = ![1, 0]` and `φ = id`, `C_{id} = I` is
`M_u`-unitary, yet there is no bounded operator `C` with `M_u ∘L C = C_{id}`. -/
theorem exists_isSemiUnitary_not_exists_realMulOp_comp_eq_compOp :
    ∃ (u : Fin 2 → ℝ) (hu : MemLp u ∞ (Measure.count : Measure (Fin 2)))
      (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) id),
      (0 ≤ᵐ[Measure.count] u) ∧
        IsSemiUnitary (realMulOp Measure.count u hu) (compOp Measure.count id hφ) ∧
        ¬ ∃ C : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ]
            Lp ℂ 2 (Measure.count : Measure (Fin 2)),
          realMulOp Measure.count u hu ∘L C = compOp Measure.count id hφ := by
  let μc : Measure (Fin 2) := Measure.count
  let u : Fin 2 → ℝ := ![1, 0]
  have hu := finTwo_memLp_top u
  have hu_nn : 0 ≤ᵐ[μc] u := Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [u]
  have hφ : HasBoundedCompositionOp μc id := .id μc
  have hunit : IsSemiUnitary (realMulOp μc u hu) (compOp μc id hφ) := by
    rw [isSemiUnitary_iff, compOp_id, ContinuousLinearMap.adjoint_id]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨u, hu, hφ, hu_nn, hunit, ?_⟩
  rintro ⟨C, hC⟩
  have hμ1 : μc ({1} : Set (Fin 2)) ≠ ∞ := by simp [μc]
  let e₁ : Lp ℂ 2 μc := indicatorConstLp 2 (MeasurableSet.singleton 1) hμ1 (1 : ℂ)
  have heq := DFunLike.congr_fun hC e₁
  rw [compOp_id, id_apply, comp_apply] at heq
  have hlhs := Measure.ae_count_iff.mp (coeFn_realMulOp μc u hu (C e₁)) 1
  have he1 := Measure.ae_count_iff.mp
    (indicatorConstLp_coeFn (p := 2) (μ := μc) (hs := MeasurableSet.singleton 1)
      (hμs := hμ1) (c := (1 : ℂ))) 1
  rw [heq, he1] at hlhs
  simp [u] at hlhs

/-- Counterexample showing that `lpMeas ℂ ℂ (MeasurableSpace.comap φ inferInstance) 2 μ` need not be
contained in `ran C_φ`: on `ℤ` with `φ(n) = n - 1` and weighted counting measure
`w(n) = 4^{-n²}` (`n ≥ 0`), `w(n) = 4^{-|n|}` (`n < 0`), `φ` induces a bounded composition operator
with `lpMeas = ⊤`, yet `ran C_φ ≠ ⊤`. -/
theorem exists_lpMeas_not_le_range_compOp :
    ∃ (μ : Measure ℤ) (_ : SigmaFinite μ) (φ : ℤ → ℤ)
      (hφ : HasBoundedCompositionOp μ φ),
      lpMeas ℂ ℂ (MeasurableSpace.comap φ inferInstance) 2 μ = ⊤ ∧
        ¬ (lpMeas ℂ ℂ (MeasurableSpace.comap φ inferInstance) 2 μ ≤
          LinearMap.range (compOp μ φ hφ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) := by
  let w : ℤ → ℝ≥0∞ := fun n ↦
    if 0 ≤ n then (4 : ℝ≥0∞)⁻¹ ^ (n.natAbs ^ 2) else (4 : ℝ≥0∞)⁻¹ ^ n.natAbs
  let μ : Measure ℤ := Measure.count.withDensity w
  let φ : ℤ → ℤ := fun n ↦ n - 1
  have hw_meas : Measurable w := Measurable.of_discrete
  have hw_pos : ∀ n : ℤ, w n ≠ 0 := fun n ↦ by
    dsimp only [w]
    split_ifs <;> exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have henorm_two_sq : ‖(2 : ℂ)‖ₑ ^ 2 = (4 : ℝ≥0∞) := by
    rw [← eNorm_norm, (by norm_num : ‖(2 : ℂ)‖ = 2), Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_ofNat]
    norm_num
  -- Step 1: `μ` is finite, hence `σ`-finite.
  let ι : ℤ → ℕ := fun n ↦ if 0 ≤ n then 2 * n.natAbs else 2 * n.natAbs + 1
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    dsimp only [ι] at hab
    split_ifs at hab <;> omega
  have hw_le_geom : ∀ n : ℤ, w n ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ ι n := fun n ↦ by
    have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ 2 := by
      rw [sq, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    dsimp only [w, ι]
    split_ifs with hn
    · have hle_pow : n.natAbs ≤ n.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
      have h1 : (4 : ℝ≥0∞)⁻¹ ^ (n.natAbs ^ 2) ≤ (4 : ℝ≥0∞)⁻¹ ^ n.natAbs :=
        pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr (by norm_num)) hle_pow
      calc (4 : ℝ≥0∞)⁻¹ ^ (n.natAbs ^ 2)
          ≤ (4 : ℝ≥0∞)⁻¹ ^ n.natAbs := h1
        _ = (2 : ℝ≥0∞)⁻¹ ^ (2 * n.natAbs) := by rw [h4, ← pow_mul]
        _ ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ (2 * n.natAbs) := le_mul_of_one_le_left zero_le one_le_two
    · rw [h4, ← pow_mul, pow_succ', ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hμ_univ : μ Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
    calc ∑' n : ℤ, w n
        ≤ ∑' n : ℤ, 2 * (2 : ℝ≥0∞)⁻¹ ^ ι n := tsum_le_tsum hw_le_geom
      _ = 2 * ∑' n : ℤ, (2 : ℝ≥0∞)⁻¹ ^ ι n := ENNReal.tsum_mul_left
      _ ≤ 2 * ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m :=
          mul_le_mul_right (tsum_comp_le_tsum_of_injective hι_inj (fun m ↦ (2 : ℝ≥0∞)⁻¹ ^ m)) 2
      _ = 2 * 2 := by rw [ENNReal.tsum_geometric_two]
      _ < ⊤ := by norm_num
  have hfin : IsFiniteMeasure μ := ⟨hμ_univ⟩
  -- Step 2: `HasBoundedCompositionOp μ φ` (`w (m + 1) ≤ 4 * w m` for all `m : ℤ`).
  have hw_step : ∀ m : ℤ, w (m + 1) ≤ 4 * w m := fun m ↦ by
    dsimp only [w]
    by_cases hm0 : 0 ≤ m
    · have hm1 : 0 ≤ m + 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hm0 h]
      have hle_abs : m.natAbs ^ 2 ≤ (m + 1).natAbs ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      exact (pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr (by norm_num))
        hle_abs).trans (le_mul_of_one_le_left zero_le (by norm_num))
    · by_cases hm1 : m = -1
      · subst hm1
        norm_num
        rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
      · have hm_lt : ¬ 0 ≤ m + 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_lt,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
        have habs : m.natAbs = (m + 1).natAbs + 1 := by omega
        rw [habs, pow_succ', ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  have hφ : HasBoundedCompositionOp μ φ := by
    rw [hasBoundedCompositionOp_iff]
    refine ⟨Measurable.of_discrete, 4, ENNReal.ofNat_ne_top, Measure.le_iff.mpr fun s hs ↦ ?_⟩
    rw [Measure.map_apply Measurable.of_discrete hs, smul_apply, smul_eq_mul,
      withDensity_apply _ (Measurable.of_discrete hs), withDensity_apply _ hs,
      ← lintegral_indicator (Measurable.of_discrete hs), ← lintegral_indicator hs,
      lintegral_count, lintegral_count]
    let e : ℤ ≃ ℤ := Equiv.addRight 1
    have hreindex : ∑' n : ℤ, (φ ⁻¹' s).indicator w n =
        ∑' m : ℤ, s.indicator (fun m ↦ w (m + 1)) m := by
      rw [← e.tsum_eq]
      refine tsum_congr fun m ↦ ?_
      have he : e m = m + 1 := rfl
      have hφe : φ (e m) = m := add_sub_cancel_right m 1
      by_cases hms : m ∈ s
      · have hpre : e m ∈ φ ⁻¹' s := by
          change φ (e m) ∈ s
          rwa [hφe]
        rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hms, he]
      · have hpre : e m ∉ φ ⁻¹' s := by
          change φ (e m) ∉ s
          rwa [hφe]
        rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hms]
    rw [hreindex, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m ↦ ?_
    by_cases hms : m ∈ s
    · simp [hms, hw_step m]
    · simp [hms]
  -- Step 3: `lpMeas = ⊤` since `φ` is a measurable bijection on `(ℤ, ⊤)`.
  have hcomap : MeasurableSpace.comap φ (inferInstance : MeasurableSpace ℤ) =
      (inferInstance : MeasurableSpace ℤ) := by
    refine le_antisymm Measurable.of_discrete.comap_le fun s _ ↦ ?_
    refine ⟨(fun m : ℤ ↦ m + 1) ⁻¹' s, trivial, ?_⟩
    ext n
    simp [φ]
  have hlpMeas_top : lpMeas ℂ ℂ (MeasurableSpace.comap φ inferInstance) 2 μ = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [mem_lpMeas_iff_aestronglyMeasurable, hcomap]
    exact Lp.aestronglyMeasurable f
  -- Step 4: Construct `g ∈ L²(μ)` outside `ran C_φ`.
  let gfn : ℤ → ℂ := fun k ↦ if 0 < k then (2 : ℂ) ^ ((k - 1).natAbs ^ 2) else 0
  have hg_mem : MemLp gfn 2 μ := by
    rw [memLp_iff]
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [lintegral_withDensity_eq_lintegral_mul₀' hw_meas.aemeasurable
      (Measurable.of_discrete.eNorm.pow_const 2).aemeasurable, lintegral_count]
    let κ : ℤ → ℕ := fun k ↦ if 0 < k then 2 * (k - 1).natAbs else 2 * k.natAbs + 1
    have hκ_inj : Function.Injective κ := fun a b hab ↦ by
      dsimp only [κ] at hab
      split_ifs at hab <;> omega
    have hterm_le : ∀ k : ℤ, w k * ‖gfn k‖ₑ ^ 2 ≤ (4 : ℝ≥0∞)⁻¹ ^ κ k := fun k ↦ by
      by_cases hk : 0 < k
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
        have hm0 : 0 ≤ (m : ℤ) + 1 := by omega
        have hsub : ((m : ℤ) + 1 - 1).natAbs = m := by omega
        have habs1 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
        have henorm : ‖gfn ((m : ℤ) + 1)‖ₑ ^ 2 = (4 : ℝ≥0∞) ^ (m ^ 2) := by
          dsimp only [gfn]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hsub, eNorm_pow,
            ← pow_mul, mul_comm (m ^ 2) 2, pow_mul, henorm_two_sq]
        have hw_val : w ((m : ℤ) + 1) = (4 : ℝ≥0∞)⁻¹ ^ ((m + 1) ^ 2) := by
          dsimp only [w]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, habs1]
        have hκ_val : κ ((m : ℤ) + 1) = 2 * m := by
          dsimp only [κ]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hsub]
        have hexp : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
        rw [hw_val, henorm, hκ_val, hexp, pow_add, mul_comm ((4 : ℝ≥0∞)⁻¹ ^ (m ^ 2)),
          mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top,
          one_pow, mul_one]
        exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr (by norm_num))
          (Nat.le_succ _)
      · dsimp only [gfn]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        simp
    calc ∑' k : ℤ, w k * ‖gfn k‖ₑ ^ 2
        ≤ ∑' k : ℤ, (4 : ℝ≥0∞)⁻¹ ^ κ k := tsum_le_tsum hterm_le
      _ ≤ ∑' r : ℕ, (4 : ℝ≥0∞)⁻¹ ^ r :=
          tsum_comp_le_tsum_of_injective hκ_inj (fun r ↦ (4 : ℝ≥0∞)⁻¹ ^ r)
      _ = (1 - (4 : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := by
          rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
          exact ENNReal.inv_lt_one.mpr (by norm_num)
  refine ⟨μ, inferInstance, φ, hφ, hlpMeas_top, fun hle ↦ ?_⟩
  let g : Lp ℂ 2 μ := hg_mem.toLp gfn
  have hg_range : g ∈ LinearMap.range (compOp μ φ hφ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) :=
    hle (hlpMeas_top ▸ Submodule.mem_top)
  obtain ⟨f, hf⟩ := hg_range
  have hf' : compOp μ φ hφ f = g := hf
  have hae_everywhere : ∀ {P : ℤ → Prop}, (∀ᵐ k ∂μ, P k) → ∀ k : ℤ, P k := by
    intro P hP k
    by_contra hnot
    have h0 : μ {x : ℤ | ¬ P x} = 0 := hP
    have hle_k : w k ≤ μ {x : ℤ | ¬ P x} := by
      calc w k = μ {k} := by
            rw [withDensity_apply _ (MeasurableSet.singleton k)]
            simp
        _ ≤ μ {x : ℤ | ¬ P x} := measure_mono (Set.singleton_subset_iff.mpr hnot)
    rw [h0] at hle_k
    exact hw_pos k (le_bot_iff.mp hle_k)
  have hf_comp_eq := hae_everywhere (coeFn_compOp μ φ hφ f)
  have hg_coe_eq := hae_everywhere hg_mem.coeFn_toLp
  have hf_val : ∀ m : ℕ, f (m : ℤ) = (2 : ℂ) ^ (m ^ 2) := fun m ↦ by
    have hk1 := hf_comp_eq ((m : ℤ) + 1)
    have hk2 := hg_coe_eq ((m : ℤ) + 1)
    rw [hf'] at hk1
    have hφm : φ ((m : ℤ) + 1) = (m : ℤ) := by simp [φ]
    dsimp only [Function.comp_apply] at hk1
    rw [hφm] at hk1
    have hg_m : gfn ((m : ℤ) + 1) = (2 : ℂ) ^ (m ^ 2) := by
      dsimp only [gfn]
      have hpos : 0 < (m : ℤ) + 1 := by omega
      have hsub : ((m : ℤ) + 1 - 1).natAbs = m := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, hsub]
    exact hk1.symm.trans (hk2.trans hg_m)
  have hf_mem := (Lp.memLp f).eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)] at hf_mem
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hf_mem
  rw [lintegral_withDensity_eq_lintegral_mul₀' hw_meas.aemeasurable
    ((Lp.stronglyMeasurable f).measurable.eNorm.pow_const 2).aemeasurable,
    lintegral_count] at hf_mem
  have hdiv : (⊤ : ℝ≥0∞) ≤ ∑' n : ℤ, w n * ‖f n‖ₑ ^ 2 := by
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := by simp
      _ = ∑' m : ℕ, w (m : ℤ) * ‖f (m : ℤ)‖ₑ ^ 2 := by
          refine tsum_congr fun m ↦ ?_
          have hm0 : 0 ≤ (m : ℤ) := Int.natCast_nonneg m
          have habs : (m : ℤ).natAbs = m := Int.natAbs_natCast m
          have hw_m : w (m : ℤ) = (4 : ℝ≥0∞)⁻¹ ^ (m ^ 2) := by
            dsimp only [w]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, habs]
          have hfn_m : ‖f (m : ℤ)‖ₑ ^ 2 = (4 : ℝ≥0∞) ^ (m ^ 2) := by
            rw [hf_val m, eNorm_pow, ← pow_mul, mul_comm (m ^ 2) 2, pow_mul, henorm_two_sq]
          rw [hw_m, hfn_m, ← mul_pow,
            ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, one_pow]
      _ ≤ ∑' n : ℤ, w n * ‖f n‖ₑ ^ 2 :=
          tsum_comp_le_tsum_of_injective (Nat.cast_injective (R := ℤ))
            (fun n : ℤ ↦ w n * ‖f n‖ₑ ^ 2)
  exact not_top_lt (hdiv.trans_lt hf_mem)

end SemiUnitary

end Papers.arxiv_2508_05042
