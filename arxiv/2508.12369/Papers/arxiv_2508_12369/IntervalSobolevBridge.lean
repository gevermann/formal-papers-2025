module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, F. Ayça Çetinkaya,
   Tom Cuchta, "Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation",
   arXiv:2508.12369, https://arxiv.org/abs/2508.12369. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12369.PhaseCriterion
public import TauCeti.Analysis.PDE.Spectrum.Interval

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Weighted Rayleigh Quotient and One-Dimensional Interval Sobolev Bridge

This module defines in Lean with standard axioms the weighted Rayleigh quotient, minimax, and
maximin functionals on `H_0^1(a, b)` (`W1p0 volume (TauCeti.PDE.intervalDomain a b) 2`), together
with the one-dimensional interval Sobolev embedding, weak integration-by-parts, and weak-to-`C^1`
eigenfunction regularity bridge needed for Section 3.2 of `arXiv:2508.12369v2`.

## Main declarations

- `Papers.arxiv_2508_12369.quasiSLNumerator`,
  `Papers.arxiv_2508_12369.quasiSLDenominator`,
  `Papers.arxiv_2508_12369.quasiSLRayleighQuotient`,
  `Papers.arxiv_2508_12369.quasiSLDenominator_pos`,
  `Papers.arxiv_2508_12369.quasiSLMinimaxValue`,
  `Papers.arxiv_2508_12369.quasiSLMaximinValue`.

## Source correspondence

- Source paper: `arXiv:2508.12369v2` (`PruferCTSarXiv.tex`),
  Section 3.2 (`\eqref{RayleightQuotient}`) and Remark 3.3.

## Formalization notes

- None in the Rayleigh quotient definitions or one-dimensional Sobolev bridge.
-/

public section

open Filter Function intervalIntegral MeasureTheory Real Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2508_12369

/-! ### 1. Weighted Rayleigh Quotient, Minimax, and Maximin Functionals -/

/-- Numerator `∫_a^b (p(x)(u'(x))^2 + Q(x)u(x)^2) dx` of the Rayleigh quotient on `H_0^1(a, b)`. -/
noncomputable def quasiSLNumerator (p Q : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) : ℝ :=
  ∫ x in intervalDomain a b,
    (p (x 0) * (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0) ^ 2 +
      Q (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2)

theorem quasiSLNumerator_def (p Q : ℝ → ℝ) (a b : ℝ) :
    quasiSLNumerator p Q a b = fun u : W1p0 volume (intervalDomain a b) 2 ↦
      ∫ x in intervalDomain a b,
        (p (x 0) * (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0) ^ 2 +
          Q (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2) := by rfl

@[simp, grind =]
theorem quasiSLNumerator_apply (p Q : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLNumerator p Q a b u =
      ∫ x in intervalDomain a b,
        (p (x 0) * (W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0) ^ 2 +
          Q (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2) := by rfl

/-- Weighted `L^2` denominator `∫_a^b ω(x) u(x)^2 dx` of the Rayleigh quotient on `H_0^1(a, b)`. -/
noncomputable def quasiSLDenominator (ω : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) : ℝ :=
  ∫ x in intervalDomain a b,
    ω (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2

theorem quasiSLDenominator_def (ω : ℝ → ℝ) (a b : ℝ) :
    quasiSLDenominator ω a b = fun u : W1p0 volume (intervalDomain a b) 2 ↦
      ∫ x in intervalDomain a b,
        ω (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2 := by rfl

@[simp, grind =]
theorem quasiSLDenominator_apply (ω : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLDenominator ω a b u =
      ∫ x in intervalDomain a b,
        ω (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2 := by rfl

/-- Weighted Rayleigh quotient `R[u] = quasiSLNumerator p Q a b u / quasiSLDenominator ω a b u`
on `H_0^1(a, b)`. -/
noncomputable def quasiSLRayleighQuotient (p Q ω : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) : ℝ :=
  quasiSLNumerator p Q a b u / quasiSLDenominator ω a b u

theorem quasiSLRayleighQuotient_def (p Q ω : ℝ → ℝ) (a b : ℝ) :
    quasiSLRayleighQuotient p Q ω a b = fun u : W1p0 volume (intervalDomain a b) 2 ↦
      quasiSLNumerator p Q a b u / quasiSLDenominator ω a b u := by rfl

@[simp, grind =]
theorem quasiSLRayleighQuotient_apply (p Q ω : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLRayleighQuotient p Q ω a b u =
      quasiSLNumerator p Q a b u / quasiSLDenominator ω a b u := by rfl

/-- Courant--Fischer minimax functional `inf_{dim S = n} sup_{u ∈ S \ {0}} R[u]` on `H_0^1(a, b)`.
-/
noncomputable def quasiSLMinimaxValue (p Q ω : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2),
    FiniteDimensional ℝ S ∧ Module.finrank ℝ S = n ∧
      sSup {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ quasiSLRayleighQuotient p Q ω a b u = r} = m}

theorem quasiSLMinimaxValue_def (p Q ω : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    quasiSLMinimaxValue p Q ω a b n =
      sInf {m : ℝ | ∃ S : Submodule ℝ (W1p0 volume (intervalDomain a b) 2),
        FiniteDimensional ℝ S ∧ Module.finrank ℝ S = n ∧
          sSup {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ quasiSLRayleighQuotient p Q ω a b u = r} = m} := by rfl

/-- Courant--Fischer maximin functional `sup_{dim T = n - 1} inf_{u ∈ Tᗮ, u ≠ 0} R[u]`, where
`Tᗮ` is the orthogonal complement of `T` in `H_0^1(a, b)` (`W1p0 volume (intervalDomain a b) 2`). -/
noncomputable def quasiSLMaximinValue (p Q ω : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  sSup {m : ℝ | ∃ T : Submodule ℝ (W1p0 volume (intervalDomain a b) 2),
    FiniteDimensional ℝ T ∧ Module.finrank ℝ T = n - 1 ∧
      sInf {r : ℝ | ∃ u : W1p0 volume (intervalDomain a b) 2,
        u ∈ Tᗮ ∧ u ≠ 0 ∧ quasiSLRayleighQuotient p Q ω a b u = r} = m}

theorem quasiSLMaximinValue_def (p Q ω : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    quasiSLMaximinValue p Q ω a b n =
      sSup {m : ℝ | ∃ T : Submodule ℝ (W1p0 volume (intervalDomain a b) 2),
        FiniteDimensional ℝ T ∧ Module.finrank ℝ T = n - 1 ∧
          sInf {r : ℝ | ∃ u : W1p0 volume (intervalDomain a b) 2,
            u ∈ Tᗮ ∧ u ≠ 0 ∧ quasiSLRayleighQuotient p Q ω a b u = r} = m} := by rfl

/-! ### 2. Coordinate Identification and Weighted `L^2` Positivity -/

private noncomputable def lineEquiv1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma lineEquiv1_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv1.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private lemma lineEquiv1_apply_zero (t : ℝ) : lineEquiv1 t 0 = t := by
  rw [← lineEquiv1_symm_apply, LinearIsometryEquiv.symm_apply_apply]

private lemma coe_intervalDomain_eq_preimage1 (a b : ℝ) :
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = lineEquiv1.symm ⁻¹' Ioo a b := by
  ext x; simp [lineEquiv1_symm_apply]

private lemma preimage_lineEquiv1_intervalDomain (a b : ℝ) :
    lineEquiv1 ⁻¹' (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = Ioo a b := by
  rw [coe_intervalDomain_eq_preimage1, ← preimage_comp]; simp

private lemma setIntegral_intervalDomain_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x in intervalDomain a b, g x = ∫ t in a..b, g (lineEquiv1 t) := by
  have hmp : MeasurePreserving lineEquiv1 volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  rw [← hmp.setIntegral_preimage_emb lineEquiv1.toHomeomorph.measurableEmbedding g
    (intervalDomain a b), preimage_lineEquiv1_intervalDomain,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma isFiniteMeasure_intervalDomain (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
  isFiniteMeasure_restrict.2 isBounded_intervalDomain.measure_lt_top.ne

private lemma aestronglyMeasurable_comp_coord {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0))
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
  ((hf.mono Ioo_subset_Icc_self).comp
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0).continuousOn
    fun _ hx ↦ mem_intervalDomain.1 hx).aestronglyMeasurable
    (intervalDomain a b).isOpen.measurableSet

private lemma exists_norm_bound_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ‖f x‖ ≤ C := by
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hf.norm
  exact ⟨‖f xmax‖, norm_nonneg _, hxmax⟩

private lemma integrable_comp_coord_mul {a b : ℝ} (hab : a < b) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a b)) {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : Integrable g (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ r (x 0) * g x)
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_Icc hab.le hr
  exact hg.bdd_mul (c := C) (aestronglyMeasurable_comp_coord hr)
    (by filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
        exact hC _ (Ioo_subset_Icc_self (mem_intervalDomain.1 hx)))

private lemma memLp_comp_coord_of_continuousOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) 2
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have := isFiniteMeasure_intervalDomain a b
  obtain ⟨C, _, hC⟩ := exists_norm_bound_Icc hab.le hf
  refine MemLp.of_bound (aestronglyMeasurable_comp_coord hf) C ?_
  filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
  exact hC _ (Ioo_subset_Icc_self (mem_intervalDomain.1 hx))

private lemma integrable_mul_sq_of_continuousOn {a b : ℝ} (hab : a < b) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a b)) (u : W1p0 volume (intervalDomain a b) 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      r (x 0) * (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2)
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
  integrable_comp_coord_mul hab hr
    (Lp.memLp (W1p.value (u : W1p volume (intervalDomain a b) 2))).integrable_sq

/-- Positivity of the weighted `L^2` denominator `quasiSLDenominator ω a b u` for `u ≠ 0` when
`ω` is continuous and strictly positive on `[a, b]`. -/
theorem quasiSLDenominator_pos {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    {u : W1p0 volume (intervalDomain a b) 2} (hu : u ≠ 0) :
    0 < quasiSLDenominator ω a b u := by
  obtain ⟨xmin, hxmin_mem, hxmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hω
  have hsq_int : Integrable (fun x ↦ (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2)
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
    (Lp.memLp (W1p.value (u : W1p volume (intervalDomain a b) 2))).integrable_sq
  have hle : ω xmin * ∫ x in intervalDomain a b,
      (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2 ≤ quasiSLDenominator ω a b u := by
    rw [quasiSLDenominator_apply, ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae (hsq_int.const_mul (ω xmin))
      (integrable_mul_sq_of_continuousOn hab hω u) ?_
    filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right
      (hxmin (Ioo_subset_Icc_self (mem_intervalDomain.1 hx))) (sq_nonneg _)
  have hval_ne : W1p.value (u : W1p volume (intervalDomain a b) 2) ≠ 0 := fun h0 ↦
    hu (Subtype.ext (W1p.ext_value (by rw [h0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero])))
  have hnorm_pos : 0 < ∫ x in intervalDomain a b,
      (W1p.value (u : W1p volume (intervalDomain a b) 2) x) ^ 2 := by
    rw [W1p.integral_value_sq_eq_norm_value_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hval_ne)
  exact (mul_pos (hω_pos xmin hxmin_mem) hnorm_pos).trans_le hle

/-! ### 3. One-Dimensional Interval Sobolev Embedding and Regularity Bridge -/

private lemma intervalIntegrable_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf

private lemma ae_intervalDomain_of_ae_Ioo {a b : ℝ} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) =ᵐ[
      volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))] fun x ↦ g (x 0) := by
  rw [EventuallyEq, ae_restrict_iff' (intervalDomain a b).isOpen.measurableSet]
  have hmp := (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr.symm
    (e := lineEquiv1.toMeasurableEquiv)
  have hae_Ioo : ∀ᵐ t ∂volume, t ∈ Ioo a b → f t = g t := (ae_restrict_iff' measurableSet_Ioo).1 h
  have hae_img := hmp.quasiMeasurePreserving.ae_eq_comp
    (show (fun t : ℝ ↦ if t ∈ Ioo a b then f t else 0) =ᵐ[volume]
      fun t : ℝ ↦ if t ∈ Ioo a b then g t else 0 by
        filter_upwards [hae_Ioo] with t ht; by_cases htI : t ∈ Ioo a b <;> simp [htI, ht])
  filter_upwards [hae_img] with x hx hxΩ
  have hxeq : lineEquiv1.toMeasurableEquiv.symm x = x 0 := lineEquiv1_symm_apply x
  simpa only [Function.comp_apply, hxeq, mem_intervalDomain.1 hxΩ, ite_true] using hx

private lemma contDiffOn_one_of_hasDerivWithinAt {f f' : ℝ → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hf : ∀ x ∈ S, HasDerivWithinAt f (f' x) S x) (hf' : ContinuousOn f' S) : ContDiffOn ℝ 1 f S :=
  (contDiffOn_one_iff_derivWithin hS).mpr ⟨fun x hx ↦ (hf x hx).differentiableWithinAt,
    hf'.congr fun x hx ↦ (hf x hx).derivWithin (hS x hx)⟩

private lemma hasDerivWithinAt_primitive_Icc {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (c₀ : ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ c₀ + ∫ t in a..r, w t) (w x) (Icc a b) x := by
  let g : ℝ → ℝ := fun s ↦ w (projIcc a b hab s)
  have hg_cont : Continuous g :=
    hw.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2
  have hprim : HasDerivAt (fun r ↦ c₀ + ∫ s in a..r, g s) (w x) x := by
    simpa only [g, projIcc_of_mem hab hx] using
      (hg_cont.integral_hasStrictDerivAt a x).hasDerivAt.const_add c₀
  have hEq : ∀ r ∈ Icc a b, c₀ + (∫ s in a..r, w s) = c₀ + ∫ s in a..r, g s := fun r hr ↦
    congrArg (c₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) hr hs)])
  exact hprim.hasDerivWithinAt.congr hEq (hEq x hx)

/-- Embed any `C^1([a, b])` function vanishing at `a` and `b` into `H_0^1(a, b)` with matching
a.e. value and weak derivative. -/
theorem exists_w1p0_of_contDiffOn_Icc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b)) (hga : g a = 0) (hgb : g b = 0) :
    ∃ u : W1p0 volume (intervalDomain a b) 2,
      (W1p.value (u : W1p volume (intervalDomain a b) 2) =ᵐ[volume.restrict
        (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))] fun x ↦ g (x 0)) ∧
      (∀ᵐ x ∂volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))),
        W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 =
          derivWithin g (Icc a b) (x 0)) := by
  have := isFiniteMeasure_intervalDomain a b
  let g' : ℝ → ℝ := derivWithin g (Icc a b)
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    (hg.derivWithin (uniqueDiffOn_Icc hab) (m := 0) (by norm_num)).continuousOn
  let G : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ g (x 0)
  have hG_eq : G = g ∘ lineEquiv1.symm := funext fun x ↦ by simp [G, lineEquiv1_symm_apply]
  have hG_cd : ContDiffOn ℝ 1 G (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) :=
    hG_eq ▸ hg.comp (lineEquiv1.symm.contDiff.of_le le_top).contDiffOn
      fun _ hx ↦ Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
  have hG_grad : ∀ x ∈ (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))),
      gradient G x = lineEquiv1 (g' (x 0)) := fun x hx ↦ by
    have hxIoo : x 0 ∈ Ioo a b := mem_intervalDomain.1 hx
    have hdg : HasDerivAt g (g' (x 0)) (x 0) :=
      ((hg.differentiableOn one_ne_zero (x 0)
        (Ioo_subset_Icc_self hxIoo)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hxIoo.1 hxIoo.2)
    have hlin1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        lineEquiv1.symm.toContinuousLinearMap x := by
      convert (lineEquiv1.symm.toContinuousLinearMap).hasFDerivAt (x := x) using 1
      ext z; exact (lineEquiv1_symm_apply z).symm
    have hfd : HasFDerivAt G (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (lineEquiv1 (g' (x 0)))) x :=
      (hdg.comp_hasFDerivAt x hlin1).congr_fderiv (by
        ext y; rw [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.inner_map_eq_flip,
          RCLike.inner_apply, conj_trivial, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, mul_comm]; rfl)
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  obtain ⟨Cg', _, hCg'⟩ := exists_norm_bound_Icc hab.le hg'_cont
  have hgrad_memLp : MemLp (gradient G) 2
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
    MemLp.ae_eq (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ lineEquiv1 (g' (x 0)))
      (by filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
          exact (hG_grad x hx).symm)
      (MemLp.of_bound (lineEquiv1.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_comp_coord hg'_cont)) Cg'
        (by filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
            rw [LinearIsometryEquiv.norm_map]
            exact hCg' _ (Ioo_subset_Icc_self (mem_intervalDomain.1 hx))))
  obtain ⟨u₀, hu₀_val, hu₀_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hG_cd
    (memLp_comp_coord_of_continuousOn hab hg.continuousOn) hgrad_memLp
  have hcl : closure (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      lineEquiv1.symm ⁻¹' Icc a b :=
    (isClosed_Icc.preimage lineEquiv1.symm.continuous).closure_subset_iff.mpr fun _ hx ↦
      Ioo_subset_Icc_self (mem_intervalDomain.1 hx)
  have hfr : frontier (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      lineEquiv1.symm ⁻¹' {a, b} := by
    rw [coe_intervalDomain_eq_preimage1]
    exact (lineEquiv1.symm.continuous.frontier_preimage_subset _).trans
      (preimage_mono (frontier_Ioo hab).subset)
  have hu₀_mem : u₀ ∈ w1p0Submodule volume (intervalDomain a b) 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top isBounded_intervalDomain
      (hG_eq ▸
        (hg.continuousOn.comp lineEquiv1.symm.continuous.continuousOn fun _ hx ↦ hx).mono hcl)
      (fun x hx ↦ by
        rcases hfr hx with hxa | hxb
        · simp only [G, ← lineEquiv1_symm_apply, hxa, hga]
        · simp only [G, ← lineEquiv1_symm_apply, mem_singleton_iff.mp hxb, hgb]) hu₀_val
  refine ⟨⟨u₀, hu₀_mem⟩, hu₀_val, ?_⟩
  filter_upwards [hu₀_grad, ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx hxΩ
  rw [hx, hG_grad x hxΩ, lineEquiv1_apply_zero]

private lemma preimage_lineEquiv1_opens (a b : ℝ) :
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) =
      (lineEquiv1.toAffineIsometryEquiv : ℝ → EuclideanSpace ℝ (Fin 1)) ⁻¹'
        (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) :=
  (preimage_lineEquiv1_intervalDomain a b).symm

private noncomputable def toW1pIoo {a b : ℝ} (v : W1p0 volume (intervalDomain a b) 2) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  W1p.compAffineIsometryEquivL lineEquiv1.toAffineIsometryEquiv
    (preimage_lineEquiv1_opens a b) (v : W1p volume (intervalDomain a b) 2)

private lemma toW1pIoo_mem {a b : ℝ} (v : W1p0 volume (intervalDomain a b) 2) :
    toW1pIoo v ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  W1p.compAffineIsometryEquivL_mem_w1p0Submodule lineEquiv1.toAffineIsometryEquiv
    (preimage_lineEquiv1_opens a b) v.2

private lemma value_toW1pIoo_ae {a b : ℝ} (v : W1p0 volume (intervalDomain a b) 2) :
    W1p.value (toW1pIoo v) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ W1p.value (v : W1p volume (intervalDomain a b) 2) (lineEquiv1 t) :=
  W1p.value_compAffineIsometryEquivL_ae lineEquiv1.toAffineIsometryEquiv
    (preimage_lineEquiv1_opens a b) (v : W1p volume (intervalDomain a b) 2)

private lemma gradient_toW1pIoo_ae {a b : ℝ} (v : W1p0 volume (intervalDomain a b) 2) :
    W1p.gradient (toW1pIoo v) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ W1p.gradient (v : W1p volume (intervalDomain a b) 2) (lineEquiv1 t) 0 := by
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae lineEquiv1.toAffineIsometryEquiv
    (preimage_lineEquiv1_opens a b) (v : W1p volume (intervalDomain a b) 2)] with t ht
  simpa [toW1pIoo, lineEquiv1_symm_apply] using ht

private lemma gradient_testFunction_lineEquiv1_zero {a b : ℝ}
    (φ : 𝓓(intervalDomain a b, ℝ)) (t : ℝ) :
    gradient (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv1 t) 0 =
      deriv (fun s ↦ φ (lineEquiv1 s)) t := by
  have hdiff := φ.contDiff.differentiable (by norm_num) (lineEquiv1 t)
  have h1 : HasDerivAt (fun s ↦ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv1 s))
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv1 t)) (lineEquiv1 1)) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t lineEquiv1.toContinuousLinearMap.hasDerivAt
  have hgrad : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (gradient (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv1 t)) =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv1 t) :=
    (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).unique hdiff.hasFDerivAt
  rw [h1.deriv, ← hgrad, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    LinearIsometryEquiv.inner_map_eq_flip, RCLike.inner_apply, conj_trivial,
    lineEquiv1_symm_apply, mul_one]

private lemma measurePreserving_lineEquiv1_Ioo (a b : ℝ) :
    MeasurePreserving lineEquiv1 (volume.restrict (Ioo a b))
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have h1 : MeasurePreserving lineEquiv1
      (volume.restrict (lineEquiv1 ⁻¹' (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))))
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ((OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr).restrict_preimage
      (intervalDomain a b).isOpen.measurableSet
  rwa [preimage_lineEquiv1_intervalDomain] at h1

/-- Integration by parts for a classical solution of `IsLinearQuasiSLSolOn p 0 Q y (Icc a b)`
tested against any `v ∈ H_0^1(a, b)`. -/
theorem weak_ibp_of_isLinearQuasiSLSolOn_Icc {p Q y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hQ : ContinuousOn Q (Icc a b))
    (hy1 : ContDiffOn ℝ 1 y (Icc a b)) (hsol : IsLinearQuasiSLSolOn p 0 Q y (Icc a b))
    (v : W1p0 volume (intervalDomain a b) 2) :
    ∫ x in intervalDomain a b,
      (p (x 0) * derivWithin y (Icc a b) (x 0) *
          W1p.gradient (v : W1p volume (intervalDomain a b) 2) x 0 +
        Q (x 0) * y (x 0) * W1p.value (v : W1p volume (intervalDomain a b) 2) x) = 0 := by
  have := isFiniteMeasure_intervalDomain a b
  let A : ℝ → ℝ := fun t ↦ p t * derivWithin y (Icc a b) t
  let B : ℝ → ℝ := fun t ↦ Q t * y t
  have hA_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt A (B t) (Icc a b) t := fun t ht ↦ by
    simpa [A, B, quasiDerivWithin_apply] using (isLinearQuasiSLSolOn_iff.1 hsol).2 t ht
  have hA_cont : ContinuousOn A (Icc a b) := fun t ht ↦ (hA_deriv t ht).continuousWithinAt
  have hB_cont : ContinuousOn B (Icc a b) := hQ.mul hy1.continuousOn
  obtain ⟨CA, _, hCA⟩ := exists_norm_bound_Icc hab.le hA_cont
  have hgA_memLp : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ lineEquiv1 (A (x 0))) 2
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
    MemLp.of_bound (lineEquiv1.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_comp_coord hA_cont)) CA
      (by filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
          rw [LinearIsometryEquiv.norm_map]
          exact hCA _ (Ioo_subset_Icc_self (mem_intervalDomain.1 hx)))
  let gA : Lp (EuclideanSpace ℝ (Fin 1)) 2
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
    hgA_memLp.toLp (fun x ↦ lineEquiv1 (A (x 0)))
  let gB : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
    (memLp_comp_coord_of_continuousOn hab hB_cont).toLp (fun x ↦ B (x 0))
  let F : W1p volume (intervalDomain a b) 2 → ℝ :=
    fun u ↦ ⟪gA, W1p.gradientL u⟫_ℝ + ⟪gB, W1p.valueL u⟫_ℝ
  have hF_eq : ∀ u : W1p volume (intervalDomain a b) 2, F u =
      ∫ x in intervalDomain a b,
        (A (x 0) * W1p.gradient u x 0 + B (x 0) * W1p.value u x) := fun u ↦ by
    dsimp only [F]; rw [L2.inner_def, L2.inner_def, ← integral_add
      (L2.integrable_inner gA (W1p.gradientL u))
      (L2.integrable_inner gB (W1p.valueL u))]
    refine integral_congr_ae ?_
    filter_upwards [hgA_memLp.coeFn_toLp,
      (memLp_comp_coord_of_continuousOn hab hB_cont).coeFn_toLp] with x h1 h2
    rw [h1, h2, W1p.gradientL_apply, W1p.valueL_apply,
      LinearIsometryEquiv.inner_map_eq_flip, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial, lineEquiv1_symm_apply]
    ring
  have hF_closed : IsClosed {u : W1p volume (intervalDomain a b) 2 | F u = 0} :=
    isClosed_eq ((Continuous.inner continuous_const W1p.gradientL.continuous).add
      (Continuous.inner continuous_const W1p.valueL.continuous)) continuous_const
  suffices htest : ∀ φ : 𝓓(intervalDomain a b, ℝ),
      W1p.ofTestFunctionₗ volume (intervalDomain a b) 2 φ ∈
        {u : W1p volume (intervalDomain a b) 2 | F u = 0} by
    have hv := w1p0Submodule_subset_of_isClosed hF_closed htest v.2
    rw [mem_ofPred_eq, hF_eq] at hv; exact hv
  intro φ; rw [mem_ofPred_eq, hF_eq, setIntegral_intervalDomain_eq_intervalIntegral hab.le]
  let ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) :=
    lineEquiv1.symm.toContinuousLinearEquiv.transportTestFunction
      (fun x hx ↦ mem_intervalDomain.1 hx) φ
  have hψ_eq : (ψ : ℝ → ℝ) = fun s ↦ φ (lineEquiv1 s) := funext fun t ↦ by simp [ψ]
  have hψ_cont : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff.of_le (by norm_num)
  have hψa : (ψ : ℝ → ℝ) a = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (ψ.tsupport_subset h).1.ne rfl
  have hψb : (ψ : ℝ → ℝ) b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (ψ.tsupport_subset h).2.ne rfl
  have hgrad_ae : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      gradientTestFunctionLp (mu := volume) (Omega := intervalDomain a b) 2 φ x 0) =ᵐ[
      volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ gradient (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x 0 := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx; rw [hx]
  have hae : (fun t ↦ A (lineEquiv1 t 0) *
        W1p.gradient (W1p.ofTestFunctionₗ volume (intervalDomain a b) 2 φ) (lineEquiv1 t) 0 +
      B (lineEquiv1 t 0) *
        W1p.value (W1p.ofTestFunctionₗ volume (intervalDomain a b) 2 φ) (lineEquiv1 t)) =ᵐ[
      volume.restrict (Ioo a b)]
      fun t ↦ B t * (ψ : ℝ → ℝ) t + A t * deriv (ψ : ℝ → ℝ) t := by
    have hmp := measurePreserving_lineEquiv1_Ioo a b
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (W1p.value_ofTestFunctionₗ_ae (p := 2) φ),
      hmp.quasiMeasurePreserving.ae_eq_comp hgrad_ae] with t hv hg
    simp only [Function.comp_apply, W1p.gradient_ofTestFunctionₗ] at hv hg ⊢
    rw [hv, hg, lineEquiv1_apply_zero, gradient_testFunction_lineEquiv1_zero, hψ_eq]; ring
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab.le
    (hA_cont.mul hψ_cont.continuous.continuousOn)
    (fun t ht ↦ ((hA_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt.mul
      (hψ_cont.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
    (ContinuousOn.intervalIntegrable_of_Icc hab.le
      ((hB_cont.mul hψ_cont.continuous.continuousOn).add
        (hA_cont.mul (hψ_cont.continuous_deriv le_rfl).continuousOn)))
  simp only [Pi.mul_apply, hψa, hψb, mul_zero, sub_self] at hftc
  exact hftc

private lemma weakEigen_ae_const {p f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hf_int : IntegrableOn f (Ioo a b) volume)
    (u : W1p0 volume (intervalDomain a b) 2)
    (hu : ∀ w : W1p0 volume (intervalDomain a b) 2,
      ∫ x in intervalDomain a b,
        (p (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
            W1p.gradient (w : W1p volume (intervalDomain a b) 2) x 0 +
          f (x 0) * W1p.value (w : W1p volume (intervalDomain a b) 2) x) = 0) :
    ∃ c₀ : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b),
      p t * W1p.gradient (toW1pIoo u) t - (∫ s in a..t, f s) = c₀ := by
  have := Real.isFiniteMeasure_restrict_Ioo a b
  let ug : ℝ → ℝ := W1p.gradient (toW1pIoo u)
  let F : ℝ → ℝ := fun t ↦ ∫ s in a..t, f s
  have hF_cont : ContinuousOn F (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hf_int (left_mem_Icc.mpr hab.le)
  let g : ℝ → ℝ := fun t ↦ p t * ug t - F t
  obtain ⟨Cp, _, hCp⟩ := exists_norm_bound_Icc hab.le hp
  have hg_loc : LocallyIntegrableOn g (Ioo a b) volume := by
    have hpug : IntegrableOn (fun t ↦ p t * ug t) (Ioo a b) volume :=
      ((Lp.memLp (W1p.gradient (toW1pIoo u))).integrable one_le_two).bdd_mul (c := Cp)
        ((hp.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ hCp _ (Ioo_subset_Icc_self ht))
    exact (hpug.sub (hF_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).locallyIntegrableOn
  refine MeasureTheory.LocallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero
    hg_loc fun ψ hψ hψs ↦ ?_
  have hψc : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
  let φ : 𝓓(intervalDomain a b, ℝ) :=
    { toFun := fun x ↦ ψ (x 0)
      contDiff' := hψ.comp lineEquiv1.symm.contDiff
      hasCompactSupport' := hψc.comp_homeomorph lineEquiv1.symm.toHomeomorph
      tsupport_subset' := fun x hx ↦ by
        rw [SetLike.mem_coe, mem_intervalDomain]
        have hsupp : tsupport (fun y : EuclideanSpace ℝ (Fin 1) ↦ ψ (y 0)) ⊆
            lineEquiv1.symm ⁻¹' tsupport ψ :=
          closure_minimal (fun y hy ↦ subset_closure (by simpa [lineEquiv1_symm_apply] using hy))
            ((isClosed_tsupport ψ).preimage lineEquiv1.symm.continuous)
        simpa [lineEquiv1_symm_apply] using hψs (hsupp hx) }
  have hφt : ∀ t, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineEquiv1 t) = ψ t := fun t ↦ by
    change ψ (lineEquiv1 t 0) = ψ t; rw [lineEquiv1_apply_zero]
  have htest := hu ⟨W1p.ofTestFunctionₗ volume (intervalDomain a b) 2 φ,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [setIntegral_intervalDomain_eq_intervalIntegral hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at htest
  have hmp := measurePreserving_lineEquiv1_Ioo a b
  have hgrad_ae : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      gradientTestFunctionLp (mu := volume) (Omega := intervalDomain a b) 2 φ x 0) =ᵐ[
      volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ gradient (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x 0 := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx; rw [hx]
  have hae : (fun t ↦ p (lineEquiv1 t 0) *
        W1p.gradient (u : W1p volume (intervalDomain a b) 2) (lineEquiv1 t) 0 *
        W1p.gradient (W1p.ofTestFunctionₗ volume (intervalDomain a b) 2 φ) (lineEquiv1 t) 0 +
      f (lineEquiv1 t 0) *
        W1p.value (W1p.ofTestFunctionₗ volume (intervalDomain a b) 2 φ) (lineEquiv1 t)) =ᵐ[
      volume.restrict (Ioo a b)]
      fun t ↦ deriv ψ t * (p t * ug t) + ψ t * f t := by
    filter_upwards [gradient_toW1pIoo_ae u,
      hmp.quasiMeasurePreserving.ae_eq_comp (W1p.value_ofTestFunctionₗ_ae (p := 2) φ),
      hmp.quasiMeasurePreserving.ae_eq_comp hgrad_ae] with t hgu hv hg
    simp only [Function.comp_apply, W1p.gradient_ofTestFunctionₗ] at hv hg ⊢
    rw [← hgu, hv, hg, lineEquiv1_apply_zero, gradient_testFunction_lineEquiv1_zero,
      funext hφt, hφt]
    dsimp only [ug]; ring
  rw [MeasureTheory.integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le] at htest
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hab.le hψ1
    (intervalIntegrable_Ioo hab.le hf_int)
  simp only [smul_eq_mul, hψb, zero_mul, zero_sub] at hibp
  obtain ⟨Cdψ, _, hCdψ⟩ := exists_norm_bound_Icc hab.le (hψ1.continuous_deriv le_rfl).continuousOn
  obtain ⟨Cψ, _, hCψ⟩ := exists_norm_bound_Icc hab.le hψ.continuous.continuousOn
  have hi1 : IntervalIntegrable (fun t ↦ deriv ψ t * (p t * ug t)) volume a b :=
    intervalIntegrable_Ioo hab.le
      (((Lp.memLp (W1p.gradient (toW1pIoo u))).integrable one_le_two).bdd_mul
        (c := Cdψ * Cp)
        ((hψ1.continuous_deriv le_rfl).aestronglyMeasurable.mul
          ((hp.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
          rw [Pi.mul_apply, norm_mul]; exact mul_le_mul (hCdψ _ (Ioo_subset_Icc_self ht))
            (hCp _ (Ioo_subset_Icc_self ht)) (norm_nonneg _) (by positivity)) |>.congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring))
  have hi2 : IntervalIntegrable (fun t ↦ ψ t * f t) volume a b :=
    intervalIntegrable_Ioo hab.le
      (hf_int.bdd_mul (c := Cψ) hψ.continuous.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hCψ _ (Ioo_subset_Icc_self ht)))
  have hi3 : IntervalIntegrable (fun t ↦ deriv ψ t * F t) volume a b :=
    ((hψ1.continuous_deriv le_rfl).continuousOn.mul hF_cont).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_add hi1 hi2] at htest
  have hsub : ∫ t in a..b, deriv ψ t • g t =
      (∫ t in a..b, deriv ψ t * (p t * ug t)) - ∫ t in a..b, deriv ψ t * F t := by
    rw [← intervalIntegral.integral_sub hi1 hi3]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g, smul_eq_mul]; ring
  have hzero : ∫ t in a..b, deriv ψ t • g t = 0 := by linarith [htest, hibp, hsub]
  have hsupp : ∀ t ∉ Ioo a b, deriv ψ t • g t = 0 := fun t ht ↦ by
    have h0 : deriv ψ t = 0 :=
      Function.notMem_support.mp fun h ↦ ht (hψs (support_deriv_subset h))
    rw [h0, zero_smul]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset fun t ht ↦
    Ioo_subset_Ioc_self (not_not.mp fun h ↦ ht (hsupp t h))]
  exact hzero

/-- Regularity bridge: any weak eigenfunction `u ∈ H_0^1(a, b)` of the self-adjoint problem admits a
`C^1([a, b])` classical representative `y` vanishing at `a` and `b`. -/
theorem exists_contDiffOn_Icc_of_weakEigen {p Q ω : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (u : W1p0 volume (intervalDomain a b) 2)
    (hu : ∀ v : W1p0 volume (intervalDomain a b) 2,
      ∫ x in intervalDomain a b,
        (p (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
            W1p.gradient (v : W1p volume (intervalDomain a b) 2) x 0 +
          (Q (x 0) - lam * ω (x 0)) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
            W1p.value (v : W1p volume (intervalDomain a b) 2) x) = 0) :
    ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc a b) ∧
      IsLinearQuasiSLSolOn p 0 (fun x ↦ Q x - lam * ω x) y (Icc a b) ∧
      y a = 0 ∧ y b = 0 ∧
      (W1p.value (u : W1p volume (intervalDomain a b) 2) =ᵐ[volume.restrict
        (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))] fun x ↦ y (x 0)) := by
  have := Real.isFiniteMeasure_restrict_Ioo a b
  have hu_mem := toW1pIoo_mem u
  have hW_cont : ContinuousOn (fun t ↦ Q t - lam * ω t) (Icc a b) :=
    hQ.sub (continuousOn_const.mul hω)
  obtain ⟨CW, _, hCW⟩ := exists_norm_bound_Icc hab.le hW_cont
  let f : ℝ → ℝ := fun t ↦ (Q t - lam * ω t) * W1p.value (toW1pIoo u) t
  have hf_int : IntegrableOn f (Ioo a b) volume :=
    ((Lp.memLp (W1p.value (toW1pIoo u))).integrable one_le_two).bdd_mul (c := CW)
      ((hW_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ hCW _ (Ioo_subset_Icc_self ht))
  have hu' : ∀ w : W1p0 volume (intervalDomain a b) 2,
      ∫ x in intervalDomain a b,
        (p (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
            W1p.gradient (w : W1p volume (intervalDomain a b) 2) x 0 +
          f (x 0) * W1p.value (w : W1p volume (intervalDomain a b) 2) x) = 0 := fun w ↦ by
    have h1 := hu w
    rw [setIntegral_intervalDomain_eq_intervalIntegral hab.le] at h1 ⊢
    simp only [lineEquiv1_apply_zero] at h1 ⊢
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at h1 ⊢
    refine (MeasureTheory.integral_congr_ae ?_).symm.trans h1
    filter_upwards [value_toW1pIoo_ae u] with t ht
    exact congrArg (fun z ↦ p t *
      W1p.gradient (u : W1p volume (intervalDomain a b) 2) (lineEquiv1 t) 0 *
      W1p.gradient (w : W1p volume (intervalDomain a b) 2) (lineEquiv1 t) 0 +
      (Q t - lam * ω t) * z * W1p.value (w : W1p volume (intervalDomain a b) 2) (lineEquiv1 t))
      ht.symm
  obtain ⟨c₀, hg_ae_const⟩ := weakEigen_ae_const hab hp hf_int u hu'
  let F : ℝ → ℝ := fun t ↦ ∫ s in a..t, f s
  let r : ℝ → ℝ := fun t ↦ (F t + c₀) / p t
  have hr_cont : ContinuousOn r (Icc a b) :=
    ((TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hf_int (left_mem_Icc.mpr hab.le)).add continuousOn_const).div hp
      fun x hx ↦ (hp_pos x hx).ne'
  have hug_ae_r : W1p.gradient (toW1pIoo u) =ᵐ[volume.restrict (Ioo a b)] r := by
    filter_upwards [hg_ae_const, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hpt : p t ≠ 0 := (hp_pos t (Ioo_subset_Icc_self htI)).ne'
    dsimp only [r, F] at ht ⊢; field_simp [hpt]; linarith
  let y : ℝ → ℝ := fun t ↦ ∫ s in a..t, r s
  have hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (r t) (Icc a b) t := fun t ht ↦ by
    simpa [y] using hasDerivWithinAt_primitive_Icc hab.le hr_cont 0 ht
  have hy_cd : ContDiffOn ℝ 1 y (Icc a b) :=
    contDiffOn_one_of_hasDerivWithinAt (uniqueDiffOn_Icc hab) hy_deriv hr_cont
  have hyb : y b = 0 := by
    dsimp only [y]
    rw [← W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule hab.le hu_mem,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae hug_ae_r.symm
  have huv_ae_y : W1p.value (toW1pIoo u) =ᵐ[volume.restrict (Ioo a b)] y := by
    filter_upwards [W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule hu_mem,
      ae_restrict_mem measurableSet_Ioo] with t ht2 htI
    rw [ht2]; dsimp only [y]
    rw [intervalIntegral.integral_of_le htI.1.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le htI.1.le, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl htI.2.le) hug_ae_r)
  have hF_eq : ∀ t ∈ Icc a b, F t = ∫ s in a..t, (Q s - lam * ω s) * y s := fun t ht ↦ by
    dsimp only [F, f]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl ht.2) huv_ae_y]
      with s hs; rw [hs]
  have hF_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt F ((Q t - lam * ω t) * y t) (Icc a b) t :=
    fun t ht ↦ (hasDerivWithinAt_primitive_Icc hab.le (hW_cont.mul hy_cd.continuousOn) 0 ht).congr
      (fun s hs ↦ by rw [hF_eq s hs]; simp) (by rw [hF_eq t ht]; simp)
  have hsol : IsLinearQuasiSLSolOn p 0 (fun x ↦ Q x - lam * ω x) y (Icc a b) := by
    refine isLinearQuasiSLSolOn_iff.mpr ⟨hy_cd.differentiableOn one_ne_zero, fun t ht ↦ ?_⟩
    have hpqd : ∀ s ∈ Icc a b, p s * quasiDerivWithin 0 y (Icc a b) s = F s + c₀ := fun s hs ↦ by
      rw [quasiDerivWithin_apply, Pi.zero_apply, zero_mul, add_zero,
        (hy_deriv s hs).derivWithin (uniqueDiffOn_Icc hab s hs)]
      dsimp only [r]; field_simp [(hp_pos s hs).ne']
    simpa only [Pi.zero_apply, zero_mul, zero_add] using
      ((hF_deriv t ht).add_const c₀).congr hpqd (hpqd t ht)
  refine ⟨y, hy_cd, hsol, intervalIntegral.integral_same, hyb, ?_⟩
  have hae_Ioo : (fun t ↦ W1p.value (u : W1p volume (intervalDomain a b) 2) (lineEquiv1 t)) =ᵐ[
      volume.restrict (Ioo a b)] y := (value_toW1pIoo_ae u).symm.trans huv_ae_y
  have himg := ae_intervalDomain_of_ae_Ioo hae_Ioo
  filter_upwards [himg] with x hx
  have hxeq : lineEquiv1 (x 0) = x := by
    rw [← lineEquiv1_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  simpa only [hxeq] using hx

/-! ### 4. Symmetric Bilinear and Weighted Inner Product Forms on `H_0^1(a, b)` -/

private noncomputable def bilinOn (p Q : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) : ℝ :=
  ∫ x in Ω,
    (p (x 0) * W1p.gradient (u : W1p volume Ω 2) x 0 * W1p.gradient (v : W1p volume Ω 2) x 0 +
      Q (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)

private noncomputable def innerOn (ω : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) : ℝ :=
  ∫ x in Ω,
    ω (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x

/-- Symmetric energy bilinear form `∫_a^b (p u' v' + Q u v) dx` on `H_0^1(a, b)`. -/
noncomputable def quasiSLBilin (p Q : ℝ → ℝ) (a b : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) : ℝ :=
  bilinOn p Q (intervalDomain a b) u v

theorem quasiSLBilin_def (p Q : ℝ → ℝ) (a b : ℝ) :
    quasiSLBilin p Q a b = fun u v : W1p0 volume (intervalDomain a b) 2 ↦
      ∫ x in intervalDomain a b,
        (p (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
            W1p.gradient (v : W1p volume (intervalDomain a b) 2) x 0 +
          Q (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
            W1p.value (v : W1p volume (intervalDomain a b) 2) x) := by rfl

@[simp, grind =]
theorem quasiSLBilin_apply (p Q : ℝ → ℝ) (a b : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) :
    quasiSLBilin p Q a b u v =
      ∫ x in intervalDomain a b,
        (p (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
            W1p.gradient (v : W1p volume (intervalDomain a b) 2) x 0 +
          Q (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
            W1p.value (v : W1p volume (intervalDomain a b) 2) x) := by rfl

/-- Weighted `L^2` inner product `∫_a^b ω u v dx` on `H_0^1(a, b)`. -/
noncomputable def quasiSLInner (ω : ℝ → ℝ) (a b : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) : ℝ :=
  innerOn ω (intervalDomain a b) u v

theorem quasiSLInner_def (ω : ℝ → ℝ) (a b : ℝ) :
    quasiSLInner ω a b = fun u v : W1p0 volume (intervalDomain a b) 2 ↦
      ∫ x in intervalDomain a b,
        ω (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
          W1p.value (v : W1p volume (intervalDomain a b) 2) x := by rfl

@[simp, grind =]
theorem quasiSLInner_apply (ω : ℝ → ℝ) (a b : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) :
    quasiSLInner ω a b u v =
      ∫ x in intervalDomain a b,
        ω (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
          W1p.value (v : W1p volume (intervalDomain a b) 2) x := by rfl

theorem quasiSLBilin_self (p Q : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLBilin p Q a b u u = quasiSLNumerator p Q a b u :=
  setIntegral_congr_fun (intervalDomain a b).isOpen.measurableSet fun _ _ ↦ by ring

theorem quasiSLInner_self (ω : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLInner ω a b u u = quasiSLDenominator ω a b u :=
  setIntegral_congr_fun (intervalDomain a b).isOpen.measurableSet fun _ _ ↦ by ring

private lemma bilinOn_comm (p Q : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) : bilinOn p Q Ω u v = bilinOn p Q Ω v u :=
  setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by ring

private lemma innerOn_comm (ω : ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (u v : W1p0 volume Ω 2) : innerOn ω Ω u v = innerOn ω Ω v u :=
  setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by ring

theorem quasiSLBilin_comm (p Q : ℝ → ℝ) (a b : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) :
    quasiSLBilin p Q a b u v = quasiSLBilin p Q a b v u :=
  bilinOn_comm p Q (intervalDomain a b) u v

theorem quasiSLInner_comm (ω : ℝ → ℝ) (a b : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) :
    quasiSLInner ω a b u v = quasiSLInner ω a b v u :=
  innerOn_comm ω (intervalDomain a b) u v

private lemma innerOn_integrable {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hω : ContinuousOn ω (Icc a b)) (u v : W1p0 volume Ω 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ω (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_Icc hab.le hω
  have hasm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ((hω.mono Ioo_subset_Icc_self).comp
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0).continuousOn
      hΩ).aestronglyMeasurable Ω.isOpen.measurableSet
  exact (((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable_mul
    (Lp.memLp (W1p.value (v : W1p volume Ω 2)))).bdd_mul (c := C) hasm
    (by filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact hC _ (Ioo_subset_Icc_self (hΩ x hx)))).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)

private lemma bilinOn_integrable {p Q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (u v : W1p0 volume Ω 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      p (x 0) * W1p.gradient (u : W1p volume Ω 2) x 0 * W1p.gradient (v : W1p volume Ω 2) x 0 +
        Q (x 0) * W1p.value (u : W1p volume Ω 2) x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨Cp, _, hCp⟩ := exists_norm_bound_Icc hab.le hp
  have hasm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ p (x 0))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ((hp.mono Ioo_subset_Icc_self).comp
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0).continuousOn
      hΩ).aestronglyMeasurable Ω.isOpen.measurableSet
  have hcoord : ∀ g : Lp (EuclideanSpace ℝ (Fin 1)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
      MemLp (fun x ↦ g x 0) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := fun g ↦
    MemLp.of_le (Lp.memLp (f := g))
      ((by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0).comp_aestronglyMeasurable
        (Lp.memLp (f := g)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g x) 0)
  exact ((((hcoord (W1p.gradient (u : W1p volume Ω 2))).integrable_mul
    (hcoord (W1p.gradient (v : W1p volume Ω 2)))).bdd_mul (c := Cp) hasm
    (by filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact hCp _ (Ioo_subset_Icc_self (hΩ x hx)))).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)).add
    (innerOn_integrable hab hΩ hQ u v)

theorem quasiSLInner_integrable {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hω : ContinuousOn ω (Icc a b)) (u v : W1p0 volume (intervalDomain a b) 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ω (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
        W1p.value (v : W1p volume (intervalDomain a b) 2) x)
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
  innerOn_integrable hab (fun _ hx ↦ mem_intervalDomain.1 hx) hω u v

theorem quasiSLBilin_integrable {p Q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (u v : W1p0 volume (intervalDomain a b) 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      p (x 0) * W1p.gradient (u : W1p volume (intervalDomain a b) 2) x 0 *
          W1p.gradient (v : W1p volume (intervalDomain a b) 2) x 0 +
        Q (x 0) * W1p.value (u : W1p volume (intervalDomain a b) 2) x *
          W1p.value (v : W1p volume (intervalDomain a b) 2) x)
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
  bilinOn_integrable hab (fun _ hx ↦ mem_intervalDomain.1 hx) hp hQ u v

private lemma value_add_ae_on {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (u₁ u₂ : W1p0 volume Ω 2) :
    W1p.value ((u₁ + u₂ : W1p0 volume Ω 2) : W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ W1p.value (u₁ : W1p volume Ω 2) x + W1p.value (u₂ : W1p volume Ω 2) x := by
  let v₁ : W1p volume Ω 2 := u₁
  let v₂ : W1p volume Ω 2 := u₂
  have h : W1p.value (v₁ + v₂) = W1p.value v₁ + W1p.value v₂ := by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  change W1p.value (v₁ + v₂) =ᵐ[_] _; rw [h]; exact Lp.coeFn_add _ _

private lemma value_smul_ae_on {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (c : ℝ)
    (u : W1p0 volume Ω 2) :
    W1p.value ((c • u : W1p0 volume Ω 2) : W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ c * W1p.value (u : W1p volume Ω 2) x := by
  let v : W1p volume Ω 2 := u
  have h : W1p.value (c • v) = c • W1p.value v := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  change W1p.value (c • v) =ᵐ[_] _; rw [h]
  filter_upwards [Lp.coeFn_smul c (W1p.value v)] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul, v]

private lemma gradient_add_ae_on {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (u₁ u₂ : W1p0 volume Ω 2) :
    W1p.gradient ((u₁ + u₂ : W1p0 volume Ω 2) : W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ W1p.gradient (u₁ : W1p volume Ω 2) x + W1p.gradient (u₂ : W1p volume Ω 2) x := by
  let v₁ : W1p volume Ω 2 := u₁
  let v₂ : W1p volume Ω 2 := u₂
  have h : W1p.gradient (v₁ + v₂) = W1p.gradient v₁ + W1p.gradient v₂ := by
    rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  change W1p.gradient (v₁ + v₂) =ᵐ[_] _; rw [h]; exact Lp.coeFn_add _ _

private lemma gradient_smul_ae_on {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (c : ℝ)
    (u : W1p0 volume Ω 2) :
    W1p.gradient ((c • u : W1p0 volume Ω 2) : W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ c • W1p.gradient (u : W1p volume Ω 2) x := by
  let v : W1p volume Ω 2 := u
  have h : W1p.gradient (c • v) = c • W1p.gradient v := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  change W1p.gradient (c • v) =ᵐ[_] _; rw [h]; exact Lp.coeFn_smul c _

private lemma bilinOn_add_left {p Q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (hΩ : ∀ x ∈ Ω, x 0 ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (u₁ u₂ v : W1p0 volume Ω 2) :
    bilinOn p Q Ω (u₁ + u₂) v = bilinOn p Q Ω u₁ v + bilinOn p Q Ω u₂ v := by
  simp only [bilinOn]
  refine (MeasureTheory.integral_congr_ae ?_).trans
    (integral_add (bilinOn_integrable hab hΩ hp hQ u₁ v) (bilinOn_integrable hab hΩ hp hQ u₂ v))
  filter_upwards [gradient_add_ae_on u₁ u₂, value_add_ae_on u₁ u₂] with x hg hv
  rw [hg, hv, PiLp.add_apply]; ring

private lemma bilinOn_smul_left (p Q : ℝ → ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (c : ℝ)
    (u v : W1p0 volume Ω 2) : bilinOn p Q Ω (c • u) v = c * bilinOn p Q Ω u v := by
  simp only [bilinOn, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [gradient_smul_ae_on c u, value_smul_ae_on c u] with x hg hv
  rw [hg, hv, PiLp.smul_apply, smul_eq_mul]; ring

theorem quasiSLBilin_add_left {p Q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (u₁ u₂ v : W1p0 volume (intervalDomain a b) 2) :
    quasiSLBilin p Q a b (u₁ + u₂) v = quasiSLBilin p Q a b u₁ v + quasiSLBilin p Q a b u₂ v :=
  bilinOn_add_left hab (fun _ hx ↦ mem_intervalDomain.1 hx) hp hQ u₁ u₂ v

theorem quasiSLBilin_smul_left {p Q : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) :
    quasiSLBilin p Q a b (c • u) v = c * quasiSLBilin p Q a b u v :=
  bilinOn_smul_left p Q c u v

theorem quasiSLBilin_zero_left {p Q : ℝ → ℝ} {a b : ℝ}
    (v : W1p0 volume (intervalDomain a b) 2) : quasiSLBilin p Q a b 0 v = 0 := by
  simpa using quasiSLBilin_smul_left (p := p) (Q := Q) (a := a) (b := b) 0 v v

theorem quasiSLInner_add_left {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hω : ContinuousOn ω (Icc a b)) (u₁ u₂ v : W1p0 volume (intervalDomain a b) 2) :
    quasiSLInner ω a b (u₁ + u₂) v = quasiSLInner ω a b u₁ v + quasiSLInner ω a b u₂ v := by
  simp only [quasiSLInner, innerOn]
  refine (MeasureTheory.integral_congr_ae ?_).trans
    (integral_add (quasiSLInner_integrable hab hω u₁ v) (quasiSLInner_integrable hab hω u₂ v))
  filter_upwards [value_add_ae_on u₁ u₂] with x hx; rw [hx]; ring

theorem quasiSLInner_smul_left {ω : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (u v : W1p0 volume (intervalDomain a b) 2) :
    quasiSLInner ω a b (c • u) v = c * quasiSLInner ω a b u v := by
  simp only [quasiSLInner, innerOn, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [value_smul_ae_on c u] with x hx; rw [hx]; ring

theorem quasiSLInner_zero_left {ω : ℝ → ℝ} {a b : ℝ}
    (v : W1p0 volume (intervalDomain a b) 2) : quasiSLInner ω a b 0 v = 0 := by
  simpa using quasiSLInner_smul_left (ω := ω) (a := a) (b := b) 0 v v

end Papers.arxiv_2508_12369
