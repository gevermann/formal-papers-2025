module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Li, Le Zhang, "Enhanced dissipation and
   Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross
   section", arXiv:2510.13097 (v1), https://arxiv.org/abs/2510.13097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13097.ProductSemigroup
public import Papers.arxiv_2510_13097.ShearOperator

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Separable Shear Operator Tensor Domain and Fiber Slicing

This module formalizes the tensor-product Sobolev preliminaries for Section 4 (`lines 2161–2178`)
of `arXiv:2510.13097v1` under standard Lean axioms:
1. Continuity of the separable velocity profile `separableProfile v` on `closure (boxOpens Ω)`
   (`continuousOn_separableProfile`).
2. Rank-one coordinate tensor products `prodCoordW12` in `MagneticSchrodinger.ComplexW12` on
   `boxOpens Ω`, together with their `L²` embedding (`toLp_prodCoordW12`) and coordinatewise weak
   partial derivatives (`reGrad_prodCoordW12_ae`, `imGrad_prodCoordW12_ae`).
3. One-dimensional fiber slicing of bounded-support `ComplexW12` test functions on `boxOpens Ω`
   (`ae_exists_complexW12_slice_of_isBoundedSupportW12`).

## Main declarations

* `Papers.arxiv_2510_13097.continuousOn_separableProfile`
* `Papers.arxiv_2510_13097.prodCoordW12`
* `Papers.arxiv_2510_13097.toLp_prodCoordW12`
* `Papers.arxiv_2510_13097.reGrad_prodCoordW12_ae`
* `Papers.arxiv_2510_13097.imGrad_prodCoordW12_ae`
* `Papers.arxiv_2510_13097.ae_exists_complexW12_slice_of_isBoundedSupportW12`

## Source correspondence

* `arXiv:2510.13097v1`, Section 4 (`lines 2164–2178`):
  - Separable velocity profile continuity and rank-one tensor-product Sobolev structure:
    `continuousOn_separableProfile`, `prodCoordW12`, `toLp_prodCoordW12`,
    `reGrad_prodCoordW12_ae`, `imGrad_prodCoordW12_ae`,
    `ae_exists_complexW12_slice_of_isBoundedSupportW12`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13097

open ContinuousLinearMap Filter MagneticSchrodinger MagneticSchrodinger.ComplexW12 MeasureTheory
  Metric Set TauCeti TauCeti.Semigroups TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace
  NNReal Topology

private abbrev BoxE (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev μBox {d : ℕ} (Ω : Fin d → Opens ℝ) : Measure (BoxE d) :=
  volume.restrict (boxOpens Ω : Set (BoxE d))

/-! ### Section 1: Continuity of separable profiles and coordinate Fubini splitting -/

private lemma continuousOn_sum_finset {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} {ι : Type*} (I : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a J ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a J)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {ι : Type*} (I : Finset ι) (f : ι → Lp E p μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ I, f i) x = ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero E p μ] with x hx
      simpa using hx
  | insert a J ha ih =>
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ J, f i), ih] with x hadd hJ
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hJ]

private lemma ae_ae_snd_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {P : α × β → Prop}
    (h : ∀ᵐ p ∂μ.prod ν, P p) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) := by
  have hmp : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.tendsto_ae.eventually h)

/-- If each one-dimensional velocity profile `v j` is continuous on `closure (Ω j)`, then the
separable profile `separableProfile v` is continuous on `closure (boxOpens Ω)`. -/
theorem continuousOn_separableProfile {d : ℕ} {Ω : Fin d → Opens ℝ} {v : Fin d → ℝ → ℝ}
    (hv : ∀ j : Fin d, ContinuousOn (v j) (closure (Ω j : Set ℝ))) :
    ContinuousOn (separableProfile v)
      (closure (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [separableProfile_def]
  refine continuousOn_sum_finset Finset.univ fun j _ ↦ ?_
  have hmaps₀ : MapsTo (EuclideanSpace.proj j) (boxOpens Ω : Set (BoxE d)) (Ω j : Set ℝ) :=
    fun y hy ↦ (mem_boxOpens_iff.mp hy) j
  exact (hv j).comp (EuclideanSpace.proj j).continuous.continuousOn
    (hmaps₀.closure (EuclideanSpace.proj j).continuous)

private def insertCoord {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) : BoxE (n + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) j t y')

private def splitMeasEquiv {n : ℕ} (j : Fin (n + 1)) : ℝ × (Fin n → ℝ) ≃ᵐ BoxE (n + 1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))

private lemma splitMeasEquiv_apply {n : ℕ} (j : Fin (n + 1)) (p : ℝ × (Fin n → ℝ)) :
    splitMeasEquiv j p = insertCoord j p.1 p.2 := rfl

@[simp]
private lemma insertCoord_apply_same {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) :
    insertCoord j t y' j = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) ↦ ℝ) j t y'

@[simp]
private lemma insertCoord_apply_succAbove {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ)
    (i : Fin n) : insertCoord j t y' (j.succAbove i) = y' i :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) ↦ ℝ) j t y' i

private lemma continuous_insertCoord_uncurry {n : ℕ} (j : Fin (n + 1)) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ insertCoord j p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  rcases eq_or_ne k j with rfl | hkj
  · change Continuous (fun p : ℝ × (Fin n → ℝ) ↦
      Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) k p.1 p.2 k)
    simp_rw [Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) ↦ ℝ)]
    exact continuous_fst
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
    change Continuous (fun p : ℝ × (Fin n → ℝ) ↦
      Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) j p.1 p.2 (j.succAbove i))
    simp_rw [Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) ↦ ℝ)]
    exact (continuous_apply i).comp continuous_snd

private lemma insertCoord_eq_affine {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) :
    insertCoord j t y' = insertCoord j 0 y' + t • EuclideanSpace.single j 1 := by
  ext k
  rcases eq_or_ne k j with rfl | hkj
  · simp [EuclideanSpace.single]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
    simp [EuclideanSpace.single, hkj]

private lemma insertCoord_add {n : ℕ} (j : Fin (n + 1)) (t s : ℝ) (y' : Fin n → ℝ) :
    insertCoord j (t + s) y' = insertCoord j t y' + s • EuclideanSpace.single j 1 := by
  rw [insertCoord_eq_affine j (t + s) y', insertCoord_eq_affine j t y', add_smul, add_assoc]

private lemma lineDeriv_comp_insertCoord {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j : Fin (n + 1)) (ψ : BoxE (n + 1) → F) (t : ℝ) (y' : Fin n → ℝ) :
    lineDeriv ℝ (fun r ↦ ψ (insertCoord j r y')) t 1 =
      lineDeriv ℝ ψ (insertCoord j t y') (EuclideanSpace.single j 1) := by
  simp only [lineDeriv, smul_eq_mul, mul_one, insertCoord_add]

private lemma abs_le_norm_insertCoord {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) :
    |t| ≤ ‖insertCoord j t y'‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (insertCoord j t y') j

private lemma measurePreserving_splitMeasEquiv_volume {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (splitMeasEquiv j)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (BoxE (n + 1))) := by
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  let e₂ := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have h1 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm e₁
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (n + 1))).symm e₂.symm
  exact h1.trans h2

private lemma measurePreserving_splitMeasEquiv_restrict {n : ℕ} (j : Fin (n + 1))
    (s : Set ℝ) (B : Set (Fin n → ℝ)) :
    MeasurePreserving (splitMeasEquiv j)
      ((volume.restrict s).prod (volume.restrict B))
      (volume.restrict { y : BoxE (n + 1) |
        y j ∈ s ∧ (fun i : Fin n ↦ y (j.succAbove i)) ∈ B }) := by
  let W : Set (BoxE (n + 1)) := { y | y j ∈ s ∧ (fun i : Fin n ↦ y (j.succAbove i)) ∈ B }
  have hpre : splitMeasEquiv j ⁻¹' W = s ×ˢ B := by
    ext ⟨t, y'⟩
    simp [W, splitMeasEquiv_apply]
  have hmp := (measurePreserving_splitMeasEquiv_volume j).restrict_preimage_emb
    (splitMeasEquiv j).measurableEmbedding W
  rwa [hpre, ← Measure.prod_restrict] at hmp

private lemma measurePreserving_splitMeasEquiv_boxOpens {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (j : Fin (n + 1)) :
    MeasurePreserving (splitMeasEquiv j)
      ((volume.restrict (Ω j : Set ℝ)).prod
        (Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ)))
      (μBox Ω) := by
  have hbox : { y : BoxE (n + 1) |
      y j ∈ (Ω j : Set ℝ) ∧
        (fun i : Fin n ↦ y (j.succAbove i)) ∈
          Set.univ.pi fun i : Fin n ↦ (Ω (j.succAbove i) : Set ℝ) } =
      (boxOpens Ω : Set (BoxE (n + 1))) := by
    ext y
    rw [SetLike.mem_coe, mem_boxOpens_iff]
    refine ⟨fun ⟨hj, hi⟩ k ↦ ?_, fun hy ↦ ⟨hy j, fun i _ ↦ hy (j.succAbove i)⟩⟩
    rcases eq_or_ne k j with rfl | hkj
    · exact hj
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
      exact hi i trivial
  have hpi : (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi fun i : Fin n ↦ (Ω (j.succAbove i) : Set ℝ)) =
      Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ) :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _
  have hmp := measurePreserving_splitMeasEquiv_restrict j (Ω j : Set ℝ)
    (Set.univ.pi fun i : Fin n ↦ (Ω (j.succAbove i) : Set ℝ))
  rwa [hbox, hpi] at hmp

/-! ### Section 2: Rank-one coordinate tensor products in `ComplexW12` -/

private def complexDeriv1DLp (U : Opens ℝ) (h : ComplexW12 volume U) :
    Lp ℂ 2 (volume.restrict (U : Set ℝ)) :=
  Complex.ofRealCLM.compLpL 2 _ (reGrad h) +
    Complex.I • Complex.ofRealCLM.compLpL 2 _ (imGrad h)

private lemma coeFn_complexDeriv1DLp (U : Opens ℝ) (h : ComplexW12 volume U) :
    ∀ᵐ t ∂volume.restrict (U : Set ℝ),
      complexDeriv1DLp U h t = (reGrad h t : ℂ) + Complex.I * (imGrad h t : ℂ) := by
  let rLp := Complex.ofRealCLM.compLpL 2 (volume.restrict (U : Set ℝ)) (reGrad h)
  let iLp := Complex.ofRealCLM.compLpL 2 (volume.restrict (U : Set ℝ)) (imGrad h)
  filter_upwards [Lp.coeFn_add rLp (Complex.I • iLp), Lp.coeFn_smul Complex.I iLp,
    Complex.ofRealCLM.coeFn_compLpL (reGrad h),
    Complex.ofRealCLM.coeFn_compLpL (imGrad h)] with t ha hs hr hi
  change (rLp + Complex.I • iLp) t = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi]; rfl

private lemma hasWeakLineDerivOn_w1p_1D (U : Opens ℝ) (w : W1p volume U 2) :
    HasWeakLineDerivOn volume U (W1p.value w) (W1p.gradient w) 1 := by
  refine ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn 1).congr_ae_deriv ?_
  exact ae_of_all _ fun t ↦ by simp [innerSL_apply_apply]

private lemma hasWeakLineDerivOn_complexW12_1D (U : Opens ℝ) (h : ComplexW12 volume U) :
    HasWeakLineDerivOn volume U (ComplexW12.toLp h) (complexDeriv1DLp U h) 1 := by
  have hre := (hasWeakLineDerivOn_w1p_1D U h.re).clm_comp Complex.ofRealCLM
  have him := ((hasWeakLineDerivOn_w1p_1D U h.im).clm_comp Complex.ofRealCLM).clm_comp
    (lsmul ℝ ℂ Complex.I)
  refine (hre.add him).congr_ae ?_ |>.congr_ae_deriv ?_
  · filter_upwards [toLp_apply_ae h] with t ht
    rw [ht, rePart_apply, imPart_apply]; simp [Pi.add_apply]
  · filter_upwards [coeFn_complexDeriv1DLp U h] with t ht
    rw [ht, reGrad_apply, imGrad_apply]; simp [Pi.add_apply]

private def sliceTestFunction {n : ℕ} {Ω : Fin (n + 1) → Opens ℝ} (j : Fin (n + 1))
    (ψ : 𝓓(boxOpens Ω, ℝ)) (y' : Fin n → ℝ) : 𝓓(Ω j, ℝ) := by
  have haff : ContDiff ℝ ∞ (fun t : ℝ ↦ insertCoord j t y') := by
    rw [show (fun t : ℝ ↦ insertCoord j t y') =
      fun t : ℝ ↦ insertCoord j 0 y' + t • EuclideanSpace.single j 1 from
      funext fun t ↦ insertCoord_eq_affine j t y']
    fun_prop
  refine ⟨fun t ↦ ψ (insertCoord j t y'), ψ.contDiff.comp haff, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : BoxE (n + 1))
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun t ht ↦ ?_
    have hin : insertCoord j t y' ∈ tsupport (ψ : BoxE (n + 1) → ℝ) :=
      subset_tsupport _ (Function.mem_support.mp ht)
    have hle : |t| ≤ R := (abs_le_norm_insertCoord j t y').trans
      (mem_closedBall_zero_iff.mp (hR hin))
    exact abs_le.mp hle
  · intro t ht
    have hin : insertCoord j t y' ∈ tsupport (ψ : BoxE (n + 1) → ℝ) :=
      tsupport_comp_subset_preimage (ψ : BoxE (n + 1) → ℝ) haff.continuous ht
    have hbox := mem_boxOpens_iff.mp (ψ.tsupport_subset hin) j
    simpa using hbox

private def partialCoordLp {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ j : Fin d, ComplexW12 volume (Ω j)) (j : Fin d) : Lp ℂ 2 (μBox Ω) :=
  prodCoordLp Ω (Function.update (fun i ↦ ComplexW12.toLp (g i)) j (complexDeriv1DLp (Ω j) (g j)))

private lemma hasWeakLineDerivOn_prodCoordLp {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ i : Fin d, ComplexW12 volume (Ω i)) (j : Fin d) :
    HasWeakLineDerivOn volume (boxOpens Ω)
      (prodCoordLp Ω (fun i ↦ ComplexW12.toLp (g i)))
      (partialCoordLp Ω g j) (EuclideanSpace.single j 1) := by
  rcases d with _ | n; · exact j.elim0
  let f : ∀ i : Fin (n + 1), Lp ℂ 2 (volume.restrict (Ω i : Set ℝ)) :=
    fun i ↦ ComplexW12.toLp (g i)
  let uLp := prodCoordLp Ω f
  let pLp := partialCoordLp Ω g j
  have hu_loc : LocallyIntegrableOn uLp (boxOpens Ω) volume := Lp.locallyIntegrableOn uLp one_le_two
  have hp_loc : LocallyIntegrableOn pLp (boxOpens Ω) volume := Lp.locallyIntegrableOn pLp one_le_two
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu_loc, hp_loc, fun ψ ↦ ?_⟩
  let μ_j := volume.restrict (Ω j : Set ℝ)
  let ν_j := Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ)
  have hmp := measurePreserving_splitMeasEquiv_boxOpens Ω j
  let F₁ : BoxE (n + 1) → ℂ := fun y ↦
    lineDeriv ℝ (ψ : BoxE (n + 1) → ℝ) y (EuclideanSpace.single j 1) • uLp y
  let F₂ : BoxE (n + 1) → ℂ := fun y ↦ (ψ : BoxE (n + 1) → ℝ) y • pLp y
  have hint₁ : Integrable (fun x ↦ F₁ (splitMeasEquiv j x)) (μ_j.prod ν_j) :=
    (hmp.integrable_comp_emb (splitMeasEquiv j).measurableEmbedding).mpr
      (integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc ψ _).integrableOn
  have hint₂ : Integrable (fun x ↦ F₂ (splitMeasEquiv j x)) (μ_j.prod ν_j) :=
    (hmp.integrable_comp_emb (splitMeasEquiv j).measurableEmbedding).mpr
      (ψ.integrable_smul hp_loc).integrableOn
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ,
    ← setIntegral_smul_eq_integral_smul ψ]
  change ∫ y, F₁ y ∂μBox Ω = -∫ y, F₂ y ∂μBox Ω
  rw [← hmp.integral_comp (splitMeasEquiv j).measurableEmbedding F₁,
    ← hmp.integral_comp (splitMeasEquiv j).measurableEmbedding F₂,
    integral_prod_symm _ hint₁, integral_prod_symm _ hint₂, ← integral_neg]
  have hu_ae := ae_ae_snd_of_ae_prod <|
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_prodCoordLp Ω f)
  have hp_ae := ae_ae_snd_of_ae_prod <|
    hmp.quasiMeasurePreserving.ae_eq_comp
      (coeFn_prodCoordLp Ω (Function.update f j (complexDeriv1DLp (Ω j) (g j))))
  refine integral_congr_ae ?_
  filter_upwards [hu_ae, hp_ae] with y' hu_t hp_t
  let P' : ℂ := ∏ i : Fin n, f (j.succAbove i) (y' i)
  let ψ₁ : 𝓓(Ω j, ℝ) := sliceTestFunction j ψ y'
  have h1 : ∫ t, F₁ (splitMeasEquiv j (t, y')) ∂μ_j =
      (∫ t in (Ω j : Set ℝ), lineDeriv ℝ (ψ₁ : ℝ → ℝ) t 1 • f j t) * P' := by
    rw [← integral_mul_const]
    refine integral_congr_ae (hu_t.mono fun t ht ↦ ?_)
    dsimp only [F₁, Function.comp_apply, uLp] at ht ⊢
    rw [splitMeasEquiv_apply] at ht ⊢
    dsimp only at ht ⊢
    rw [ht, Fin.prod_univ_succAbove _ j, insertCoord_apply_same]
    have htail : (∏ i : Fin n, f (j.succAbove i) (insertCoord j t y' (j.succAbove i))) = P' :=
      Finset.prod_congr rfl fun i _ ↦ by rw [insertCoord_apply_succAbove]
    rw [htail, ← lineDeriv_comp_insertCoord j (ψ : BoxE (n + 1) → ℝ) t y']
    change lineDeriv ℝ (ψ₁ : ℝ → ℝ) t 1 • (f j t * P') =
      (lineDeriv ℝ (ψ₁ : ℝ → ℝ) t 1 • f j t) * P'
    rw [Complex.real_smul, Complex.real_smul, mul_assoc]
  have h2 : ∫ t, F₂ (splitMeasEquiv j (t, y')) ∂μ_j =
      (∫ t in (Ω j : Set ℝ), (ψ₁ : ℝ → ℝ) t • complexDeriv1DLp (Ω j) (g j) t) * P' := by
    rw [← integral_mul_const]
    refine integral_congr_ae (hp_t.mono fun t ht ↦ ?_)
    dsimp only [pLp, F₂, Function.comp_apply, partialCoordLp] at ht ⊢
    rw [splitMeasEquiv_apply] at ht ⊢
    dsimp only at ht ⊢
    rw [ht, Fin.prod_univ_succAbove _ j, Function.update_self, insertCoord_apply_same]
    have htail : (∏ i : Fin n, Function.update f j (complexDeriv1DLp (Ω j) (g j))
        (j.succAbove i) (insertCoord j t y' (j.succAbove i))) = P' :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne j i), insertCoord_apply_succAbove]
    rw [htail]
    change (ψ₁ : ℝ → ℝ) t • (complexDeriv1DLp (Ω j) (g j) t * P') =
      ((ψ₁ : ℝ → ℝ) t • complexDeriv1DLp (Ω j) (g j) t) * P'
    rw [Complex.real_smul, Complex.real_smul, mul_assoc]
  rw [h1, h2, setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ₁,
    setIntegral_smul_eq_integral_smul ψ₁,
    (hasWeakLineDerivOn_complexW12_1D (Ω j) (g j)).integral_lineDeriv_smul_eq_neg_integral_smul ψ₁,
    neg_mul]

private lemma hasWeakFDerivOn_prodCoordLp {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ i : Fin d, ComplexW12 volume (Ω i)) :
    HasWeakFDerivOn volume (boxOpens Ω)
      (prodCoordLp Ω (fun i ↦ ComplexW12.toLp (g i)))
      (fun y : BoxE d ↦ ∑ j : Fin d,
        (EuclideanSpace.proj j).smulRight (partialCoordLp Ω g j y)) := by
  let uLp := prodCoordLp Ω (fun i ↦ ComplexW12.toLp (g i))
  refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall
    (Lp.locallyIntegrableOn uLp one_le_two) fun j ↦ ?_
  have hb : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis j = EuclideanSpace.single j 1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hb]
  refine (hasWeakLineDerivOn_prodCoordLp Ω g j).congr_ae_deriv (ae_of_all _ fun y ↦ ?_)
  symm
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.proj, EuclideanSpace.single]
  · intro k _ hkj
    simp [EuclideanSpace.proj, EuclideanSpace.single, hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def prodCoordGradPartLp {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ i : Fin d, ComplexW12 volume (Ω i)) (L : ℂ →L[ℝ] ℝ) : Lp (BoxE d) 2 (μBox Ω) :=
  ∑ j : Fin d, ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single j 1)).compLpL 2 (μBox Ω) (L.compLpL 2 (μBox Ω) (partialCoordLp Ω g j))

private lemma coeFn_prodCoordGradPartLp {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ i : Fin d, ComplexW12 volume (Ω i)) (L : ℂ →L[ℝ] ℝ) :
    ∀ᵐ y ∂μBox Ω, prodCoordGradPartLp Ω g L y =
      ∑ j : Fin d, L (partialCoordLp Ω g j y) • EuclideanSpace.single j 1 := by
  let singleCLM (j : Fin d) : ℝ →L[ℝ] BoxE d :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j 1)
  have h1 := lp_coeFn_finset_sum Finset.univ fun j : Fin d ↦
    (singleCLM j).compLpL 2 (μBox Ω) (L.compLpL 2 (μBox Ω) (partialCoordLp Ω g j))
  have h2 := ae_all_iff.mpr fun j : Fin d ↦
    (singleCLM j).coeFn_compLpL (L.compLpL 2 (μBox Ω) (partialCoordLp Ω g j))
  have h3 := ae_all_iff.mpr fun j : Fin d ↦ L.coeFn_compLpL (partialCoordLp Ω g j)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  dsimp only [prodCoordGradPartLp]
  rw [hy1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hy2 j, hy3 j]; rfl

private def prodCoordRealW1p {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ i : Fin d, ComplexW12 volume (Ω i)) (L : ℂ →L[ℝ] ℝ) :
    W1p volume (boxOpens Ω) 2 := by
  let uLp := prodCoordLp Ω (fun i ↦ ComplexW12.toLp (g i))
  let vLp : Lp ℝ 2 (μBox Ω) := L.compLpL 2 (μBox Ω) uLp
  have hF := (hasWeakFDerivOn_prodCoordLp Ω g).clm_comp L
  refine W1p.mk vLp (prodCoordGradPartLp Ω g L)
    ((hF.congr_ae (L.coeFn_compLpL uLp).symm).congr_ae_deriv ?_)
  filter_upwards [coeFn_prodCoordGradPartLp Ω g L] with y hy
  ext w
  rw [hy]
  simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, map_sum, map_smul, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwj : ⟪EuclideanSpace.single j (1 : ℝ), w⟫_ℝ = w j := by
    simp [EuclideanSpace.inner_single_left]
  rw [hwj]; exact mul_comm (w j) _

/-- Rank-one coordinate product `y ↦ ∏ j, g j (y j)` in `ComplexW12 volume (boxOpens Ω)`. -/
def prodCoordW12 {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ j : Fin d, ComplexW12 volume (Ω j)) : ComplexW12 volume (boxOpens Ω) :=
  ofPair (prodCoordRealW1p Ω g Complex.reCLM) (prodCoordRealW1p Ω g Complex.imCLM)

@[simp]
theorem toLp_prodCoordW12 {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ j : Fin d, ComplexW12 volume (Ω j)) :
    ComplexW12.toLp (prodCoordW12 Ω g) =
      prodCoordLp Ω (fun j ↦ ComplexW12.toLp (g j)) := by
  let uLp := prodCoordLp Ω (fun j ↦ ComplexW12.toLp (g j))
  apply Lp.ext
  filter_upwards [toLp_apply_ae (prodCoordW12 Ω g),
    Complex.reCLM.coeFn_compLpL uLp, Complex.imCLM.coeFn_compLpL uLp] with y hy hre him
  rw [hy, rePart_apply, imPart_apply]
  dsimp only [prodCoordW12]
  rw [re_ofPair, im_ofPair]
  dsimp only [prodCoordRealW1p]
  rw [W1p.value_mk, W1p.value_mk, hre, him]
  simpa only [Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I] using
    Complex.re_add_im (uLp y)

private lemma gradCoord_prodCoordRealW1p_ae {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ i : Fin d, ComplexW12 volume (Ω i)) (L : ℂ →L[ℝ] ℝ) (j : Fin d) :
    ∀ᵐ y ∂μBox Ω, W1p.gradient (prodCoordRealW1p Ω g L) y j =
      L (partialCoordLp Ω g j y) := by
  filter_upwards [coeFn_prodCoordGradPartLp Ω g L] with y hy
  dsimp only [prodCoordRealW1p]
  rw [W1p.gradient_mk, hy, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro i _ hij
    simp [EuclideanSpace.single, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Coordinatewise almost-everywhere formula for the real weak gradient of `prodCoordW12`. -/
theorem reGrad_prodCoordW12_ae {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ i : Fin d, ComplexW12 volume (Ω i)) (j : Fin d) :
    ∀ᵐ y ∂volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))),
      reGrad (prodCoordW12 Ω g) y j =
        (prodCoordLp Ω (Function.update (fun i ↦ ComplexW12.toLp (g i)) j
          (Complex.ofRealCLM.compLpL 2 _ (reGrad (g j)) +
            Complex.I • Complex.ofRealCLM.compLpL 2 _ (imGrad (g j)))) y).re := by
  rw [reGrad_apply]; dsimp only [prodCoordW12]; rw [re_ofPair]
  exact gradCoord_prodCoordRealW1p_ae Ω g Complex.reCLM j

/-- Coordinatewise almost-everywhere formula for the imaginary weak gradient of `prodCoordW12`. -/
theorem imGrad_prodCoordW12_ae {d : ℕ} (Ω : Fin d → Opens ℝ)
    (g : ∀ i : Fin d, ComplexW12 volume (Ω i)) (j : Fin d) :
    ∀ᵐ y ∂volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))),
      imGrad (prodCoordW12 Ω g) y j =
        (prodCoordLp Ω (Function.update (fun i ↦ ComplexW12.toLp (g i)) j
          (Complex.ofRealCLM.compLpL 2 _ (reGrad (g j)) +
            Complex.I • Complex.ofRealCLM.compLpL 2 _ (imGrad (g j)))) y).im := by
  rw [imGrad_apply]; dsimp only [prodCoordW12]; rw [im_ofPair]
  exact gradCoord_prodCoordRealW1p_ae Ω g Complex.imCLM j

/-! ### Section 3: Fiber slicing of bounded-support `ComplexW12` test functions -/

private lemma ae_memLp_two_slice {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → F} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x ↦ f (x, y)) 2 μ := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_m (y : β) : AEStronglyMeasurable (fun x ↦ f₀ (x, y)) μ :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hae := ae_ae_snd_of_ae_prod hf.aestronglyMeasurable.ae_eq_mk
  filter_upwards [hae, (hf.integrable_norm_pow two_ne_zero).prod_left_ae] with y hy hint
  exact (memLp_two_iff_integrable_sq_norm
    ((hf₀_m y).congr (hy.mono fun _ hx ↦ hx.symm))).mpr hint

private abbrev RatInterval (U : Opens ℝ) :=
  { q : ℚ × ℚ // (q.1 : ℝ) < q.2 ∧ Icc (q.1 : ℝ) q.2 ⊆ (U : Set ℝ) }

private lemma exists_ratInterval_of_mem {U : Opens ℝ} {t : ℝ} (ht : t ∈ U) :
    ∃ q : RatInterval U, t ∈ Ioo (q.1.1 : ℝ) q.1.2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp U.isOpen t ht
  obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (sub_lt_self t hδ)
  obtain ⟨q₂, hq₂_lt, hq₂_gt⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  refine ⟨⟨(q₁, q₂), hq₁_gt.trans hq₂_lt, fun s hs ↦ hball ?_⟩, hq₁_gt, hq₂_lt⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma tendsto_zero_of_tsum_ne_top {a : ℕ → ℝ≥0∞} (h : (∑' r : ℕ, a r) ≠ ⊤) :
    Tendsto a atTop (𝓝 0) := by
  have hsum : Summable (fun r : ℕ ↦ (a r).toReal) := ENNReal.summable_toReal h
  have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr fun r ↦ ?_
  have hr : a r ≠ ⊤ := fun htop ↦ h (tsum_eq_top_of_eq_top ⟨r, htop⟩)
  exact ENNReal.ofReal_toReal hr

private lemma ae_w1p_slice_on_ratBox {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ) (j : Fin (n + 1))
    (w : W1p volume (boxOpens Ω) 2) (q : RatInterval (Ω j))
    (b : ∀ i : Fin n, RatInterval (Ω (j.succAbove i))) :
    let I : Set ℝ := Ioo (q.1.1 : ℝ) q.1.2
    let B' : Set (Fin n → ℝ) := Set.univ.pi fun i : Fin n ↦ Ioo ((b i).1.1 : ℝ) (b i).1.2
    ∀ᵐ y' : Fin n → ℝ ∂volume, y' ∈ B' →
      LocallyIntegrableOn (fun t ↦ (boxOpens Ω : Set (BoxE (n + 1))).indicator (W1p.value w)
        (insertCoord j t y')) I volume →
      LocallyIntegrableOn (fun t ↦ (boxOpens Ω : Set (BoxE (n + 1))).indicator
        (fun y ↦ W1p.gradient w y j) (insertCoord j t y')) I volume →
      HasWeakLineDerivOn volume ⟨I, isOpen_Ioo⟩
        (fun t ↦ (boxOpens Ω : Set (BoxE (n + 1))).indicator (W1p.value w) (insertCoord j t y'))
        (fun t ↦ (boxOpens Ω : Set (BoxE (n + 1))).indicator (fun y ↦ W1p.gradient w y j)
          (insertCoord j t y')) 1 := by
  intro I B'
  let SΩ : Set (BoxE (n + 1)) := (boxOpens Ω : Set (BoxE (n + 1)))
  have hΩm : NullMeasurableSet SΩ volume := (boxOpens Ω).isOpen.measurableSet.nullMeasurableSet
  let U : BoxE (n + 1) → ℝ := SΩ.indicator (W1p.value w)
  let G : BoxE (n + 1) → ℝ := SΩ.indicator (fun y ↦ W1p.gradient w y j)
  have hU_m : MemLp U 2 volume := (memLp_indicator_iff_restrict hΩm).mpr (Lp.memLp (W1p.value w))
  have hG_m : MemLp G 2 volume := (memLp_indicator_iff_restrict hΩm).mpr
    ((EuclideanSpace.proj j : BoxE (n + 1) →L[ℝ] ℝ).comp_memLp' (Lp.memLp (W1p.gradient w)))
  have hU_loc : LocallyIntegrable U volume := hU_m.locallyIntegrable one_le_two
  have hG_loc : LocallyIntegrable G volume := hG_m.locallyIntegrable one_le_two
  have hind : HasWeakLineDerivOn volume (boxOpens Ω) U G (EuclideanSpace.single j 1) := by
    refine (((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn
      (EuclideanSpace.single j 1)).congr_ae_deriv ?_).indicator
    exact ae_of_all _ fun y ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  let I_cl : Set ℝ := Icc (q.1.1 : ℝ) q.1.2
  let B'_cl : Set (Fin n → ℝ) := Set.univ.pi fun i : Fin n ↦ Icc ((b i).1.1 : ℝ) (b i).1.2
  let W_set : Set (BoxE (n + 1)) := { y | y j ∈ I ∧ (fun i ↦ y (j.succAbove i)) ∈ B' }
  have hW_open : IsOpen W_set := by
    have heq : W_set = ((EuclideanSpace.proj j) ⁻¹' I) ∩
        ⋂ i : Fin n, (EuclideanSpace.proj (j.succAbove i)) ⁻¹' Ioo ((b i).1.1 : ℝ) (b i).1.2 := by
      ext y; simp [W_set, B', EuclideanSpace.proj]
    rw [heq]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous).inter
      (isOpen_iInter_of_finite fun i ↦
        isOpen_Ioo.preimage (EuclideanSpace.proj (j.succAbove i)).continuous)
  let W : Opens (BoxE (n + 1)) := ⟨W_set, hW_open⟩
  let K_set : Set (BoxE (n + 1)) :=
    (fun p : ℝ × (Fin n → ℝ) ↦ insertCoord j p.1 p.2) '' (I_cl ×ˢ B'_cl)
  have hK_cpt : IsCompact K_set :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image
      (continuous_insertCoord_uncurry j)
  have hWK : W_set ⊆ K_set := fun y ⟨hyI, hyB⟩ ↦
    ⟨(y j, fun i ↦ y (j.succAbove i)),
      ⟨Ioo_subset_Icc_self hyI, fun i _ ↦ Ioo_subset_Icc_self (hyB i trivial)⟩, by
        ext k; rcases eq_or_ne k j with rfl | hkj
        · simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj; simp⟩
  have hKΩ : K_set ⊆ SΩ := by
    rintro _ ⟨⟨t, y'⟩, ⟨ht, hy'⟩, rfl⟩
    rw [SetLike.mem_coe, mem_boxOpens_iff]; intro k
    rcases eq_or_ne k j with rfl | hkj
    · simpa using q.2.2 ht
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
      simpa using (b i).2.2 (hy' i trivial)
  have hclW_K : closure (W : Set (BoxE (n + 1))) ⊆ K_set := closure_minimal hWK hK_cpt.isClosed
  have hW_cpt : IsCompact (closure (W : Set (BoxE (n + 1)))) :=
    hK_cpt.of_isClosed_subset isClosed_closure hclW_K
  obtain ⟨ρ, hρ, hsupp⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := volume) hW_cpt (hclW_K.trans hKΩ)
  let u_seq (m : ℕ) := (ρ m).normed volume ⋆[lsmul ℝ ℝ, volume] U
  let g_seq (m : ℕ) := (ρ m).normed volume ⋆[lsmul ℝ ℝ, volume] G
  have hu_cont (m : ℕ) : Continuous (u_seq m) :=
    (ρ m).hasCompactSupport_normed.continuous_convolution_left _ (ρ m).continuous_normed hU_loc
  have hg_cont (m : ℕ) : Continuous (g_seq m) :=
    (ρ m).hasCompactSupport_normed.continuous_convolution_left _ (ρ m).continuous_normed hG_loc
  have hweak_m (m : ℕ) {y' : Fin n → ℝ} (hy' : y' ∈ B') :
      HasWeakLineDerivOn volume ⟨I, isOpen_Ioo⟩
        (fun t ↦ u_seq m (insertCoord j t y')) (fun t ↦ g_seq m (insertCoord j t y')) 1 := by
    have hins_c : Continuous (fun t : ℝ ↦ insertCoord j t y') :=
      (continuous_insertCoord_uncurry j).comp (continuous_id.prodMk continuous_const)
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (((hu_cont m).comp hins_c).locallyIntegrable.locallyIntegrableOn I)
      (((hg_cont m).comp hins_c).locallyIntegrable.locallyIntegrableOn I) fun t ht ↦ ?_
    have hxW : insertCoord j t y' ∈ (W : Set (BoxE (n + 1))) := by
      refine ⟨by simpa using ht, fun i _ ↦ ?_⟩
      simpa using hy' i trivial
    have hld := hind.hasLineDerivAt_convolution_right hU_loc _ (ρ m).contDiff_normed
      (ρ m).hasCompactSupport_normed (insertCoord j t y') (hsupp m _ hxW)
    rw [convolution_flip, convolution_flip] at hld
    simpa only [HasLineDerivAt, smul_eq_mul, mul_one, insertCoord_add] using hld
  have hU_tend : Tendsto (fun m ↦ ∫⁻ x in W_set, ‖u_seq m x - U x‖ₑ ∂volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_setLIntegral_enorm_normed_convolution_sub hρ hU_loc hK_cpt)
      (fun _ ↦ bot_le) fun _ ↦ lintegral_mono_set hWK
  have hG_tend : Tendsto (fun m ↦ ∫⁻ x in W_set, ‖g_seq m x - G x‖ₑ ∂volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_setLIntegral_enorm_normed_convolution_sub hρ hG_loc hK_cpt)
      (fun _ ↦ bot_le) fun _ ↦ lintegral_mono_set hWK
  let E_seq (m : ℕ) : ℝ≥0∞ := (∫⁻ x in W_set, ‖u_seq m x - U x‖ₑ ∂volume) +
    (∫⁻ x in W_set, ‖g_seq m x - G x‖ₑ ∂volume)
  have hE_tend : Tendsto E_seq atTop (𝓝 0) := by simpa using hU_tend.add hG_tend
  have hex_sub (r : ℕ) : ∃ m : ℕ, E_seq m ≤ (2⁻¹ : ℝ≥0∞) ^ r := by
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ r := ENNReal.pow_pos (by simp) r
    obtain ⟨m, hm⟩ := ((tendsto_order.mp hE_tend).2 _ hpos).exists
    exact ⟨m, hm.le⟩
  choose σ hσ using hex_sub
  have hB'_meas : MeasurableSet B' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  let errF (H : BoxE (n + 1) → ℝ≥0∞) (y' : Fin n → ℝ) : ℝ≥0∞ :=
    B'.indicator (fun z ↦ ∫⁻ t in I, H (insertCoord j t z) ∂volume) y'
  have herr_props {H : BoxE (n + 1) → ℝ≥0∞} (hH : AEMeasurable H volume) :
      AEMeasurable (errF H) volume ∧ ∫⁻ y', errF H y' ∂volume = ∫⁻ x in W_set, H x ∂volume := by
    have hmp_I := measurePreserving_splitMeasEquiv_restrict j I Set.univ
    have hH_univ : AEMeasurable (H ∘ splitMeasEquiv j) ((volume.restrict I).prod volume) := by
      rw [Measure.restrict_univ] at hmp_I
      exact (hH.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
        hmp_I.quasiMeasurePreserving
    have hae_m : AEMeasurable (errF H) volume := hH_univ.lintegral_prod_left'.indicator hB'_meas
    have hmp_W := measurePreserving_splitMeasEquiv_restrict j I B'
    have hH_W : AEMeasurable (H ∘ splitMeasEquiv j)
        ((volume.restrict I).prod (volume.restrict B')) :=
      (hH.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
        hmp_W.quasiMeasurePreserving
    refine ⟨hae_m, ?_⟩
    calc ∫⁻ y', errF H y' ∂volume
        = ∫⁻ y' in B', ∫⁻ t in I, (H ∘ splitMeasEquiv j) (t, y') ∂volume := by
          rw [lintegral_indicator hB'_meas]; rfl
      _ = ∫⁻ p, (H ∘ splitMeasEquiv j) p ∂((volume.restrict I).prod (volume.restrict B')) :=
          (lintegral_prod_symm _ hH_W).symm
      _ = ∫⁻ x in W_set, H x ∂volume :=
          hmp_W.lintegral_comp_emb (splitMeasEquiv j).measurableEmbedding H
  let dU (r : ℕ) : BoxE (n + 1) → ℝ≥0∞ := fun x ↦ ‖u_seq (σ r) x - U x‖ₑ
  let dG (r : ℕ) : BoxE (n + 1) → ℝ≥0∞ := fun x ↦ ‖g_seq (σ r) x - G x‖ₑ
  have hdU_m (r : ℕ) : AEMeasurable (dU r) volume :=
    ((hu_cont (σ r)).aestronglyMeasurable.sub hU_m.aestronglyMeasurable).eNorm
  have hdG_m (r : ℕ) : AEMeasurable (dG r) volume :=
    ((hg_cont (σ r)).aestronglyMeasurable.sub hG_m.aestronglyMeasurable).eNorm
  have hsum_m (r : ℕ) : AEMeasurable (fun y' ↦ errF (dU r) y' + errF (dG r) y') volume :=
    (herr_props (hdU_m r)).1.add (herr_props (hdG_m r)).1
  have htsum_lt : ∫⁻ y', (∑' r : ℕ, (errF (dU r) y' + errF (dG r) y')) ∂volume < ⊤ := by
    rw [lintegral_tsum hsum_m]
    have hle : (∑' r : ℕ, ∫⁻ y', (errF (dU r) y' + errF (dG r) y') ∂volume) ≤
        ∑' r : ℕ, (2⁻¹ : ℝ≥0∞) ^ r := by
      refine tsum_le_tsum fun r ↦ ?_
      rw [lintegral_add_left' (herr_props (hdU_m r)).1,
        (herr_props (hdU_m r)).2, (herr_props (hdG_m r)).2]
      exact hσ r
    refine lt_of_le_of_lt hle ?_
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
    norm_num
  have hae_fin : ∀ᵐ y' ∂volume, (∑' r : ℕ, (errF (dU r) y' + errF (dG r) y')) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hsum_m) htsum_lt.ne
  filter_upwards [hae_fin] with y' hfin hy' hlocU hlocG
  have ht0 := tendsto_zero_of_tsum_ne_top hfin.ne
  have htU : Tendsto (fun r ↦ ∫⁻ t in I, ‖u_seq (σ r) (insertCoord j t y') -
      U (insertCoord j t y')‖ₑ ∂volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 (fun _ ↦ bot_le) fun r ↦ by
      have heq : errF (dU r) y' = _ := indicator_of_mem hy' _
      exact heq ▸ le_self_add
  have htG : Tendsto (fun r ↦ ∫⁻ t in I, ‖g_seq (σ r) (insertCoord j t y') -
      G (insertCoord j t y')‖ₑ ∂volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 (fun _ ↦ bot_le) fun r ↦ by
      have heq : errF (dG r) y' = _ := indicator_of_mem hy' _
      exact heq ▸ le_add_self
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub hlocU hlocG
    (fun r ↦ hweak_m (σ r) hy') htU htG

private lemma ae_exists_w1p_slice {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ) (j : Fin (n + 1))
    (w : W1p volume (boxOpens Ω) 2) :
    ∀ᵐ y' ∂Measure.pi (fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ)),
      ∃ w₁ : W1p volume (Ω j) 2,
        (∀ᵐ t ∂volume.restrict (Ω j : Set ℝ), W1p.value w₁ t = W1p.value w (insertCoord j t y')) ∧
        (∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
          W1p.gradient w₁ t = W1p.gradient w (insertCoord j t y') j) := by
  let μ_j := volume.restrict (Ω j : Set ℝ)
  let ν_j := Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ)
  let SΩ : Set (BoxE (n + 1)) := (boxOpens Ω : Set (BoxE (n + 1)))
  let U : BoxE (n + 1) → ℝ := SΩ.indicator (W1p.value w)
  let G : BoxE (n + 1) → ℝ := SΩ.indicator (fun y ↦ W1p.gradient w y j)
  have hmp := measurePreserving_splitMeasEquiv_boxOpens Ω j
  have hU_m_prod : MemLp (fun p : ℝ × (Fin n → ℝ) ↦ W1p.value w (insertCoord j p.1 p.2))
      2 (μ_j.prod ν_j) := (Lp.memLp (W1p.value w)).comp_measurePreserving hmp
  have hG_m_prod : MemLp (fun p : ℝ × (Fin n → ℝ) ↦ W1p.gradient w (insertCoord j p.1 p.2) j)
      2 (μ_j.prod ν_j) :=
    ((EuclideanSpace.proj j : BoxE (n + 1) →L[ℝ] ℝ).comp_memLp'
      (Lp.memLp (W1p.gradient w))).comp_measurePreserving hmp
  have hpi : (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi fun i : Fin n ↦ (Ω (j.succAbove i) : Set ℝ)) = ν_j :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _
  have hy'_mem : ∀ᵐ y' ∂ν_j, ∀ i : Fin n, y' i ∈ Ω (j.succAbove i) := by
    rw [← hpi]
    exact (ae_restrict_mem (MeasurableSet.univ_pi fun i ↦ (Ω (j.succAbove i)).isOpen.measurableSet)
      ).mono fun y' hy' i ↦ hy' i trivial
  have hbox_all : ∀ᵐ y' ∂ν_j, ∀ (q : RatInterval (Ω j))
      (b : ∀ i : Fin n, RatInterval (Ω (j.succAbove i))),
      y' ∈ (Set.univ.pi fun i : Fin n ↦ Ioo ((b i).1.1 : ℝ) (b i).1.2) →
      LocallyIntegrableOn (fun t ↦ U (insertCoord j t y')) (Ioo (q.1.1 : ℝ) q.1.2) volume →
      LocallyIntegrableOn (fun t ↦ G (insertCoord j t y')) (Ioo (q.1.1 : ℝ) q.1.2) volume →
      HasWeakLineDerivOn volume ⟨Ioo (q.1.1 : ℝ) q.1.2, isOpen_Ioo⟩
        (fun t ↦ U (insertCoord j t y')) (fun t ↦ G (insertCoord j t y')) 1 := by
    rw [← hpi]
    refine ae_restrict_of_ae (ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun b ↦ ?_)
    exact ae_w1p_slice_on_ratBox Ω j w q b
  filter_upwards [hy'_mem, ae_memLp_two_slice hU_m_prod, ae_memLp_two_slice hG_m_prod, hbox_all]
    with y' hy' hm_val hm_grad hloc_box
  have hins_mem {t : ℝ} (ht : t ∈ Ω j) : insertCoord j t y' ∈ SΩ := by
    rw [SetLike.mem_coe, mem_boxOpens_iff]; intro k
    rcases eq_or_ne k j with rfl | hkj
    · simpa using ht
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
      simpa using hy' i
  have hU_eq : ∀ t ∈ (Ω j : Set ℝ), U (insertCoord j t y') = W1p.value w (insertCoord j t y') :=
    fun t ht ↦ indicator_of_mem (hins_mem ht) _
  have hG_eq : ∀ t ∈ (Ω j : Set ℝ),
      G (insertCoord j t y') = W1p.gradient w (insertCoord j t y') j :=
    fun t ht ↦ indicator_of_mem (hins_mem ht) _
  have hloc_I {F_in F_out : ℝ → ℝ} (hm : MemLp F_in 2 μ_j)
      (heq : ∀ t ∈ (Ω j : Set ℝ), F_out t = F_in t) (q : RatInterval (Ω j)) :
      LocallyIntegrableOn F_out (Ioo (q.1.1 : ℝ) q.1.2) volume := by
    let Iq := Ioo (q.1.1 : ℝ) q.1.2
    have hsub : Iq ⊆ (Ω j : Set ℝ) := Ioo_subset_Icc_self.trans q.2.2
    have hfin : IsFiniteMeasure (volume.restrict Iq) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hm_I : MemLp F_in 2 (volume.restrict Iq) :=
      hm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hint_I : IntegrableOn F_out Iq volume :=
      (hm_I.integrable one_le_two).congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (heq t (hsub ht)).symm)
    exact hint_I.locallyIntegrableOn
  have hw_U : HasWeakLineDerivOn volume (Ω j) (fun t ↦ U (insertCoord j t y'))
      (fun t ↦ G (insertCoord j t y')) 1 := by
    rw [hasWeakLineDerivOn_iff_locally]
    intro t ht
    obtain ⟨q, htq⟩ := exists_ratInterval_of_mem ht
    choose b hb using fun i : Fin n ↦ exists_ratInterval_of_mem (hy' i)
    exact ⟨⟨Ioo (q.1.1 : ℝ) q.1.2, isOpen_Ioo⟩, htq,
      hloc_box q b (fun i _ ↦ hb i) (hloc_I hm_val hU_eq q) (hloc_I hm_grad hG_eq q)⟩
  have hw_fderiv : HasWeakFDerivOn volume (Ω j) (hm_val.toLp _)
      (fun t ↦ innerSL ℝ (hm_grad.toLp _ t)) := by
    refine (Module.Basis.singleton Unit ℝ).hasWeakFDerivOn_of_forall
      (Lp.locallyIntegrableOn _ one_le_two) fun _ ↦ ?_
    have hb1 : Module.Basis.singleton Unit ℝ () = (1 : ℝ) := Module.Basis.singleton_apply Unit ℝ ()
    rw [hb1]
    refine (hw_U.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [ae_restrict_mem (Ω j).isOpen.measurableSet, hm_val.coeFn_toLp] with t ht hto
      rw [hU_eq t ht, hto]
    · filter_upwards [ae_restrict_mem (Ω j).isOpen.measurableSet, hm_grad.coeFn_toLp] with t ht hto
      rw [hG_eq t ht, innerSL_apply_apply, real_inner_comm, hto]; simp
  refine ⟨W1p.mk (hm_val.toLp _) (hm_grad.toLp _) hw_fderiv, ?_, ?_⟩
  · exact hm_val.coeFn_toLp.mono fun t ht ↦ by rw [W1p.value_mk]; exact ht
  · exact hm_grad.coeFn_toLp.mono fun t ht ↦ by rw [W1p.gradient_mk]; exact ht

/-- Almost every one-dimensional coordinate fiber of a bounded-support `ComplexW12` function on
`boxOpens Ω` defines a bounded-support `ComplexW12` function on `Ω j` whose value and weak
derivatives agree a.e. with the restricted fiber values and `j`-th partial weak derivatives. -/
theorem ae_exists_complexW12_slice_of_isBoundedSupportW12 {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (j : Fin (n + 1)) {φ : ComplexW12 volume (boxOpens Ω)}
    (hφ : IsBoundedSupportW12 (boxOpens Ω) φ) :
    ∀ᵐ y' ∂Measure.pi (fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ)),
      ∃ φ₁ : ComplexW12 volume (Ω j),
        IsBoundedSupportW12 (Ω j) φ₁ ∧
        (∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
          ComplexW12.toLp φ₁ t = ComplexW12.toLp φ (WithLp.toLp 2 (j.insertNth t y'))) ∧
        (∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
          reGrad φ₁ t = reGrad φ (WithLp.toLp 2 (j.insertNth t y')) j) ∧
        (∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
          imGrad φ₁ t = imGrad φ (WithLp.toLp 2 (j.insertNth t y')) j) := by
  obtain ⟨R, hR, hsupp⟩ := (isBoundedSupportW12_iff (boxOpens Ω) φ).mp hφ
  have hmp := measurePreserving_splitMeasEquiv_boxOpens Ω j
  have htoLp_ae := ae_ae_snd_of_ae_prod <|
    hmp.quasiMeasurePreserving.tendsto_ae.eventually (toLp_apply_ae φ)
  have hsupp_ae := ae_ae_snd_of_ae_prod <|
    hmp.quasiMeasurePreserving.tendsto_ae.eventually hsupp
  filter_upwards [ae_exists_w1p_slice Ω j φ.re, ae_exists_w1p_slice Ω j φ.im, htoLp_ae, hsupp_ae]
    with y' ⟨wre, hwre_v, hwre_g⟩ ⟨wim, hwim_v, hwim_g⟩ htoLp_t hsupp_t
  let φ₁ : ComplexW12 volume (Ω j) := ofPair wre wim
  have hval : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      ComplexW12.toLp φ₁ t = ComplexW12.toLp φ (insertCoord j t y') := by
    filter_upwards [toLp_apply_ae φ₁, hwre_v, hwim_v, htoLp_t] with t h1 hrv hiv h2
    dsimp only [φ₁] at h1
    rw [h1, rePart_apply, imPart_apply, re_ofPair, im_ofPair, hrv, hiv]
    simpa [rePart_apply, imPart_apply, splitMeasEquiv_apply] using h2.symm
  have hbnd : IsBoundedSupportW12 (Ω j) φ₁ := by
    rw [isBoundedSupportW12_iff]
    refine ⟨R, hR, ?_⟩
    filter_upwards [hval, hsupp_t] with t ht hs hRt
    rw [ht]
    exact hs (hRt.trans (by
      simpa [Real.norm_eq_abs, splitMeasEquiv_apply] using abs_le_norm_insertCoord j t y'))
  refine ⟨φ₁, hbnd, hval, ?_, ?_⟩
  · simpa [φ₁, reGrad_apply, insertCoord] using hwre_g
  · simpa [φ₁, imGrad_apply, insertCoord] using hwim_g

end Papers.arxiv_2510_13097
end
