module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hunter, Eirik Endeve, M. Paul Laiu,
   Yulong Xing, "Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment
   Radiation Transport in Special Relativity", arXiv:2501.06388,
   https://arxiv.org/abs/2501.06388. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06388.Defs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Moment Realizability, Energy-Shift Bound, and Numerical Flux Lemmas

This module proves the moment realizability cone properties (Section 2.4: Lemma 1, Corollary 1,
Propositions 1–4), the Eulerian upper bound on the energy-shift contraction `|q(ω)| ≤ a_max^ε`
(Eq. 952), and the realizability lemmas for the spatial and energy numerical fluxes (Section 4.1:
Lemmas 2–4, including counterexamples and sharp repairs for boundary equality cases in Lemmas 3–4),
all under standard Lean axioms.
-/

namespace Papers.arxiv_2501_06388

open scoped RealInnerProductSpace Matrix Pointwise
open MeasureTheory

public section
noncomputable section

/-! ### Frame Predicates and Realizable Cone Properties (Lemma 1 & Corollary 1) -/

/-- The zero moment pair lies in the Eulerian hyperplane. -/
lemma isEulerianMoment_zero : IsEulerianMoment (0 : MomentPair) := by
  simp only [isEulerianMoment_def]; rfl

/-- Scaling preserves the Eulerian hyperplane. -/
lemma isEulerianMoment_smul {M : MomentPair} (hM : IsEulerianMoment M) (θ : ℝ) :
    IsEulerianMoment (θ • M) := by
  simp only [isEulerianMoment_def] at hM ⊢; change θ * M.2 0 = 0; rw [hM, mul_zero]

/-- Addition preserves the Eulerian hyperplane. -/
lemma isEulerianMoment_add {Ma Mb : MomentPair}
    (ha : IsEulerianMoment Ma) (hb : IsEulerianMoment Mb) :
    IsEulerianMoment (Ma + Mb) := by
  simp only [isEulerianMoment_def] at ha hb ⊢; change Ma.2 0 + Mb.2 0 = 0; rw [ha, hb, add_zero]

/-- Subtraction preserves the Eulerian hyperplane. -/
lemma isEulerianMoment_sub {Ma Mb : MomentPair}
    (ha : IsEulerianMoment Ma) (hb : IsEulerianMoment Mb) :
    IsEulerianMoment (Ma - Mb) := by
  simp only [isEulerianMoment_def] at ha hb ⊢; change Ma.2 0 - Mb.2 0 = 0; rw [ha, hb, sub_zero]

/-- Characterization of closed realizability in the Eulerian frame. -/
lemma isClosureRealizable_eulerian_iff {M : MomentPair} (h : IsEulerianMoment M) :
    IsClosureRealizable M ↔ 0 ≤ M.1 ∧ ‖spatialPart M.2‖ ≤ M.1 := by
  simp only [isClosureRealizable_def]
  rw [minkowskiNormSq_of_isEulerianMoment h, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, sq_nonneg _, h3⟩⟩

/-- The zero moment pair lies in the Lagrangian hyperplane orthogonal to `uFourVec v`. -/
lemma isLagrangianMoment_zero (v : Vec3) : IsLagrangianMoment v (0 : MomentPair) := by
  simp only [isLagrangianMoment_def]; exact minkowskiInner_zero_right (uFourVec v)

/-- Scaling preserves the Lagrangian hyperplane. -/
lemma isLagrangianMoment_smul {v : Vec3} {M : MomentPair}
    (hM : IsLagrangianMoment v M) (θ : ℝ) : IsLagrangianMoment v (θ • M) := by
  simp only [isLagrangianMoment_def] at hM ⊢
  rw [Prod.smul_snd, minkowskiInner_smul_right, hM, mul_zero]

/-- Addition preserves the Lagrangian hyperplane. -/
lemma isLagrangianMoment_add {v : Vec3} {Ma Mb : MomentPair}
    (ha : IsLagrangianMoment v Ma) (hb : IsLagrangianMoment v Mb) :
    IsLagrangianMoment v (Ma + Mb) := by
  simp only [isLagrangianMoment_def] at ha hb ⊢
  rw [Prod.snd_add, minkowskiInner_add_right, ha, hb, add_zero]

/-- Nonnegative scalar multiples of closure-realizable moments remain closure-realizable. -/
theorem closureRealizable_smul {M : MomentPair} {θ : ℝ}
    (hM : IsClosureRealizable M) (hθ : 0 ≤ θ) : IsClosureRealizable (θ • M) := by
  simp only [isClosureRealizable_def] at hM ⊢
  refine ⟨mul_nonneg hθ hM.1, ?_, ?_⟩
  · rw [Prod.smul_snd, minkowskiNormSq_smul]; exact mul_nonneg (sq_nonneg θ) hM.2.1
  · rw [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, minkowskiNormSq_smul,
      Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ]
    exact mul_le_mul_of_nonneg_left hM.2.2 hθ

/-- Positive scalar multiples of realizable moments remain realizable. -/
theorem realizable_smul {M : MomentPair} {θ : ℝ} (hM : IsRealizable M) (hθ : 0 < θ) :
    IsRealizable (θ • M) := by
  have hcl := closureRealizable_smul hM.toClosure (le_of_lt hθ)
  simp only [isClosureRealizable_def] at hcl
  simp only [isRealizable_def] at hM ⊢
  exact ⟨mul_pos hθ hM.1, hcl.2.1, hcl.2.2⟩

/-- The sum of two closure-realizable Eulerian moments is closure-realizable and Eulerian. -/
theorem closureRealizable_add_eulerian {Ma Mb : MomentPair}
    (hEa : IsEulerianMoment Ma) (hEb : IsEulerianMoment Mb)
    (ha : IsClosureRealizable Ma) (hb : IsClosureRealizable Mb) :
    IsClosureRealizable (Ma + Mb) ∧ IsEulerianMoment (Ma + Mb) := by
  have hE := isEulerianMoment_add hEa hEb
  rw [isClosureRealizable_eulerian_iff hEa] at ha
  rw [isClosureRealizable_eulerian_iff hEb] at hb
  refine ⟨(isClosureRealizable_eulerian_iff hE).mpr ⟨add_nonneg ha.1 hb.1, ?_⟩, hE⟩
  rw [Prod.snd_add, Prod.fst_add, spatialPart_add]
  exact (norm_add_le _ _).trans (add_le_add ha.2 hb.2)

/-- Adding a closure-realizable Eulerian moment to a realizable Eulerian moment stays realizable. -/
theorem realizable_add_closureRealizable_eulerian {Ma Mb : MomentPair}
    (hEa : IsEulerianMoment Ma) (hEb : IsEulerianMoment Mb)
    (ha : IsRealizable Ma) (hb : IsClosureRealizable Mb) :
    IsRealizable (Ma + Mb) ∧ IsEulerianMoment (Ma + Mb) := by
  have hE := isEulerianMoment_add hEa hEb
  rw [isRealizable_eulerian_iff hEa] at ha
  rw [isClosureRealizable_eulerian_iff hEb] at hb
  refine ⟨(isRealizable_eulerian_iff hE).mpr ⟨add_pos_of_pos_of_nonneg ha.1 hb.1, ?_⟩, hE⟩
  rw [Prod.snd_add, Prod.fst_add, spatialPart_add]
  exact (norm_add_le _ _).trans (add_le_add ha.2 hb.2)

/-- The sum of two realizable Eulerian moments is realizable and Eulerian. -/
theorem realizable_add_eulerian {Ma Mb : MomentPair}
    (hEa : IsEulerianMoment Ma) (hEb : IsEulerianMoment Mb)
    (ha : IsRealizable Ma) (hb : IsRealizable Mb) :
    IsRealizable (Ma + Mb) ∧ IsEulerianMoment (Ma + Mb) :=
  realizable_add_closureRealizable_eulerian hEa hEb ha hb.toClosure

/-- Positive conical combinations of realizable Eulerian moments are realizable and Eulerian. -/
theorem realizable_add_smul_eulerian {Ma Mb : MomentPair} {θ₁ θ₂ : ℝ}
    (hEa : IsEulerianMoment Ma) (hEb : IsEulerianMoment Mb)
    (ha : IsRealizable Ma) (hb : IsRealizable Mb) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    IsRealizable (θ₁ • Ma + θ₂ • Mb) ∧ IsEulerianMoment (θ₁ • Ma + θ₂ • Mb) :=
  realizable_add_eulerian (isEulerianMoment_smul hEa θ₁) (isEulerianMoment_smul hEb θ₂)
    (realizable_smul ha hθ₁) (realizable_smul hb hθ₂)

private lemma minkowskiNormSq_lorentzBoostInv {v : Vec3} (hv : ‖v‖ < 1) (a : Vec4) :
    minkowskiNormSq ((lorentzBoostInv v).mulVec a) = minkowskiNormSq a := by
  simp only [lorentzBoostInv_def]; exact minkowskiNormSq_lorentzBoost (by simpa using hv) a

private lemma isEulerianMoment_boostInv {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hM : IsLagrangianMoment v M) :
    IsEulerianMoment (M.1, (lorentzBoostInv v).mulVec M.2) := by
  simp only [isEulerianMoment_def]; simp only [isLagrangianMoment_def] at hM
  have h0 : minkowskiInner nFourVec ((lorentzBoostInv v).mulVec M.2) = 0 := by
    rw [← minkowskiInner_lorentzBoost hv, lorentzBoost_mulVec_nFourVec,
      lorentzBoost_mulVec_inv hv, hM]
  rw [minkowskiInner_eq] at h0
  simp only [nFourVec_zero, spatialPart_nFourVec, inner_zero_left, add_zero] at h0
  linarith

private lemma isRealizable_boostInv_iff {v : Vec3} (hv : ‖v‖ < 1) (M : MomentPair) :
    IsRealizable (M.1, (lorentzBoostInv v).mulVec M.2) ↔ IsRealizable M := by
  simp only [isRealizable_def, minkowskiNormSq_lorentzBoostInv hv]

private lemma isClosureRealizable_boostInv_iff {v : Vec3} (hv : ‖v‖ < 1) (M : MomentPair) :
    IsClosureRealizable (M.1, (lorentzBoostInv v).mulVec M.2) ↔ IsClosureRealizable M := by
  simp only [isClosureRealizable_def, minkowskiNormSq_lorentzBoostInv hv]

private lemma boostInv_pair_add (v : Vec3) (Ma Mb : MomentPair) :
    ((Ma + Mb).1, (lorentzBoostInv v).mulVec (Ma + Mb).2) =
      (Ma.1, (lorentzBoostInv v).mulVec Ma.2) + (Mb.1, (lorentzBoostInv v).mulVec Mb.2) := by
  ext
  · rfl
  · rename_i μ; exact congrFun (Matrix.mulVec_add (lorentzBoostInv v) Ma.2 Mb.2) μ

/-- The sum of two closure-realizable Lagrangian moments is closure-realizable and Lagrangian. -/
theorem closureRealizable_add_lagrangian {v : Vec3} (hv : ‖v‖ < 1) {Ma Mb : MomentPair}
    (hLa : IsLagrangianMoment v Ma) (hLb : IsLagrangianMoment v Mb)
    (ha : IsClosureRealizable Ma) (hb : IsClosureRealizable Mb) :
    IsClosureRealizable (Ma + Mb) ∧ IsLagrangianMoment v (Ma + Mb) := by
  refine ⟨(isClosureRealizable_boostInv_iff hv (Ma + Mb)).mp ?_, isLagrangianMoment_add hLa hLb⟩
  rw [boostInv_pair_add]
  exact (closureRealizable_add_eulerian (isEulerianMoment_boostInv hv hLa)
    (isEulerianMoment_boostInv hv hLb) ((isClosureRealizable_boostInv_iff hv Ma).mpr ha)
    ((isClosureRealizable_boostInv_iff hv Mb).mpr hb)).1

/-- Adding a closure-realizable Lagrangian moment to a realizable one stays realizable. -/
theorem realizable_add_closureRealizable_lagrangian {v : Vec3} (hv : ‖v‖ < 1)
    {Ma Mb : MomentPair} (hLa : IsLagrangianMoment v Ma) (hLb : IsLagrangianMoment v Mb)
    (ha : IsRealizable Ma) (hb : IsClosureRealizable Mb) :
    IsRealizable (Ma + Mb) ∧ IsLagrangianMoment v (Ma + Mb) := by
  refine ⟨(isRealizable_boostInv_iff hv (Ma + Mb)).mp ?_, isLagrangianMoment_add hLa hLb⟩
  rw [boostInv_pair_add]
  exact (realizable_add_closureRealizable_eulerian (isEulerianMoment_boostInv hv hLa)
    (isEulerianMoment_boostInv hv hLb) ((isRealizable_boostInv_iff hv Ma).mpr ha)
    ((isClosureRealizable_boostInv_iff hv Mb).mpr hb)).1

/-- The sum of two realizable Lagrangian moments is realizable and Lagrangian. -/
theorem realizable_add_lagrangian {v : Vec3} (hv : ‖v‖ < 1) {Ma Mb : MomentPair}
    (hLa : IsLagrangianMoment v Ma) (hLb : IsLagrangianMoment v Mb)
    (ha : IsRealizable Ma) (hb : IsRealizable Mb) :
    IsRealizable (Ma + Mb) ∧ IsLagrangianMoment v (Ma + Mb) :=
  realizable_add_closureRealizable_lagrangian hv hLa hLb ha hb.toClosure

/-- Positive conical combinations of realizable Lagrangian moments are realizable and Lagrangian. -/
theorem realizable_add_smul_lagrangian {v : Vec3} (hv : ‖v‖ < 1) {Ma Mb : MomentPair}
    {θ₁ θ₂ : ℝ} (hLa : IsLagrangianMoment v Ma) (hLb : IsLagrangianMoment v Mb)
    (ha : IsRealizable Ma) (hb : IsRealizable Mb) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    IsRealizable (θ₁ • Ma + θ₂ • Mb) ∧ IsLagrangianMoment v (θ₁ • Ma + θ₂ • Mb) :=
  realizable_add_lagrangian hv (isLagrangianMoment_smul hLa θ₁) (isLagrangianMoment_smul hLb θ₂)
    (realizable_smul ha hθ₁) (realizable_smul hb hθ₂)

/-- Nonnegative finite linear combinations of closure-realizable Eulerian moments remain
closure-realizable and Eulerian. -/
theorem closureRealizable_sum_eulerian {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → MomentPair) (hw : ∀ i ∈ s, 0 ≤ w i) (hE : ∀ i ∈ s, IsEulerianMoment (M i))
    (hM : ∀ i ∈ s, IsClosureRealizable (M i)) :
    IsClosureRealizable (∑ i ∈ s, w i • M i) ∧ IsEulerianMoment (∑ i ∈ s, w i • M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨isClosureRealizable_zero, isEulerianMoment_zero⟩
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have ht := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
      (fun i hi => hE i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
    exact closureRealizable_add_eulerian
      (isEulerianMoment_smul (hE a (Finset.mem_insert_self a t)) (w a)) ht.2
      (closureRealizable_smul (hM a (Finset.mem_insert_self a t))
        (hw a (Finset.mem_insert_self a t))) ht.1

/-- Nonnegative finite linear combinations of closure-realizable Eulerian moments are strictly
realizable whenever at least one term has strictly positive weight and is strictly realizable. -/
theorem realizable_sum_eulerian {ι : Type*} (s : Finset ι) (w : ι → ℝ) (M : ι → MomentPair)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hE : ∀ i ∈ s, IsEulerianMoment (M i))
    (hM : ∀ i ∈ s, IsClosureRealizable (M i))
    (hpos : ∃ i₀ ∈ s, 0 < w i₀ ∧ IsRealizable (M i₀)) :
    IsRealizable (∑ i ∈ s, w i • M i) ∧ IsEulerianMoment (∑ i ∈ s, w i • M i) := by
  classical
  obtain ⟨i₀, hi₀, hw₀, hM₀⟩ := hpos
  rw [← Finset.add_sum_erase s (fun i => w i • M i) hi₀]
  have hrest := closureRealizable_sum_eulerian (s.erase i₀) w M
    (fun i hi => hw i (Finset.mem_of_mem_erase hi))
    (fun i hi => hE i (Finset.mem_of_mem_erase hi))
    (fun i hi => hM i (Finset.mem_of_mem_erase hi))
  exact realizable_add_closureRealizable_eulerian
    (isEulerianMoment_smul (hE i₀ hi₀) (w i₀)) hrest.2 (realizable_smul hM₀ hw₀) hrest.1

/-! ### Measure-Theoretic Helpers on $\mathbb{S}^2$ -/

private lemma IsRealizableDist.integrable {f : Sphere2 → ℝ} (hf : IsRealizableDist f) :
    Integrable f sphereMeasure := by simp only [isRealizableDist_def] at hf; exact hf.1

private lemma IsRealizableDist.nonneg {f : Sphere2 → ℝ} (hf : IsRealizableDist f) :
    ∀ ω, 0 ≤ f ω := by simp only [isRealizableDist_def] at hf; exact hf.2.1

private lemma IsRealizableDist.integral_pos {f : Sphere2 → ℝ} (hf : IsRealizableDist f) :
    0 < ∫ ω, f ω ∂sphereMeasure := by simp only [isRealizableDist_def] at hf; exact hf.2.2

/-- Every singleton on the unit two-sphere has zero uniform spherical measure. -/
theorem sphereMeasure_singleton (ω₀ : Sphere2) : sphereMeasure ({ω₀} : Set Sphere2) = 0 := by
  rw [sphereMeasure_def, TauCeti.Probability.uniformSphereMeasure_def]
  simp only [smul_apply, smul_eq_mul]
  have hto : (volume : Measure Vec3).toSphere ({ω₀} : Set Sphere2) = 0 := by
    rw [Measure.toSphere_apply' volume (measurableSet_singleton ω₀)]
    have hsub : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere2 → Vec3) '' {ω₀}) ⊆
        (Submodule.span ℝ {(ω₀ : Vec3)} : Set Vec3) := by
      rintro x ⟨t, _, y, hy, rfl⟩
      rcases hy with ⟨z, hz, rfl⟩
      rw [Set.mem_singleton_iff.mp hz]
      exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
    have hne : Submodule.span ℝ {(ω₀ : Vec3)} ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ (Submodule.span ℝ {(ω₀ : Vec3)}) ≤ 1 :=
        (finrank_span_le_card {(ω₀ : Vec3)}).trans (by simp)
      rw [htop, finrank_top] at h1
      have h3 : Module.finrank ℝ Vec3 = 3 := by
        rw [finrank_euclideanSpace_fin]
      omega
    rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hne), mul_zero]
  rw [hto, mul_zero]

private lemma sphereMeasure_subsingleton {s : Set Sphere2} (hs : s.Subsingleton) :
    sphereMeasure s = 0 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨ω₀, rfl⟩
  · exact measure_empty
  · exact sphereMeasure_singleton ω₀

/-- Multiplying an integrable function on the unit sphere by an a.e.-strongly-measurable bounded
weight preserves integrability. -/
lemma integrable_mul_of_bdd {w f : Sphere2 → ℝ} (hf : Integrable f sphereMeasure)
    (hw_meas : AEStronglyMeasurable w sphereMeasure)
    (hw_bdd : ∃ C : ℝ, ∀ ω : Sphere2, |w ω| ≤ C) :
    Integrable (fun ω => w ω * f ω) sphereMeasure := by
  obtain ⟨C, hC⟩ := hw_bdd
  refine (hf.norm.const_mul C).mono' (hw_meas.mul hf.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg _)

/-- Multiplying a realizable distribution by a nonnegative bounded weight that is strictly positive
almost everywhere yields a realizable distribution. -/
lemma isRealizableDist_mul_ae_pos {w f : Sphere2 → ℝ} (hf : IsRealizableDist f)
    (hw_meas : AEStronglyMeasurable w sphereMeasure)
    (hw_bdd : ∃ C : ℝ, ∀ ω : Sphere2, |w ω| ≤ C)
    (hw_nn : ∀ ω : Sphere2, 0 ≤ w ω) (hw_pos : ∀ᵐ ω ∂sphereMeasure, 0 < w ω) :
    IsRealizableDist (fun ω => w ω * f ω) := by
  simp only [isRealizableDist_def] at hf ⊢
  have hwf_int := integrable_mul_of_bdd hf.1 hw_meas hw_bdd
  have hwf_nn : ∀ ω, 0 ≤ w ω * f ω := fun ω => mul_nonneg (hw_nn ω) (hf.2.1 ω)
  refine ⟨hwf_int, hwf_nn, ?_⟩
  rw [integral_pos_iff_support_of_nonneg hwf_nn hwf_int]
  have hf_supp := (integral_pos_iff_support_of_nonneg hf.2.1 hf.1).mp hf.2.2
  have hnull : sphereMeasure {ω : Sphere2 | ¬ 0 < w ω} = 0 := by simpa [ae_iff] using hw_pos
  have hsub : Function.support f ⊆
      Function.support (fun ω => w ω * f ω) ∪ {ω : Sphere2 | ¬ 0 < w ω} := fun ω hω =>
    if h : 0 < w ω then Or.inl (mul_ne_zero (ne_of_gt h) hω) else Or.inr h
  calc (0 : ENNReal) < sphereMeasure (Function.support f) := hf_supp
    _ ≤ sphereMeasure (Function.support (fun ω => w ω * f ω) ∪ {ω | ¬ 0 < w ω}) :=
        measure_mono hsub
    _ ≤ sphereMeasure (Function.support (fun ω => w ω * f ω)) + sphereMeasure {ω | ¬ 0 < w ω} :=
        measure_union_le _ _
    _ = sphereMeasure (Function.support (fun ω => w ω * f ω)) := by rw [hnull, add_zero]

/-- Multiplying a realizable distribution by a continuous strictly positive weight on the unit
sphere yields a realizable distribution. -/
lemma isRealizableDist_mul_pos {w f : Sphere2 → ℝ}
    (hf : IsRealizableDist f) (hw_cont : Continuous w) (hw_pos : ∀ ω : Sphere2, 0 < w ω) :
    IsRealizableDist (fun ω => w ω * f ω) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  exact isRealizableDist_mul_ae_pos hf hw_cont.aestronglyMeasurable
    ⟨C, fun ω => by simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ ω)⟩
    (fun ω => le_of_lt (hw_pos ω)) (Filter.Eventually.of_forall hw_pos)

private lemma integrable_mul_continuous {w f : Sphere2 → ℝ}
    (hf : Integrable f sphereMeasure) (hw : Continuous w) :
    Integrable (fun ω => w ω * f ω) sphereMeasure := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  exact integrable_mul_of_bdd hf hw.aestronglyMeasurable
    ⟨C, fun ω => by simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ ω)⟩

private lemma vec3_eq_sum_single (x : Vec3) :
    x = ∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x).symm

private lemma continuous_finsetSum_aux {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma fin4_double_sum (f : Fin 4 → Fin 4 → ℝ) :
    ∑ ν : Fin 4, ∑ ρ : Fin 4, f ν ρ =
      f 0 0 + (∑ j : Fin 3, f 0 j.succ) + (∑ i : Fin 3, f i.succ 0) +
        ∑ i : Fin 3, ∑ j : Fin 3, f i.succ j.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : ∑ i : Fin 3, ∑ ρ : Fin 4, f i.succ ρ =
      (∑ i : Fin 3, f i.succ 0) + ∑ i : Fin 3, ∑ j : Fin 3, f i.succ j.succ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_succ _
  rw [h]; ring

private lemma norm_spatial_integral_le {g : Sphere2 → ℝ} {L : Sphere2 → Vec4}
    (hg_int : Integrable g sphereMeasure) (hg_nn : ∀ ω : Sphere2, 0 ≤ g ω)
    (hL_meas : AEStronglyMeasurable (fun ω => spatialPart (L ω)) sphereMeasure)
    (hL_norm : ∀ ω : Sphere2, ‖spatialPart (L ω)‖ = 1) :
    ‖spatialPart (fun μ => ∫ ω, g ω * L ω μ ∂sphereMeasure)‖ ≤ ∫ ω, g ω ∂sphereMeasure := by
  have hF_int : Integrable (fun ω => g ω • spatialPart (L ω)) sphereMeasure := by
    refine hg_int.norm.mono' (hg_int.aestronglyMeasurable.smul hL_meas) ?_
    filter_upwards with ω; rw [norm_smul, hL_norm ω, mul_one]
  have hsp : spatialPart (fun μ => ∫ ω, g ω * L ω μ ∂sphereMeasure) =
      ∫ ω, g ω • spatialPart (L ω) ∂sphereMeasure := by
    ext i
    rw [spatialPart_apply]
    have hcomp := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hF_int
    have hcongr : ∫ ω, g ω * L ω i.succ ∂sphereMeasure =
        ∫ ω, (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (g ω • spatialPart (L ω)) ∂sphereMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        change g ω * L ω i.succ = (g ω • spatialPart (L ω)) i
        rw [PiLp.smul_apply, smul_eq_mul, spatialPart_apply])
    exact hcongr.trans hcomp
  rw [hsp]
  calc ‖∫ ω, g ω • spatialPart (L ω) ∂sphereMeasure‖
      ≤ ∫ ω, ‖g ω • spatialPart (L ω)‖ ∂sphereMeasure := norm_integral_le_integral_norm _
    _ = ∫ ω, g ω ∂sphereMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nn ω), hL_norm ω, mul_one]

private lemma closureRealizable_of_eulerian_integral {g : Sphere2 → ℝ} {L : Sphere2 → Vec4}
    (hg_int : Integrable g sphereMeasure) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hL_meas : AEStronglyMeasurable (fun ω => spatialPart (L ω)) sphereMeasure)
    (hL_zero : ∀ ω, L ω 0 = 0) (hL_norm : ∀ ω, ‖spatialPart (L ω)‖ = 1) :
    IsClosureRealizable (∫ ω, g ω ∂sphereMeasure, fun μ => ∫ ω, g ω * L ω μ ∂sphereMeasure) ∧
      IsEulerianMoment (∫ ω, g ω ∂sphereMeasure, fun μ => ∫ ω, g ω * L ω μ ∂sphereMeasure) := by
  have hE : IsEulerianMoment
      (∫ ω, g ω ∂sphereMeasure, fun μ => ∫ ω, g ω * L ω μ ∂sphereMeasure) := by
    simp only [isEulerianMoment_def, hL_zero, mul_zero, integral_zero]
  exact ⟨(isClosureRealizable_eulerian_iff hE).mpr
    ⟨integral_nonneg hg_nn, norm_spatial_integral_le hg_int hg_nn hL_meas hL_norm⟩, hE⟩

private lemma realizable_of_eulerian_integral {g : Sphere2 → ℝ} {L : Sphere2 → Vec4}
    (hg : IsRealizableDist g)
    (hL_meas : AEStronglyMeasurable (fun ω => spatialPart (L ω)) sphereMeasure)
    (hL_zero : ∀ ω, L ω 0 = 0) (hL_norm : ∀ ω, ‖spatialPart (L ω)‖ = 1) :
    IsRealizable (∫ ω, g ω ∂sphereMeasure, fun μ => ∫ ω, g ω * L ω μ ∂sphereMeasure) ∧
      IsEulerianMoment (∫ ω, g ω ∂sphereMeasure, fun μ => ∫ ω, g ω * L ω μ ∂sphereMeasure) := by
  have hcl := closureRealizable_of_eulerian_integral hg.integrable hg.nonneg hL_meas hL_zero hL_norm
  exact ⟨(isRealizable_eulerian_iff hcl.2).mpr
    ⟨hg.integral_pos, ((isClosureRealizable_eulerian_iff hcl.2).mp hcl.1).2⟩, hcl.2⟩

/-- Distribution-level proof of the realizable cone property: a positive linear combination of
moment pairs generated by realizable distributions against a measurable unit spacelike vector field
in a fixed spacelike hyperplane is generated by the combined distribution and is realizable. -/
theorem realizable_add_smul_of_dist {v : Vec3} (hv : ‖v‖ < 1)
    {L : Sphere2 → Vec4} (hL_meas : ∀ μ, AEStronglyMeasurable (fun ω => L ω μ) sphereMeasure)
    (hL_orth : ∀ ω, minkowskiInner (uFourVec v) (L ω) = 0)
    (hL_unit : ∀ ω, minkowskiNormSq (L ω) = 1)
    {fa fb : Sphere2 → ℝ} (hfa : IsRealizableDist fa) (hfb : IsRealizableDist fb)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    let Ma : MomentPair :=
      (∫ ω, fa ω ∂sphereMeasure, fun μ => ∫ ω, fa ω * L ω μ ∂sphereMeasure)
    let Mb : MomentPair :=
      (∫ ω, fb ω ∂sphereMeasure, fun μ => ∫ ω, fb ω * L ω μ ∂sphereMeasure)
    let fc : Sphere2 → ℝ := fun ω => θ₁ * fa ω + θ₂ * fb ω
    IsRealizableDist fc ∧
      θ₁ • Ma + θ₂ • Mb =
        (∫ ω, fc ω ∂sphereMeasure, fun μ => ∫ ω, fc ω * L ω μ ∂sphereMeasure) ∧
      IsRealizable (θ₁ • Ma + θ₂ • Mb) := by
  dsimp only
  have hL_bdd : ∀ μ ω, |L ω μ| ≤ lorentzW v := by
    intro μ ω
    have h0 : L ω 0 = ⟪v, spatialPart (L ω)⟫ := by
      have h := hL_orth ω
      rw [minkowskiInner_eq, uFourVec_zero, spatialPart_uFourVec, inner_smul_left] at h
      simp only [conj_trivial] at h; nlinarith [lorentzW_pos hv]
    have hnorm_le : ‖spatialPart (L ω)‖ ≤ lorentzW v := by
      have hsq := minkowskiNormSq_eq (L ω); rw [hL_unit ω, h0] at hsq
      have hcs2 : ⟪v, spatialPart (L ω)⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖spatialPart (L ω)‖ ^ 2 := by
        simpa [sq, mul_mul_mul_comm] using
          mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm v (spatialPart (L ω)))
      have hWsq := lorentzW_sq_mul_one_sub hv
      have h1 : (1 - ‖v‖ ^ 2) * ‖spatialPart (L ω)‖ ^ 2 ≤ 1 := by linarith
      have hle2 : ‖spatialPart (L ω)‖ ^ 2 ≤ lorentzW v ^ 2 := by
        nlinarith [one_sub_norm_sq_pos hv, sq_nonneg ‖spatialPart (L ω)‖, lorentzW_pos hv]
      nlinarith [norm_nonneg (spatialPart (L ω)), lorentzW_pos hv]
    refine Fin.cases ?_ (fun i => ?_) μ
    · rw [h0]
      calc |⟪v, spatialPart (L ω)⟫| ≤ ‖v‖ * ‖spatialPart (L ω)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * lorentzW v := mul_le_mul (le_of_lt hv) hnorm_le (norm_nonneg _) zero_le_one
        _ = lorentzW v := one_mul _
    · have hi : |L ω i.succ| ≤ ‖spatialPart (L ω)‖ := by
        simpa [Real.norm_eq_abs, spatialPart_apply] using PiLp.norm_apply_le (spatialPart (L ω)) i
      exact hi.trans hnorm_le
  have hfaL : ∀ μ, Integrable (fun ω => fa ω * L ω μ) sphereMeasure := fun μ => by
    simpa [mul_comm] using integrable_mul_of_bdd hfa.integrable (hL_meas μ) ⟨lorentzW v, hL_bdd μ⟩
  have hfbL : ∀ μ, Integrable (fun ω => fb ω * L ω μ) sphereMeasure := fun μ => by
    simpa [mul_comm] using integrable_mul_of_bdd hfb.integrable (hL_meas μ) ⟨lorentzW v, hL_bdd μ⟩
  set fc : Sphere2 → ℝ := fun ω => θ₁ * fa ω + θ₂ * fb ω
  have hfc_int : Integrable fc sphereMeasure :=
    (hfa.integrable.const_mul θ₁).add (hfb.integrable.const_mul θ₂)
  have hfc : IsRealizableDist fc := by
    simp only [isRealizableDist_def]
    refine ⟨hfc_int, fun ω => add_nonneg (mul_nonneg (le_of_lt hθ₁) (hfa.nonneg ω))
      (mul_nonneg (le_of_lt hθ₂) (hfb.nonneg ω)), ?_⟩
    rw [integral_add (hfa.integrable.const_mul θ₁) (hfb.integrable.const_mul θ₂),
      integral_const_mul, integral_const_mul]
    exact add_pos (mul_pos hθ₁ hfa.integral_pos) (mul_pos hθ₂ hfb.integral_pos)
  have hcomb :
      θ₁ • (∫ ω, fa ω ∂sphereMeasure, fun μ => ∫ ω, fa ω * L ω μ ∂sphereMeasure) +
        θ₂ • (∫ ω, fb ω ∂sphereMeasure, fun μ => ∫ ω, fb ω * L ω μ ∂sphereMeasure) =
      (∫ ω, fc ω ∂sphereMeasure, fun μ => ∫ ω, fc ω * L ω μ ∂sphereMeasure) := by
    ext
    · change θ₁ * ∫ ω, fa ω ∂sphereMeasure + θ₂ * ∫ ω, fb ω ∂sphereMeasure = _
      rw [integral_add (hfa.integrable.const_mul θ₁) (hfb.integrable.const_mul θ₂),
        integral_const_mul, integral_const_mul]
    · rename_i μ
      change θ₁ * ∫ ω, fa ω * L ω μ ∂sphereMeasure + θ₂ * ∫ ω, fb ω * L ω μ ∂sphereMeasure =
        ∫ ω, fc ω * L ω μ ∂sphereMeasure
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hfaL μ).const_mul θ₁) ((hfbL μ).const_mul θ₂)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only [fc]; ring)
  refine ⟨hfc, hcomb, ?_⟩
  rw [hcomb]
  set Lhat : Sphere2 → Vec4 := fun ω => (lorentzBoostInv v).mulVec (L ω)
  have hLhat_zero : ∀ ω, Lhat ω 0 = 0 := fun ω => by
    have h := isEulerianMoment_boostInv hv (M := (0, L ω))
      (by simp only [isLagrangianMoment_def]; exact hL_orth ω)
    simpa [isEulerianMoment_def] using h
  have hLhat_norm : ∀ ω, ‖spatialPart (Lhat ω)‖ = 1 := fun ω => by
    have hsq : minkowskiNormSq (Lhat ω) = 1 := by
      rw [minkowskiNormSq_lorentzBoostInv hv, hL_unit ω]
    rw [minkowskiNormSq_eq, hLhat_zero ω] at hsq; nlinarith [norm_nonneg (spatialPart (Lhat ω))]
  have hLhat_meas_coord : ∀ μ, AEStronglyMeasurable (fun ω => Lhat ω μ) sphereMeasure := by
    intro μ
    have hdef : (fun ω => Lhat ω μ) = fun ω => ∑ ν : Fin 4, lorentzBoostInv v μ ν * L ω ν := rfl
    rw [hdef]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun ν _ => (hL_meas ν).const_mul _
  have hLhat_sp_meas : AEStronglyMeasurable (fun ω => spatialPart (Lhat ω)) sphereMeasure := by
    have heq : (fun ω => spatialPart (Lhat ω)) =
        fun ω => ∑ i : Fin 3, Lhat ω i.succ • EuclideanSpace.single i (1 : ℝ) := by
      funext ω; simpa [spatialPart_apply] using vec3_eq_sum_single (spatialPart (Lhat ω))
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun (i : Fin 3) _ =>
      (hLhat_meas_coord i.succ).smul
        (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : Sphere2 => EuclideanSpace.single i (1 : ℝ)) sphereMeasure)
  have hfcL : ∀ μ, Integrable (fun ω => fc ω * L ω μ) sphereMeasure := fun μ => by
    simpa [mul_comm] using integrable_mul_of_bdd hfc_int (hL_meas μ) ⟨lorentzW v, hL_bdd μ⟩
  have hboost_int : (lorentzBoostInv v).mulVec (fun μ => ∫ ω, fc ω * L ω μ ∂sphereMeasure) =
      fun μ => ∫ ω, fc ω * Lhat ω μ ∂sphereMeasure := by
    ext μ
    change ∑ ν : Fin 4, lorentzBoostInv v μ ν * ∫ ω, fc ω * L ω ν ∂sphereMeasure = _
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun ν _ => (hfcL ν).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change ∑ ν : Fin 4, lorentzBoostInv v μ ν * (fc ω * L ω ν) =
      fc ω * ∑ ν : Fin 4, lorentzBoostInv v μ ν * L ω ν
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
  refine (isRealizable_boostInv_iff hv _).mp ?_
  rw [hboost_int]
  exact (realizable_of_eulerian_integral hfc hLhat_sp_meas hLhat_zero hLhat_norm).1

/-! ### Propositions 1–4: Realizability of Specific Moment Pairs -/

private lemma continuous_comovingDir_coord (μ : Fin 4) :
    Continuous (fun ω : Sphere2 => comovingDir ω μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [comovingDir_zero]; exact continuous_const
  · simp only [comovingDir_succ]
    exact (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

private lemma continuous_lagrangianDir_coord (v : Vec3) (μ : Fin 4) :
    Continuous (fun ω : Sphere2 => lagrangianDir v ω μ) := by
  have hdef : (fun ω : Sphere2 => lagrangianDir v ω μ) =
      fun ω => ∑ ν : Fin 4, lorentzBoost v μ ν * comovingDir ω ν := by
    ext ω; simp only [lagrangianDir_def]; rfl
  rw [hdef]
  exact continuous_finsetSum_aux Finset.univ fun ν _ =>
    continuous_const.mul (continuous_comovingDir_coord ν)

private lemma continuous_eulerianEnergy (v : Vec3) (ε : ℝ) :
    Continuous (fun ω : Sphere2 => eulerianEnergy v ε ω) := by
  have hdef : (fun ω : Sphere2 => eulerianEnergy v ε ω) =
      fun ω => ε * (lorentzW v + lagrangianDir v ω 0) := by
    ext ω; simp only [eulerianEnergy_def]
  rw [hdef]
  exact continuous_const.mul (continuous_const.add (continuous_lagrangianDir_coord v 0))

private lemma continuous_eulerianEnergy_sq_div (v : Vec3) (ε : ℝ) :
    Continuous (fun ω : Sphere2 => eulerianEnergy v ε ω ^ 2 / ε) :=
  ((continuous_eulerianEnergy v ε).pow 2).div_const ε

private lemma continuous_eulerianDir_coord {v : Vec3} (hv : ‖v‖ < 1) (μ : Fin 4) :
    Continuous (fun ω : Sphere2 => eulerianDir v ω μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [eulerianDir_zero]; exact continuous_const
  · have hdef : (fun ω : Sphere2 => eulerianDir v ω i.succ) =
        fun ω => (lagrangianDir v ω i.succ + lorentzW v * v i) /
          (lorentzW v + lagrangianDir v ω 0) := by
      ext ω; exact eulerianDir_succ v ω i
    rw [hdef]
    refine ((continuous_lagrangianDir_coord v i.succ).add continuous_const).div
      (continuous_const.add (continuous_lagrangianDir_coord v 0)) fun ω => ?_
    exact ne_of_gt (lt_of_lt_of_le (mul_pos (lorentzW_pos hv) (by linarith))
      (eulerianEnergy_div_eps_bounds hv ω).1)

private lemma continuous_spatialPart_eulerianDir {v : Vec3} (hv : ‖v‖ < 1) :
    Continuous (fun ω : Sphere2 => spatialPart (eulerianDir v ω)) := by
  have heq : (fun ω : Sphere2 => spatialPart (eulerianDir v ω)) =
      fun ω => ∑ i : Fin 3, eulerianDir v ω i.succ • EuclideanSpace.single i (1 : ℝ) := by
    funext ω; simpa [spatialPart_apply] using vec3_eq_sum_single (spatialPart (eulerianDir v ω))
  rw [heq]
  exact continuous_finsetSum_aux Finset.univ fun i _ =>
    (continuous_eulerianDir_coord hv i.succ).smul continuous_const

private lemma inner_v_spatialPart_integral_lagrangianDir {v : Vec3} (hv : ‖v‖ < 1)
    {g : Sphere2 → ℝ} (hg : Integrable g sphereMeasure) :
    ⟪v, spatialPart (fun μ => ∫ ω, g ω * lagrangianDir v ω μ ∂sphereMeasure)⟫ =
      ∫ ω, g ω * lagrangianDir v ω 0 ∂sphereMeasure := by
  have hgl : ∀ i : Fin 3, Integrable (fun ω => g ω * lagrangianDir v ω i.succ) sphereMeasure :=
    fun i => by
      simpa [mul_comm] using integrable_mul_continuous hg (continuous_lagrangianDir_coord v i.succ)
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin 3,
      ⟪v i, (spatialPart (fun μ => ∫ ω, g ω * lagrangianDir v ω μ ∂sphereMeasure)) i⟫ =
      ∫ ω, v i * (g ω * lagrangianDir v ω i.succ) ∂sphereMeasure := fun i => by
    rw [RCLike.inner_apply, conj_trivial, spatialPart_apply, mul_comm, ← integral_const_mul]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun (i : Fin 3) _ => (hgl i).const_mul (v i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← inner_v_spatialPart_lagrangianDir hv ω, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [RCLike.inner_apply, conj_trivial, spatialPart_apply]; ring

/-- Realizability of the orthonormal comoving moments `(J, H_hat)` for any realizable distribution
and positive comoving energy. -/
theorem prop_momentBoundsOrthonormalComoving {ε : ℝ} {f : Sphere2 → ℝ}
    (hε : 0 < ε) (hf : IsRealizableDist f) :
    IsRealizable (momentJ ε f, momentHHat ε f) ∧
      IsEulerianMoment (momentJ ε f, momentHHat ε f) := by
  have hsp_meas : AEStronglyMeasurable (fun ω : Sphere2 => spatialPart (comovingDir ω))
      sphereMeasure := by
    have heq : (fun ω : Sphere2 => spatialPart (comovingDir ω)) = Subtype.val := by
      ext ω i; simp
    rw [heq]; exact continuous_subtype_val.aestronglyMeasurable
  have hbase := realizable_of_eulerian_integral hf hsp_meas comovingDir_zero
    (fun ω => by simp)
  have hsmul : (momentJ ε f, momentHHat ε f) =
      ε • (∫ ω, f ω ∂sphereMeasure, fun μ => ∫ ω, f ω * comovingDir ω μ ∂sphereMeasure) := by
    ext
    · simp only [momentJ_def]; rfl
    · simp only [momentHHat_def]; rfl
  rw [hsmul]
  exact ⟨realizable_smul hbase.1 hε, isEulerianMoment_smul hbase.2 ε⟩

/-- The first Lagrangian angular moment is the Lorentz boost of the first orthonormal comoving
moment. -/
theorem momentH_eq_lorentzBoost_momentHHat (v : Vec3) (ε : ℝ) {f : Sphere2 → ℝ}
    (hf : Integrable f sphereMeasure) :
    momentH v ε f = (lorentzBoost v).mulVec (momentHHat ε f) := by
  ext μ
  simp only [momentH_def, Matrix.mulVec, dotProduct, momentHHat_def]
  have hterm : ∀ ν : Fin 4, Integrable (fun ω => lorentzBoost v μ ν * (f ω * comovingDir ω ν))
      sphereMeasure := fun ν => by
    have hint := integrable_mul_continuous hf (continuous_comovingDir_coord ν)
    exact (by simpa [mul_comm] using hint :
      Integrable (fun ω => f ω * comovingDir ω ν) sphereMeasure).const_mul _
  have hsum : ∫ ω, f ω * lagrangianDir v ω μ ∂sphereMeasure =
      ∑ ν : Fin 4, lorentzBoost v μ ν * ∫ ω, f ω * comovingDir ω ν ∂sphereMeasure := by
    have heq : (fun ω => f ω * lagrangianDir v ω μ) =
        fun ω => ∑ ν : Fin 4, lorentzBoost v μ ν * (f ω * comovingDir ω ν) := by
      ext ω; simp only [lagrangianDir_def]
      change f ω * ∑ ν : Fin 4, lorentzBoost v μ ν * comovingDir ω ν = _
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
    rw [heq, integral_finsetSum _ fun ν _ => hterm ν]
    exact Finset.sum_congr rfl fun ν _ => integral_const_mul _ _
  rw [hsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring

/-- Realizability and Lagrangian orthogonality of the Lagrangian moments `(J, H)`. -/
theorem prop_momentBoundsLagrangian {v : Vec3} {ε : ℝ} {f : Sphere2 → ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f) :
    IsRealizable (momentJ ε f, momentH v ε f) ∧
      IsLagrangianMoment v (momentJ ε f, momentH v ε f) := by
  have hcom := prop_momentBoundsOrthonormalComoving hε hf
  have hboost := momentH_eq_lorentzBoost_momentHHat v ε hf.integrable
  refine ⟨?_, ?_⟩
  · simp only [isRealizable_def] at hcom ⊢
    rw [hboost, minkowskiNormSq_lorentzBoost hv]; exact hcom.1
  · simp only [isLagrangianMoment_def]
    rw [hboost, ← lorentzBoost_mulVec_nFourVec v, minkowskiInner_lorentzBoost hv, minkowskiInner_eq]
    have h0 : momentHHat ε f 0 = 0 := by simpa [isEulerianMoment_def] using hcom.2
    simp [h0]

/-- Realizability and Lagrangian orthogonality of the hat moments `(E_hat, F_hat)`. -/
theorem prop_momentBoundsHat {v : Vec3} {ε : ℝ} {f : Sphere2 → ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f) :
    IsRealizable (momentEHat v ε f, momentFHat v ε f) ∧
      IsLagrangianMoment v (momentEHat v ε f, momentFHat v ε f) := by
  have hg := isRealizableDist_mul_pos hf (continuous_eulerianEnergy v ε) (eulerianEnergy_pos hv hε)
  have heq : (momentEHat v ε f, momentFHat v ε f) =
      (momentJ 1 (fun ω => eulerianEnergy v ε ω * f ω),
       momentH v 1 (fun ω => eulerianEnergy v ε ω * f ω)) := by
    ext
    · simp [momentEHat_def, momentJ_def]
    · simp [momentFHat_def, momentH_def]
  rw [heq]; exact prop_momentBoundsLagrangian hv one_pos hg

/-- Algebraic expression of the hat energy moment in terms of the primitive moments `(J, H)`. -/
theorem momentEHat_eq {v : Vec3} (hv : ‖v‖ < 1) (ε : ℝ) {f : Sphere2 → ℝ}
    (hf : Integrable f sphereMeasure) :
    momentEHat v ε f = lorentzW v * momentJ ε f + ⟪v, spatialPart (momentH v ε f)⟫ := by
  have hH : momentH v ε f =
      fun μ => ∫ ω, (ε * f ω) * lagrangianDir v ω μ ∂sphereMeasure := by
    ext μ; simp only [momentH_def, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  rw [hH, inner_v_spatialPart_integral_lagrangianDir hv (hf.const_mul ε)]
  have hint0 : Integrable (fun ω => (ε * f ω) * lagrangianDir v ω 0) sphereMeasure := by
    simpa [mul_comm] using integrable_mul_continuous (hf.const_mul ε)
      (continuous_lagrangianDir_coord v 0)
  simp only [momentEHat_def, momentJ_def]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hf.const_mul ε).const_mul (lorentzW v)) hint0]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    simp only [eulerianEnergy_def]; ring)

/-- Exact identity expressing the hat moments via `primToHat` applied to `(J, H)` and `K`. -/
theorem momentFHat_eq_primToHat {v : Vec3} (hv : ‖v‖ < 1) (ε : ℝ) {f : Sphere2 → ℝ}
    (hf : Integrable f sphereMeasure) :
    (momentEHat v ε f, momentFHat v ε f) =
      primToHat v (momentK v ε f) (momentJ ε f, momentH v ε f) := by
  have hint_l : ∀ μ : Fin 4, Integrable (fun ω => f ω * lagrangianDir v ω μ) sphereMeasure :=
    fun μ => by
      simpa [mul_comm] using integrable_mul_continuous hf (continuous_lagrangianDir_coord v μ)
  have hint_ll : ∀ μ ν : Fin 4,
      Integrable (fun ω => f ω * lagrangianDir v ω μ * lagrangianDir v ω ν) sphereMeasure :=
    fun μ ν => by
      simpa [mul_assoc, mul_comm, mul_left_comm] using integrable_mul_continuous hf
        ((continuous_lagrangianDir_coord v μ).mul (continuous_lagrangianDir_coord v ν))
  have hsp : ∀ j : Fin 3, momentFHat v ε f j.succ =
      lorentzW v * momentH v ε f j.succ + ∑ i : Fin 3, v i * momentK v ε f j.succ i.succ := by
    intro j
    have hK : ∑ i : Fin 3, v i * momentK v ε f j.succ i.succ =
        ∫ ω, (ε * f ω * lagrangianDir v ω j.succ) * lagrangianDir v ω 0 ∂sphereMeasure := by
      have hterm : ∀ i : Fin 3, v i * momentK v ε f j.succ i.succ =
          ∫ ω, (ε * v i) * (f ω * lagrangianDir v ω j.succ * lagrangianDir v ω i.succ)
            ∂sphereMeasure := fun i => by
        simp only [momentK_def, Matrix.of_apply, integral_const_mul]; ring
      simp_rw [hterm]
      rw [← integral_finsetSum Finset.univ fun (i : Fin 3) _ => (hint_ll j.succ i.succ).const_mul _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [← inner_v_spatialPart_lagrangianDir hv ω, PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [RCLike.inner_apply, conj_trivial, spatialPart_apply]; ring
    rw [hK]; simp only [momentFHat_def, momentH_def]
    have h1 : lorentzW v * (ε * ∫ ω, f ω * lagrangianDir v ω j.succ ∂sphereMeasure) =
        ∫ ω, (lorentzW v * ε) * (f ω * lagrangianDir v ω j.succ) ∂sphereMeasure := by
      rw [integral_const_mul]; ring
    rw [h1, ← integral_add ((hint_l j.succ).const_mul _)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using (hint_ll j.succ 0).const_mul ε)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp only [eulerianEnergy_def]; ring)
  ext
  · simp only [primToHat_def]; exact momentEHat_eq hv ε hf
  · rename_i μ
    simp only [primToHat_def]
    refine Fin.cases ?_ (fun j => ?_) μ
    · rw [mkVec4_zero]
      have hvec : (WithLp.toLp 2 fun j : Fin 3 =>
          lorentzW v * momentH v ε f j.succ + ∑ i : Fin 3, v i * momentK v ε f j.succ i.succ) =
          spatialPart (fun ν =>
            ∫ ω, (eulerianEnergy v ε ω * f ω) * lagrangianDir v ω ν ∂sphereMeasure) := by
        ext j
        change lorentzW v * momentH v ε f j.succ + ∑ i : Fin 3, v i * momentK v ε f j.succ i.succ =
          (spatialPart _).ofLp j
        rw [spatialPart_apply, ← hsp j]; simp only [momentFHat_def]
      rw [hvec, inner_v_spatialPart_integral_lagrangianDir hv
        (integrable_mul_continuous hf (continuous_eulerianEnergy v ε))]
      simp only [momentFHat_def]
    · rw [mkVec4_succ]; exact hsp j

/-- Realizability and Eulerian frame membership of the conserved Eulerian moments `(E, F)`. -/
theorem prop_momentBoundsEulerian {v : Vec3} {ε : ℝ} {f : Sphere2 → ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f) :
    IsRealizable (momentU v ε f) ∧ IsEulerianMoment (momentU v ε f) := by
  have hg := isRealizableDist_mul_pos hf (continuous_eulerianEnergy_sq_div v ε)
    (fun ω => div_pos (sq_pos_of_pos (eulerianEnergy_pos hv hε ω)) hε)
  have heq : momentU v ε f =
      (∫ ω, (eulerianEnergy v ε ω ^ 2 / ε) * f ω ∂sphereMeasure,
       fun μ => ∫ ω, (eulerianEnergy v ε ω ^ 2 / ε) * f ω * eulerianDir v ω μ ∂sphereMeasure) := by
    simp only [momentU_def, momentE_def, momentF_def]
  rw [heq]
  exact realizable_of_eulerian_integral hg
    (continuous_spatialPart_eulerianDir hv).aestronglyMeasurable
    (eulerianDir_zero v) (norm_spatialPart_eulerianDir hv)

/-- Exact linear conversion from hat moments to conserved Eulerian moments. -/
theorem momentU_eq_hatToConserved {v : Vec3} (hv : ‖v‖ < 1) {ε : ℝ} (hε : ε ≠ 0)
    {f : Sphere2 → ℝ} (hf : Integrable f sphereMeasure) :
    momentU v ε f = hatToConserved v (momentEHat v ε f, momentFHat v ε f) := by
  have hEint := integrable_mul_continuous hf (continuous_eulerianEnergy v ε)
  have hEl : ∀ μ : Fin 4,
      Integrable (fun ω => eulerianEnergy v ε ω * f ω * lagrangianDir v ω μ) sphereMeasure :=
    fun μ => by
      simpa [mul_comm] using integrable_mul_continuous hEint (continuous_lagrangianDir_coord v μ)
  have hden : ∀ ω : Sphere2, lorentzW v + lagrangianDir v ω 0 ≠ 0 := fun ω =>
    ne_of_gt (lt_of_lt_of_le (mul_pos (lorentzW_pos hv) (by linarith))
      (eulerianEnergy_div_eps_bounds hv ω).1)
  ext
  · simp only [momentU_def, momentE_def, hatToConserved_def]
    have hF : momentFHat v ε f =
        fun μ => ∫ ω, (eulerianEnergy v ε ω * f ω) * lagrangianDir v ω μ ∂sphereMeasure := by
      ext μ; simp only [momentFHat_def]
    rw [hF, inner_v_spatialPart_integral_lagrangianDir hv hEint]
    simp only [momentEHat_def]
    rw [← integral_const_mul, ← integral_add (hEint.const_mul _) (hEl 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only; simp only [eulerianEnergy_def]; field_simp [hε]
  · rename_i μ
    simp only [momentU_def, momentF_def, hatToConserved_def]
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [eulerianDir_zero]
    · rw [mkVec4_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialPart_apply]
      simp only [momentFHat_def, momentEHat_def]
      have h2 : lorentzW v * (∫ ω, eulerianEnergy v ε ω * f ω ∂sphereMeasure) * v j =
          ∫ ω, (lorentzW v * v j) * (eulerianEnergy v ε ω * f ω) ∂sphereMeasure := by
        rw [integral_const_mul]; ring
      rw [h2, ← integral_add (hEl j.succ) (hEint.const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only; rw [eulerianDir_succ]; simp only [eulerianEnergy_def]
      have hd := hden ω; field_simp [hε, hd]

/-- Exact expression of the auxiliary energy-flux moment pair `momentUTilde` via `hatToConserved`
applied to the primitive moments `(J, H)`. -/
theorem momentUTilde_eq_hatToConserved {v : Vec3} (hv : ‖v‖ < 1) (ε : ℝ) {f : Sphere2 → ℝ}
    (hf : Integrable f sphereMeasure) :
    momentUTilde v ε f = hatToConserved v (momentJ ε f, momentH v ε f) := by
  have hint_l : ∀ μ : Fin 4, Integrable (fun ω => f ω * lagrangianDir v ω μ) sphereMeasure :=
    fun μ => by
      simpa [mul_comm] using integrable_mul_continuous hf (continuous_lagrangianDir_coord v μ)
  have hden : ∀ ω : Sphere2, lorentzW v + lagrangianDir v ω 0 ≠ 0 := fun ω =>
    ne_of_gt (lt_of_lt_of_le (mul_pos (lorentzW_pos hv) (by linarith))
      (eulerianEnergy_div_eps_bounds hv ω).1)
  ext
  · simp only [momentUTilde_def, hatToConserved_def]
    simpa only [momentEHat_def] using momentEHat_eq hv ε hf
  · rename_i μ
    simp only [momentUTilde_def, hatToConserved_def]
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [eulerianDir_zero]
    · rw [mkVec4_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialPart_apply]
      simp only [momentH_def, momentJ_def]
      have h1 : ε * ∫ ω, f ω * lagrangianDir v ω j.succ ∂sphereMeasure =
          ∫ ω, ε * (f ω * lagrangianDir v ω j.succ) ∂sphereMeasure := by rw [integral_const_mul]
      have h2 : lorentzW v * (ε * ∫ ω, f ω ∂sphereMeasure) * v j =
          ∫ ω, (ε * lorentzW v * v j) * f ω ∂sphereMeasure := by rw [integral_const_mul]; ring
      rw [h1, h2, ← integral_add ((hint_l j.succ).const_mul ε) (hf.const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only; rw [eulerianDir_succ]; simp only [eulerianEnergy_def]
      have hd := hden ω; field_simp [hd]

/-- Componentwise expression linking `momentUTilde` to `(W J + v·H, H_j + W J v_j)`. -/
theorem momentUTilde_eq {v : Vec3} (hv : ‖v‖ < 1) (ε : ℝ) {f : Sphere2 → ℝ}
    (hf : Integrable f sphereMeasure) :
    momentUTilde v ε f =
      (lorentzW v * momentJ ε f + ⟪v, spatialPart (momentH v ε f)⟫,
       mkVec4 0 (spatialPart (momentH v ε f) + (lorentzW v * momentJ ε f) • v)) := by
  rw [momentUTilde_eq_hatToConserved hv ε hf, hatToConserved_def]

/-! ### Eulerian Upper Bound on the Energy-Shift Contraction `q(ω)` (Eq. 952) -/

/-- Symmetrized velocity-gradient tensor $A_{\nu\rho} = \frac{1}{2}(\partial_\nu u_\rho +
\partial_\rho u_\nu)$. -/
def symVelocityGrad (du : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (du + duᵀ)

lemma symVelocityGrad_def :
    symVelocityGrad = fun du => (1 / 2 : ℝ) • (du + duᵀ) := by rfl

@[simp] lemma symVelocityGrad_apply (du : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    symVelocityGrad du μ ν = (1 / 2 : ℝ) * (du μ ν + du ν μ) := by rfl

/-- Temporal scalar component $A = A_{00}$ in the Eulerian decomposition of $A_{\nu\rho}$. -/
def eulerianA (du : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := symVelocityGrad du 0 0

lemma eulerianA_def : eulerianA = fun du => symVelocityGrad du 0 0 := by rfl

/-- Spatial vector component $B_i = -A_{i0}$ in the Eulerian decomposition of $A_{\nu\rho}$. -/
def eulerianB (du : Matrix (Fin 4) (Fin 4) ℝ) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 => -(symVelocityGrad du i.succ 0)

lemma eulerianB_def :
    eulerianB = fun du => WithLp.toLp 2 fun i : Fin 3 => -(symVelocityGrad du i.succ 0) := by rfl

@[simp] lemma eulerianB_apply (du : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 3) :
    eulerianB du i = -(symVelocityGrad du i.succ 0) := by rfl

/-- Spatial symmetric tensor component $C_{ij} = A_{ij}$ in the Eulerian decomposition of
$A_{\nu\rho}$. -/
def eulerianC (du : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => symVelocityGrad du i.succ j.succ

lemma eulerianC_def :
    eulerianC = fun du => Matrix.of fun i j => symVelocityGrad du i.succ j.succ := by rfl

@[simp] lemma eulerianC_apply (du : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    eulerianC du i j = symVelocityGrad du i.succ j.succ := by rfl

/-- The spatial block `eulerianC du` is real symmetric (Hermitian). -/
lemma isHermitian_eulerianC (du : Matrix (Fin 4) (Fin 4) ℝ) : (eulerianC du).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, eulerianC_apply, symVelocityGrad_apply]; ring

/-- Spectral radius $\rho(C) = \max_k |\lambda_k(C)|$ of the symmetric spatial block `eulerianC`. -/
def spectralRadiusC (du : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin 3 => |(isHermitian_eulerianC du).eigenvalues k|)

lemma spectralRadiusC_def :
    spectralRadiusC = fun du =>
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin 3 => |(isHermitian_eulerianC du).eigenvalues k|) := by rfl

/-- Closed-form Eulerian upper bound $a_{\max}^\varepsilon$ on $|q(\omega)|$. -/
def aMaxEps (v : Vec3) (du : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ((1 + ‖v‖) / (1 - ‖v‖)) * (|eulerianA du| + 2 * ‖eulerianB du‖ + spectralRadiusC du)

lemma aMaxEps_def :
    aMaxEps = fun v du =>
      ((1 + ‖v‖) / (1 - ‖v‖)) * (|eulerianA du| + 2 * ‖eulerianB du‖ + spectralRadiusC du) := by
  rfl

private lemma abs_quadForm_eulerianC_le (du : Matrix (Fin 4) (Fin 4) ℝ) (x : Vec3) :
    |∑ i : Fin 3, ∑ j : Fin 3, x i * x j * eulerianC du i j| ≤
      spectralRadiusC du * ‖x‖ ^ 2 := by
  set hC := isHermitian_eulerianC du
  set b := hC.eigenvectorBasis
  have hinner : ∑ i : Fin 3, ∑ j : Fin 3, x i * x j * eulerianC du i j =
      ⟪x, Matrix.toEuclideanLin (eulerianC du) x⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, conj_trivial]
    change ∑ j : Fin 3, x i * x j * eulerianC du i j =
      ((eulerianC du).mulVec x.ofLp) i * x i
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hspec : ⟪x, Matrix.toEuclideanLin (eulerianC du) x⟫ =
      ∑ k : Fin 3, hC.eigenvalues k * (b.repr x k) ^ 2 := by
    have hlin : Matrix.toEuclideanLin (eulerianC du) x =
        ∑ k : Fin 3, (hC.eigenvalues k * b.repr x k) • b k := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      have hvec : Matrix.toEuclideanLin (eulerianC du) (b k) = hC.eigenvalues k • b k := by
        ext i
        change ((eulerianC du).mulVec (b k).ofLp) i = (hC.eigenvalues k • b k) i
        rw [PiLp.smul_apply, smul_eq_mul]
        exact congrFun (hC.mulVec_eigenvectorBasis k) i
      rw [hvec, smul_smul, mul_comm]
    rw [hlin, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, real_inner_comm, ← b.repr_apply_apply]; ring
  have hnorm_sq : ∑ k : Fin 3, (b.repr x k) ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [b.repr.norm_map x]
    rw [← h1, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  rw [hinner, hspec]
  calc |∑ k : Fin 3, hC.eigenvalues k * (b.repr x k) ^ 2|
      ≤ ∑ k : Fin 3, |hC.eigenvalues k * (b.repr x k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 3, |hC.eigenvalues k| * (b.repr x k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (b.repr x k))]
    _ ≤ ∑ k : Fin 3, spectralRadiusC du * (b.repr x k) ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
          (by simp only [spectralRadiusC_def]
              exact Finset.le_sup' (fun j : Fin 3 => |hC.eigenvalues j|) (Finset.mem_univ k))
          (sq_nonneg _)
    _ = spectralRadiusC du * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, hnorm_sq]

/-- Pointwise upper bound `|energyShiftQ v du ω| ≤ aMaxEps v du` for subluminal fluid velocities. -/
theorem abs_energyShiftQ_le_aMaxEps {v : Vec3} (hv : ‖v‖ < 1)
    (du : Matrix (Fin 4) (Fin 4) ℝ) (ω : Sphere2) :
    |energyShiftQ v du ω| ≤ aMaxEps v du := by
  set r := lorentzW v + lagrangianDir v ω 0
  set L := eulerianDir v ω
  set k : Vec4 := fun μ => uFourVec v μ + lagrangianDir v ω μ
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos (lorentzW_pos hv) (by linarith))
    (eulerianEnergy_div_eps_bounds hv ω).1
  have hk : ∀ μ : Fin 4, k μ = r * (nFourVec μ + L μ) := fun μ => by
    simpa [fourMomentum_def, eulerianEnergy_def, r, L, k] using
      congrFun (fourMomentum_eq_eulerian hv 1 ω) μ
  have hsym : energyShiftQ v du ω =
      ∑ ν : Fin 4, ∑ ρ : Fin 4, k ν * k ρ * symVelocityGrad du ν ρ := by
    simp only [energyShiftQ_def]
    have hswap : ∑ ν : Fin 4, ∑ ρ : Fin 4, k ν * k ρ * du ρ ν =
        ∑ ν : Fin 4, ∑ ρ : Fin 4, k ν * k ρ * du ν ρ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => by ring
    have h2 : ∑ ν : Fin 4, ∑ ρ : Fin 4, k ν * k ρ * symVelocityGrad du ν ρ =
        (1 / 2 : ℝ) * ((∑ ν : Fin 4, ∑ ρ : Fin 4, k ν * k ρ * du ν ρ) +
          (∑ ν : Fin 4, ∑ ρ : Fin 4, k ν * k ρ * du ρ ν)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by simp only [symVelocityGrad_apply]; ring
    change ∑ ν : Fin 4, ∑ ρ : Fin 4, k ν * k ρ * du ν ρ = _
    rw [h2, hswap]; ring
  have hdecomp : energyShiftQ v du ω =
      r ^ 2 * (eulerianA du - 2 * ⟪spatialPart L, eulerianB du⟫ +
        ∑ i : Fin 3, ∑ j : Fin 3, L i.succ * L j.succ * eulerianC du i j) := by
    rw [hsym]; simp_rw [hk]; rw [fin4_double_sum]
    simp only [nFourVec_zero, nFourVec_succ, eulerianDir_zero, add_zero, zero_add, mul_one, L]
    have hsym0 : ∀ j : Fin 3, symVelocityGrad du 0 j.succ = symVelocityGrad du j.succ 0 :=
      fun j => by simp only [symVelocityGrad_apply]; ring
    simp_rw [hsym0]
    have hB : ⟪spatialPart (eulerianDir v ω), eulerianB du⟫ =
        -∑ i : Fin 3, eulerianDir v ω i.succ * symVelocityGrad du i.succ 0 := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [RCLike.inner_apply, conj_trivial, spatialPart_apply, eulerianB_apply]; ring
    rw [hB]; simp only [eulerianA_def, eulerianC_apply]
    have h1 : ∑ i : Fin 3, r * (r * eulerianDir v ω i.succ) * symVelocityGrad du i.succ 0 =
        r ^ 2 * ∑ i : Fin 3, eulerianDir v ω i.succ * symVelocityGrad du i.succ 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin 3, r * eulerianDir v ω i.succ * r * symVelocityGrad du i.succ 0 =
        r ^ 2 * ∑ i : Fin 3, eulerianDir v ω i.succ * symVelocityGrad du i.succ 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i : Fin 3, ∑ j : Fin 3,
          r * eulerianDir v ω i.succ * (r * eulerianDir v ω j.succ) *
            symVelocityGrad du i.succ j.succ =
        r ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          eulerianDir v ω i.succ * eulerianDir v ω j.succ * symVelocityGrad du i.succ j.succ := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]; ring
  have hr_sq_le : r ^ 2 ≤ (1 + ‖v‖) / (1 - ‖v‖) := by
    have hsq : r ^ 2 ≤ (lorentzW v * (1 + ‖v‖)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hr_pos) (eulerianEnergy_div_eps_bounds hv ω).2 2
    have hsimp : (lorentzW v * (1 + ‖v‖)) ^ 2 = (1 + ‖v‖) / (1 - ‖v‖) := by
      rw [mul_pow, lorentzW_sq hv]
      have h1m : 1 - ‖v‖ ≠ 0 := by linarith
      have h1p : 1 + ‖v‖ ≠ 0 := by linarith [norm_nonneg v]
      have hfac : 1 - ‖v‖ ^ 2 = (1 - ‖v‖) * (1 + ‖v‖) := by ring
      rw [hfac]; field_simp [h1m, h1p]
    linarith
  have hnormL : ‖spatialPart L‖ = 1 := norm_spatialPart_eulerianDir hv ω
  have hB_le : |2 * ⟪spatialPart L, eulerianB du⟫| ≤ 2 * ‖eulerianB du‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs := abs_real_inner_le_norm (spatialPart L) (eulerianB du)
    rw [hnormL, one_mul] at hcs; linarith
  have hC_le : |∑ i : Fin 3, ∑ j : Fin 3, L i.succ * L j.succ * eulerianC du i j| ≤
      spectralRadiusC du := by
    simpa [spatialPart_apply, hnormL] using abs_quadForm_eulerianC_le du (spatialPart L)
  have hinner_le :
      |eulerianA du - 2 * ⟪spatialPart L, eulerianB du⟫ +
        ∑ i : Fin 3, ∑ j : Fin 3, L i.succ * L j.succ * eulerianC du i j| ≤
      |eulerianA du| + 2 * ‖eulerianB du‖ + spectralRadiusC du := by
    have hsub := abs_sub (eulerianA du) (2 * ⟪spatialPart L, eulerianB du⟫)
    exact (abs_add_le _ _).trans (by linarith)
  rw [hdecomp, abs_mul, abs_of_nonneg (sq_nonneg r)]; simp only [aMaxEps_def]
  exact mul_le_mul hr_sq_le hinner_le (abs_nonneg _)
    (div_nonneg (by linarith [norm_nonneg v]) (by linarith))

/-! ### Section 4.1: Numerical Flux Realizability Lemmas (Lemmas 2–4) -/

/-- Positive Lax–Friedrichs spatial flux splitting $\Phi^{i,+}(\mathbf{U}) =
\frac{1}{2}(\mathbf{U} + \alpha^{-1} \mathbf{F}^i)$. -/
def fluxSplitPlus (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) (i : Fin 3) (α : ℝ) : MomentPair :=
  (1 / 2 : ℝ) • (momentU v ε f + α⁻¹ • spatialFlux v ε f i)

lemma fluxSplitPlus_def :
    fluxSplitPlus = fun v ε f i α =>
      (1 / 2 : ℝ) • (momentU v ε f + α⁻¹ • spatialFlux v ε f i) := by rfl

/-- Negative Lax–Friedrichs spatial flux splitting $\Phi^{i,-}(\mathbf{U}) =
\frac{1}{2}(\mathbf{U} - \alpha^{-1} \mathbf{F}^i)$. -/
def fluxSplitMinus (v : Vec3) (ε : ℝ) (f : Sphere2 → ℝ) (i : Fin 3) (α : ℝ) : MomentPair :=
  (1 / 2 : ℝ) • (momentU v ε f - α⁻¹ • spatialFlux v ε f i)

lemma fluxSplitMinus_def :
    fluxSplitMinus = fun v ε f i α =>
      (1 / 2 : ℝ) • (momentU v ε f - α⁻¹ • spatialFlux v ε f i) := by rfl

private lemma injective_spatialPart_eulerianDir {v : Vec3} (hv : ‖v‖ < 1) :
    Function.Injective (fun ω : Sphere2 => spatialPart (eulerianDir v ω)) := by
  intro ω₁ ω₂ hsp
  dsimp only at hsp
  have hL : eulerianDir v ω₁ = eulerianDir v ω₂ := by
    rw [← mkVec4_spatialPart (eulerianDir v ω₁), ← mkVec4_spatialPart (eulerianDir v ω₂),
      eulerianDir_zero, eulerianDir_zero, hsp]
  have hboost : ∀ ω : Sphere2,
      mkVec4 1 (ω : Vec3) =
        (lorentzW v + lagrangianDir v ω 0) •
          (lorentzBoostInv v).mulVec (nFourVec + eulerianDir v ω) := fun ω => by
    have h4' : uFourVec v + lagrangianDir v ω =
        (lorentzW v + lagrangianDir v ω 0) • (nFourVec + eulerianDir v ω) := by
      simpa [fourMomentum_def, eulerianEnergy_def] using fourMomentum_eq_eulerian hv 1 ω
    have hinv := congrArg (lorentzBoostInv v).mulVec h4'
    rw [Matrix.mulVec_smul] at hinv
    have hlhs : (lorentzBoostInv v).mulVec (uFourVec v + lagrangianDir v ω) =
        mkVec4 1 (ω : Vec3) := by
      rw [← lorentzBoost_mulVec_nFourVec v, lagrangianDir_def]
      dsimp only
      rw [← Matrix.mulVec_add, lorentzBoostInv_mulVec_self hv]
      ext μ; refine Fin.cases (by simp) (fun i => by simp) μ
    rw [← hlhs, hinv]
  have h1 := hboost ω₁; have h2 := hboost ω₂
  set c := (lorentzBoostInv v).mulVec (nFourVec + eulerianDir v ω₁) 0
  have hc1 : 1 = (lorentzW v + lagrangianDir v ω₁ 0) * c := by simpa [c] using congrFun h1 0
  have hc2 : 1 = (lorentzW v + lagrangianDir v ω₂ 0) * c := by simpa [c, hL] using congrFun h2 0
  have hcne : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc1; norm_num at hc1
  have hr : lorentzW v + lagrangianDir v ω₁ 0 = lorentzW v + lagrangianDir v ω₂ 0 :=
    mul_right_cancel₀ hcne (hc1.symm.trans hc2)
  have hmk : mkVec4 1 (ω₁ : Vec3) = mkVec4 1 (ω₂ : Vec3) := by rw [h1, h2, hr, hL]
  exact Subtype.ext (by simpa using congrArg spatialPart hmk)

private lemma lemma_realizableflux_signed {v : Vec3} {ε α s : ℝ} {f : Sphere2 → ℝ} (i : Fin 3)
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hα_pos : 0 < α⁻¹) (hα_le : α⁻¹ ≤ 1) (hs : s = 1 ∨ s = -1) :
    IsRealizable ((1 / 2 : ℝ) • (momentU v ε f + (s * α⁻¹) • spatialFlux v ε f i)) ∧
      IsEulerianMoment ((1 / 2 : ℝ) • (momentU v ε f + (s * α⁻¹) • spatialFlux v ε f i)) := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set w : Sphere2 → ℝ := fun ω => (1 / 2 : ℝ) * (1 + s * α⁻¹ * eulerianDir v ω i.succ)
  set g : Sphere2 → ℝ := fun ω => (eulerianEnergy v ε ω ^ 2 / ε) * f ω
  have hg : IsRealizableDist g := isRealizableDist_mul_pos hf (continuous_eulerianEnergy_sq_div v ε)
    (fun ω => div_pos (sq_pos_of_pos (eulerianEnergy_pos hv hε ω)) hε)
  have hw_cont : Continuous w := continuous_const.mul
    (continuous_const.add (continuous_const.mul (continuous_eulerianDir_coord hv i.succ)))
  have hLi_le : ∀ ω : Sphere2, |eulerianDir v ω i.succ| ≤ 1 := fun ω => by
    simpa [norm_spatialPart_eulerianDir hv ω, spatialPart_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (spatialPart (eulerianDir v ω)) i
  have hw_nn : ∀ ω : Sphere2, 0 ≤ w ω := fun ω => by
    have hprod : |s * α⁻¹ * eulerianDir v ω i.succ| ≤ 1 := by
      rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hα_pos]
      exact (mul_le_mul hα_le (hLi_le ω) (abs_nonneg _) zero_le_one).trans (by norm_num)
    dsimp only [w]; linarith [(abs_le.mp hprod).1]
  have hw_ae_pos : ∀ᵐ ω ∂sphereMeasure, 0 < w ω := by
    rw [ae_iff]
    refine measure_mono_null (t := {ω : Sphere2 |
        spatialPart (eulerianDir v ω) = (-s) • EuclideanSpace.single i (1 : ℝ)}) ?_
      (sphereMeasure_subsingleton fun ω₁ h₁ ω₂ h₂ =>
        injective_spatialPart_eulerianDir hv (h₁.trans h₂.symm))
    intro ω hω
    have hw0 : w ω = 0 := le_antisymm (not_lt.mp hω) (hw_nn ω)
    have hprod : s * α⁻¹ * eulerianDir v ω i.succ = -1 := by dsimp only [w] at hw0; linarith
    have hLi_eq : eulerianDir v ω i.succ = -s := by
      have habs : α⁻¹ * |eulerianDir v ω i.succ| = 1 := by
        simpa [abs_mul, hs_abs, abs_of_pos hα_pos] using congrArg abs hprod
      have hLi_abs : |eulerianDir v ω i.succ| = 1 := by
        nlinarith [hLi_le ω, abs_nonneg (eulerianDir v ω i.succ)]
      have hα1 : α⁻¹ = 1 := by nlinarith
      rw [hα1, mul_one] at hprod; rcases hs with rfl | rfl <;> linarith
    ext j
    rw [spatialPart_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hj : j = i
    · subst hj; simp [hLi_eq]
    · simp only [hj, ite_false, mul_zero]
      have hsum : ∑ k : Fin 3, (eulerianDir v ω k.succ) ^ 2 = 1 := by
        have hsq : ‖spatialPart (eulerianDir v ω)‖ ^ 2 = 1 := by
          rw [norm_spatialPart_eulerianDir hv ω]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [Real.norm_eq_abs, spatialPart_apply] using hsq
      have hle : (eulerianDir v ω i.succ) ^ 2 + (eulerianDir v ω j.succ) ^ 2 ≤
          ∑ k : Fin 3, (eulerianDir v ω k.succ) ^ 2 := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k : Fin 3 => (eulerianDir v ω k.succ) ^ 2)
          (Finset.subset_univ ({i, j} : Finset (Fin 3))) fun k _ _ => sq_nonneg _
        rwa [Finset.sum_pair (Ne.symm hj)] at h
      rw [hLi_eq, neg_sq, hs_sq] at hle
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (eulerianDir v ω j.succ)])
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hwg := isRealizableDist_mul_ae_pos hg hw_cont.aestronglyMeasurable
    ⟨C, fun ω => by simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ ω)⟩ hw_nn hw_ae_pos
  have hgl : ∀ μ : Fin 4, Integrable (fun ω => g ω * eulerianDir v ω μ) sphereMeasure := by
    intro μ
    simpa [mul_comm] using
      integrable_mul_continuous hg.integrable (continuous_eulerianDir_coord hv μ)
  have hgll : ∀ μ ν : Fin 4,
      Integrable (fun ω => g ω * eulerianDir v ω μ * eulerianDir v ω ν) sphereMeasure :=
    fun μ ν => by
      simpa [mul_assoc, mul_comm, mul_left_comm] using integrable_mul_continuous hg.integrable
        ((continuous_eulerianDir_coord hv μ).mul (continuous_eulerianDir_coord hv ν))
  have heq : (1 / 2 : ℝ) • (momentU v ε f + (s * α⁻¹) • spatialFlux v ε f i) =
      (∫ ω, w ω * g ω ∂sphereMeasure,
       fun μ => ∫ ω, w ω * g ω * eulerianDir v ω μ ∂sphereMeasure) := by
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, momentU_def, spatialFlux_def,
        momentE_def, momentF_def]
      rw [← integral_const_mul (s * α⁻¹), ← integral_add hg.integrable ((hgl i.succ).const_mul _),
        ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only [w, g]; ring)
    · rename_i μ
      simp only [Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        momentU_def, spatialFlux_def, momentF_def, momentS_def, Matrix.of_apply]
      rw [← integral_const_mul (s * α⁻¹), ← integral_add (hgl μ) ((hgll i.succ μ).const_mul _),
        ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only [w, g]; ring)
  rw [heq]
  exact realizable_of_eulerian_integral hwg
    (continuous_spatialPart_eulerianDir hv).aestronglyMeasurable
    (eulerianDir_zero v) (norm_spatialPart_eulerianDir hv)

/-- Realizability and Eulerian frame membership of the positive spatial flux splitting. -/
theorem lemma_realizableflux_plus {v : Vec3} {ε α : ℝ} {f : Sphere2 → ℝ} (i : Fin 3)
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hα_pos : 0 < α⁻¹) (hα_le : α⁻¹ ≤ 1) :
    IsRealizable (fluxSplitPlus v ε f i α) ∧ IsEulerianMoment (fluxSplitPlus v ε f i α) := by
  simpa [fluxSplitPlus_def] using lemma_realizableflux_signed i hv hε hf hα_pos hα_le (Or.inl rfl)

/-- Realizability and Eulerian frame membership of the negative spatial flux splitting. -/
theorem lemma_realizableflux_minus {v : Vec3} {ε α : ℝ} {f : Sphere2 → ℝ} (i : Fin 3)
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hα_pos : 0 < α⁻¹) (hα_le : α⁻¹ ≤ 1) :
    IsRealizable (fluxSplitMinus v ε f i α) ∧ IsEulerianMoment (fluxSplitMinus v ε f i α) := by
  have heq : fluxSplitMinus v ε f i α =
      (1 / 2 : ℝ) • (momentU v ε f + (-1 * α⁻¹) • spatialFlux v ε f i) := by
    simp [fluxSplitMinus_def, sub_eq_add_neg, neg_smul]
  rw [heq]; exact lemma_realizableflux_signed i hv hε hf hα_pos hα_le (Or.inr rfl)

private lemma isRealizableDist_const_one : IsRealizableDist (fun _ : Sphere2 => (1 : ℝ)) := by
  have := isProbabilityMeasure_sphereMeasure
  simp only [isRealizableDist_def]; exact ⟨integrable_const 1, fun _ => zero_le_one, by simp⟩

/-- Counterexample showing that the non-strict inequality `α * aEps ≤ W + l^0` alone does not
guarantee strict realizability of `U - (α * aEps) • U_tilde` at `v = 0`. -/
theorem lemma_energy_1_counterexample :
    ∃ (v : Vec3) (ε α aEps : ℝ) (f : Sphere2 → ℝ),
      ‖v‖ < 1 ∧ 0 < ε ∧ IsRealizableDist f ∧ 0 < α ∧ 0 < aEps ∧ 0 ≤ α * aEps ∧
        (∀ ω : Sphere2, α * aEps ≤ lorentzW v + lagrangianDir v ω 0) ∧
        ¬ IsRealizable (momentU v ε f - (α * aEps) • momentUTilde v ε f) := by
  have := isProbabilityMeasure_sphereMeasure
  refine ⟨0, 1, 1, 1, fun _ => 1, by simp, one_pos, isRealizableDist_const_one, one_pos, one_pos,
    by norm_num, fun ω => by rw [lorentzW_zero, lagrangianDir_zero]; simp, fun hR => ?_⟩
  simp only [isRealizable_def] at hR
  have hE : ∀ ω : Sphere2, eulerianEnergy 0 1 ω = 1 := fun ω => by
    simp only [eulerianEnergy_def]; rw [lorentzW_zero, lagrangianDir_zero]; simp
  have h1 : (momentU 0 1 (fun _ => 1) - (1 * 1 : ℝ) • momentUTilde 0 1 (fun _ => 1)).1 = 0 := by
    simp [momentU_def, momentE_def, momentUTilde_def, hE]
  linarith [hR.1]

private lemma sub_smul_momentUTilde_eq {v : Vec3} {ε c : ℝ} {f : Sphere2 → ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : Integrable f sphereMeasure) :
    momentU v ε f - c • momentUTilde v ε f =
      (∫ ω, eulerianEnergy v ε ω * (lorentzW v + lagrangianDir v ω 0 - c) * f ω ∂sphereMeasure,
       fun μ => ∫ ω, eulerianEnergy v ε ω * (lorentzW v + lagrangianDir v ω 0 - c) * f ω *
         eulerianDir v ω μ ∂sphereMeasure) := by
  have hE1 := integrable_mul_continuous hf (continuous_eulerianEnergy_sq_div v ε)
  have hE2 := integrable_mul_continuous hf (continuous_eulerianEnergy v ε)
  have hE1L : ∀ μ, Integrable (fun ω => (eulerianEnergy v ε ω ^ 2 / ε) * f ω * eulerianDir v ω μ)
      sphereMeasure := fun μ => by
    simpa [mul_comm] using integrable_mul_continuous hE1 (continuous_eulerianDir_coord hv μ)
  have hE2L : ∀ μ, Integrable (fun ω => eulerianEnergy v ε ω * f ω * eulerianDir v ω μ)
      sphereMeasure := fun μ => by
    simpa [mul_comm] using integrable_mul_continuous hE2 (continuous_eulerianDir_coord hv μ)
  have hpt : ∀ ω : Sphere2,
      (eulerianEnergy v ε ω ^ 2 / ε) * f ω - c * (eulerianEnergy v ε ω * f ω) =
        eulerianEnergy v ε ω * (lorentzW v + lagrangianDir v ω 0 - c) * f ω := fun ω => by
    simp only [eulerianEnergy_def]; field_simp [ne_of_gt hε]
  ext
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, momentU_def, momentE_def, momentUTilde_def]
    rw [← integral_const_mul, ← integral_sub hE1 (hE2.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  · rename_i μ
    simp only [Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      momentU_def, momentF_def, momentUTilde_def]
    rw [← integral_const_mul, ← integral_sub (hE1L μ) ((hE2L μ).const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    calc (eulerianEnergy v ε ω ^ 2 / ε) * f ω * eulerianDir v ω μ -
          c * (eulerianEnergy v ε ω * f ω * eulerianDir v ω μ)
        = ((eulerianEnergy v ε ω ^ 2 / ε) * f ω - c * (eulerianEnergy v ε ω * f ω)) *
            eulerianDir v ω μ := by ring
      _ = eulerianEnergy v ε ω * (lorentzW v + lagrangianDir v ω 0 - c) * f ω *
            eulerianDir v ω μ := by rw [hpt ω]

/-- Closure-realizability repair for the energy-shift splitting: under the non-strict inequality
`α * aEps ≤ W + l^0`, `U - (α * aEps) • U_tilde` lies in the closed realizable cone. -/
theorem lemma_energy_1_closure {v : Vec3} {ε α aEps : ℝ} {f : Sphere2 → ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hbound : ∀ ω : Sphere2, α * aEps ≤ lorentzW v + lagrangianDir v ω 0) :
    IsClosureRealizable (momentU v ε f - (α * aEps) • momentUTilde v ε f) ∧
      IsEulerianMoment (momentU v ε f - (α * aEps) • momentUTilde v ε f) := by
  have hw_cont : Continuous (fun ω : Sphere2 =>
      eulerianEnergy v ε ω * (lorentzW v + lagrangianDir v ω 0 - α * aEps)) :=
    (continuous_eulerianEnergy v ε).mul
      ((continuous_const.add (continuous_lagrangianDir_coord v 0)).sub continuous_const)
  rw [sub_smul_momentUTilde_eq hv hε hf.integrable]
  exact closureRealizable_of_eulerian_integral (integrable_mul_continuous hf.integrable hw_cont)
    (fun ω => mul_nonneg (mul_nonneg (le_of_lt (eulerianEnergy_pos hv hε ω))
      (sub_nonneg.mpr (hbound ω))) (hf.nonneg ω))
    (continuous_spatialPart_eulerianDir hv).aestronglyMeasurable
    (eulerianDir_zero v) (norm_spatialPart_eulerianDir hv)

/-- Strict realizability of `U - (α * aEps) • U_tilde` whenever either the bound is strict or
`v ≠ 0` (so equality holds at most at a single antipodal direction on the sphere). -/
theorem lemma_energy_1_strict {v : Vec3} {ε α aEps : ℝ} {f : Sphere2 → ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hstrict : (α * aEps < lorentzW v * (1 - ‖v‖)) ∨
      (v ≠ 0 ∧ α * aEps ≤ lorentzW v * (1 - ‖v‖))) :
    IsRealizable (momentU v ε f - (α * aEps) • momentUTilde v ε f) ∧
      IsEulerianMoment (momentU v ε f - (α * aEps) • momentUTilde v ε f) := by
  have hle : ∀ ω : Sphere2, α * aEps ≤ lorentzW v + lagrangianDir v ω 0 := fun ω => by
    have hlb := (eulerianEnergy_div_eps_bounds hv ω).1
    rcases hstrict with hlt | ⟨_, hle0⟩ <;> linarith
  set w : Sphere2 → ℝ := fun ω =>
    eulerianEnergy v ε ω * (lorentzW v + lagrangianDir v ω 0 - α * aEps)
  have hw_cont : Continuous w := (continuous_eulerianEnergy v ε).mul
    ((continuous_const.add (continuous_lagrangianDir_coord v 0)).sub continuous_const)
  have hw_nn : ∀ ω : Sphere2, 0 ≤ w ω := fun ω =>
    mul_nonneg (le_of_lt (eulerianEnergy_pos hv hε ω)) (sub_nonneg.mpr (hle ω))
  have hw_ae_pos : ∀ᵐ ω ∂sphereMeasure, 0 < w ω := by
    rcases hstrict with hlt | ⟨hv0, hle0⟩
    · exact Filter.Eventually.of_forall fun ω =>
        mul_pos (eulerianEnergy_pos hv hε ω) (by linarith [(eulerianEnergy_div_eps_bounds hv ω).1])
    · rw [ae_iff]
      refine measure_mono_null (t := {ω : Sphere2 | (ω : Vec3) = -(‖v‖⁻¹ • v)}) ?_
        (sphereMeasure_subsingleton fun ω₁ h₁ ω₂ h₂ => Subtype.ext (h₁.trans h₂.symm))
      intro ω hω
      have hnotpos : ¬ 0 < lorentzW v + lagrangianDir v ω 0 - α * aEps := fun hp =>
        hω (mul_pos (eulerianEnergy_pos hv hε ω) hp)
      have hinner_le : ⟪v, (ω : Vec3)⟫ ≤ -‖v‖ := by
        nlinarith [lorentzW_pos hv, lagrangianDir_zero v ω]
      have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hsq : ‖‖v‖ • (ω : Vec3) + v‖ ^ 2 ≤ 0 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hvn_pos,
          norm_sphere2, mul_one, inner_smul_left, conj_trivial, real_inner_comm]
        nlinarith
      have hzero : ‖v‖ • (ω : Vec3) + v = 0 :=
        norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (‖v‖ • (ω : Vec3) + v)])
          (norm_nonneg _))
      have h2 := congrArg (‖v‖⁻¹ • ·) (eq_neg_of_add_eq_zero_left hzero)
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hvn_pos), one_smul, smul_neg] at h2
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hwf := isRealizableDist_mul_ae_pos hf hw_cont.aestronglyMeasurable
    ⟨C, fun ω => by simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ ω)⟩ hw_nn hw_ae_pos
  rw [sub_smul_momentUTilde_eq hv hε hf.integrable]
  exact realizable_of_eulerian_integral hwf
    (continuous_spatialPart_eulerianDir hv).aestronglyMeasurable
    (eulerianDir_zero v) (norm_spatialPart_eulerianDir hv)

/-- Counterexample showing that the non-strict inequality `|q| ≤ aMax` alone does not guarantee
strict realizability of `U_tilde + aMax⁻¹ • F^ε` even when `aMax = aMaxEps v du > 0` under the
paper's standing steady-background assumption (`∂_t u_ρ = 0`, `∂_μ u_0 = 0`). -/
theorem lemma_energy_2_counterexample :
    ∃ (v : Vec3) (du : Matrix (Fin 4) (Fin 4) ℝ) (ε aMax : ℝ) (f : Sphere2 → ℝ),
      ‖v‖ < 1 ∧ 0 < ε ∧ IsRealizableDist f ∧ 0 < aMax ∧ aMax = aMaxEps v du ∧
        (∀ ρ : Fin 4, du 0 ρ = 0) ∧ (∀ μ : Fin 4, du μ 0 = 0) ∧
        (∀ ω : Sphere2, |energyShiftQ v du ω| ≤ aMax) ∧
        ¬ IsRealizable (momentUTilde v ε f + aMax⁻¹ • energyFlux v du ε f) := by
  have := isProbabilityMeasure_sphereMeasure
  let du : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => if μ = ν ∧ μ ≠ 0 then 1 else 0
  have hA : eulerianA du = 0 := by simp [eulerianA_def, du]
  have hB : eulerianB du = 0 := by ext i; simp [eulerianB_apply, du]
  have hC : eulerianC du = 1 := by
    ext i j
    simp only [eulerianC_apply, symVelocityGrad_apply, du, Matrix.of_apply, Matrix.one_apply,
      Fin.succ_inj]
    by_cases h : i = j
    · simp [h]; norm_num
    · simp [h, Ne.symm h]
  have heig : ∀ k : Fin 3, (isHermitian_eulerianC du).eigenvalues k = 1 := fun k => by
    have hv' : ((isHermitian_eulerianC du).eigenvectorBasis k : Fin 3 → ℝ) =
        (isHermitian_eulerianC du).eigenvalues k •
          ((isHermitian_eulerianC du).eigenvectorBasis k : Fin 3 → ℝ) := by
      simpa [hC, Matrix.one_mulVec] using (isHermitian_eulerianC du).mulVec_eigenvectorBasis k
    have hnorm := (isHermitian_eulerianC du).eigenvectorBasis.orthonormal.1 k
    have hne : ((isHermitian_eulerianC du).eigenvectorBasis k : Vec3) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hnorm; norm_num at hnorm
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, (isHermitian_eulerianC du).eigenvectorBasis k i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by ext i; exact hall i)
    have hci := congrFun hv' i; simp only [Pi.smul_apply, smul_eq_mul] at hci
    exact mul_right_cancel₀ hi (by linarith)
  have hrho : spectralRadiusC du = 1 := by simp [spectralRadiusC_def, heig]
  have haMax : (1 : ℝ) = aMaxEps 0 du := by simp [aMaxEps_def, hA, hB, hrho]
  have hq : ∀ ω : Sphere2, energyShiftQ 0 du ω = 1 := fun ω => by
    simp only [energyShiftQ_def]; rw [fin4_double_sum]
    simp only [du, Matrix.of_apply]
    have h1 : ∀ i : Fin 3, (if i.succ = (0 : Fin 4) ∧ i.succ ≠ 0 then (1 : ℝ) else 0) = 0 :=
      fun _ => by simp
    have h2 : ∀ i j : Fin 3,
        (if i.succ = j.succ ∧ i.succ ≠ 0 then (1 : ℝ) else 0) = if i = j then 1 else 0 :=
      fun i j => by simp [Fin.succ_inj]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, h1, h2, mul_zero,
      Finset.sum_const_zero, zero_add]
    have hterm : ∀ i : Fin 3,
        ∑ j : Fin 3, (uFourVec 0 i.succ + lagrangianDir 0 ω i.succ) *
          (uFourVec 0 j.succ + lagrangianDir 0 ω j.succ) *
          (if i = j then (1 : ℝ) else 0) = ((ω : Vec3) i) ^ 2 := fun i => by
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [uFourVec_succ, lagrangianDir_succ, sq]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    have hsq : ‖(ω : Vec3)‖ ^ 2 = 1 := by rw [norm_sphere2 ω]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs] using hsq
  have hdu0 : ∀ ρ : Fin 4, du 0 ρ = 0 := fun ρ => by simp [du]
  have hdu_col0 : ∀ μ : Fin 4, du μ 0 = 0 := fun μ => by
    simp only [du, Matrix.of_apply]; split_ifs with h
    · exact absurd h.1 h.2
    · rfl
  refine ⟨0, du, 1, 1, fun _ => 1, by simp, one_pos, isRealizableDist_const_one, one_pos, haMax,
    hdu0, hdu_col0, fun ω => by rw [hq ω]; norm_num, fun hR => ?_⟩
  simp only [isRealizable_def] at hR
  have hE : ∀ ω : Sphere2, eulerianEnergy 0 1 ω = 1 := fun ω => by
    simp only [eulerianEnergy_def]; rw [lorentzW_zero, lagrangianDir_zero]; simp
  have h1 : (momentUTilde 0 1 (fun _ => 1) +
      (1 : ℝ)⁻¹ • energyFlux 0 du 1 (fun _ => 1)).1 = 0 := by
    simp [momentUTilde_def, energyFlux_def, hE, hq]
  linarith [hR.1]

private lemma continuous_energyShiftQ (v : Vec3) (du : Matrix (Fin 4) (Fin 4) ℝ) :
    Continuous (fun ω : Sphere2 => energyShiftQ v du ω) := by
  have hdef : (fun ω : Sphere2 => energyShiftQ v du ω) =
      fun ω => ∑ ν : Fin 4, ∑ ρ : Fin 4,
        (uFourVec v ν + lagrangianDir v ω ν) * (uFourVec v ρ + lagrangianDir v ω ρ) * du ν ρ := by
    ext ω; simp only [energyShiftQ_def]
  rw [hdef]
  exact continuous_finsetSum_aux Finset.univ fun ν _ =>
    continuous_finsetSum_aux Finset.univ fun ρ _ =>
      ((continuous_const.add (continuous_lagrangianDir_coord v ν)).mul
        (continuous_const.add (continuous_lagrangianDir_coord v ρ))).mul continuous_const

private lemma lemma_energy_2_signed_eq {v : Vec3} {du : Matrix (Fin 4) (Fin 4) ℝ}
    {ε aMax s : ℝ} {f : Sphere2 → ℝ} (hv : ‖v‖ < 1) (hf : Integrable f sphereMeasure) :
    momentUTilde v ε f + (s * aMax⁻¹) • energyFlux v du ε f =
      (∫ ω, (eulerianEnergy v ε ω * (1 - s * aMax⁻¹ * energyShiftQ v du ω)) * f ω ∂sphereMeasure,
       fun μ => ∫ ω, (eulerianEnergy v ε ω * (1 - s * aMax⁻¹ * energyShiftQ v du ω)) * f ω *
         eulerianDir v ω μ ∂sphereMeasure) := by
  have hE := integrable_mul_continuous hf (continuous_eulerianEnergy v ε)
  have hEq : Integrable (fun ω => eulerianEnergy v ε ω * energyShiftQ v du ω * f ω)
      sphereMeasure := by
    simpa [mul_assoc] using integrable_mul_continuous hf
      ((continuous_eulerianEnergy v ε).mul (continuous_energyShiftQ v du))
  have hEL : ∀ μ, Integrable (fun ω => eulerianEnergy v ε ω * f ω * eulerianDir v ω μ)
      sphereMeasure := fun μ => by
    simpa [mul_comm] using integrable_mul_continuous hE (continuous_eulerianDir_coord hv μ)
  have hEqL : ∀ μ,
      Integrable (fun ω => eulerianEnergy v ε ω * energyShiftQ v du ω * f ω * eulerianDir v ω μ)
        sphereMeasure := fun μ => by
    simpa [mul_comm] using integrable_mul_continuous hEq (continuous_eulerianDir_coord hv μ)
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, momentUTilde_def, energyFlux_def]
    rw [mul_neg, ← sub_eq_add_neg, ← integral_const_mul, ← integral_sub hE (hEq.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  · rename_i μ
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      momentUTilde_def, energyFlux_def]
    rw [mul_neg, ← sub_eq_add_neg, ← integral_const_mul,
      ← integral_sub (hEL μ) ((hEqL μ).const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)

private lemma lemma_energy_2_closure_signed {v : Vec3} {du : Matrix (Fin 4) (Fin 4) ℝ}
    {ε aMax s : ℝ} {f : Sphere2 → ℝ} (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (haMax : 0 < aMax) (hs : |s| = 1) (hbound : ∀ ω : Sphere2, |energyShiftQ v du ω| ≤ aMax) :
    IsClosureRealizable (momentUTilde v ε f + (s * aMax⁻¹) • energyFlux v du ε f) ∧
      IsEulerianMoment (momentUTilde v ε f + (s * aMax⁻¹) • energyFlux v du ε f) := by
  set w : Sphere2 → ℝ := fun ω => eulerianEnergy v ε ω * (1 - s * aMax⁻¹ * energyShiftQ v du ω)
  have hw_cont : Continuous w := (continuous_eulerianEnergy v ε).mul
    (continuous_const.sub (continuous_const.mul (continuous_energyShiftQ v du)))
  have hw_nn : ∀ ω : Sphere2, 0 ≤ w ω := fun ω => by
    have hq : |s * aMax⁻¹ * energyShiftQ v du ω| ≤ 1 := by
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos (inv_pos.mpr haMax), ← div_eq_inv_mul]
      exact (div_le_one haMax).mpr (hbound ω)
    exact mul_nonneg (le_of_lt (eulerianEnergy_pos hv hε ω)) (by linarith [(abs_le.mp hq).2])
  rw [lemma_energy_2_signed_eq hv hf.integrable]
  exact closureRealizable_of_eulerian_integral (integrable_mul_continuous hf.integrable hw_cont)
    (fun ω => mul_nonneg (hw_nn ω) (hf.nonneg ω))
    (continuous_spatialPart_eulerianDir hv).aestronglyMeasurable
    (eulerianDir_zero v) (norm_spatialPart_eulerianDir hv)

private lemma lemma_energy_2_strict_signed {v : Vec3} {du : Matrix (Fin 4) (Fin 4) ℝ}
    {ε aMax s : ℝ} {f : Sphere2 → ℝ} (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hs : |s| = 1) (hbound : ∀ ω : Sphere2, |energyShiftQ v du ω| < aMax) :
    IsRealizable (momentUTilde v ε f + (s * aMax⁻¹) • energyFlux v du ε f) ∧
      IsEulerianMoment (momentUTilde v ε f + (s * aMax⁻¹) • energyFlux v du ε f) := by
  have haMax : 0 < aMax :=
    lt_of_le_of_lt (abs_nonneg _) (hbound ⟨EuclideanSpace.single 0 1, by simp⟩)
  set w : Sphere2 → ℝ := fun ω => eulerianEnergy v ε ω * (1 - s * aMax⁻¹ * energyShiftQ v du ω)
  have hw_cont : Continuous w := (continuous_eulerianEnergy v ε).mul
    (continuous_const.sub (continuous_const.mul (continuous_energyShiftQ v du)))
  have hw_pos : ∀ ω : Sphere2, 0 < w ω := fun ω => by
    have hq : |s * aMax⁻¹ * energyShiftQ v du ω| < 1 := by
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos (inv_pos.mpr haMax), ← div_eq_inv_mul]
      exact (div_lt_one haMax).mpr (hbound ω)
    exact mul_pos (eulerianEnergy_pos hv hε ω) (by linarith [(abs_lt.mp hq).2])
  rw [lemma_energy_2_signed_eq hv hf.integrable]
  exact realizable_of_eulerian_integral (isRealizableDist_mul_pos hf hw_cont hw_pos)
    (continuous_spatialPart_eulerianDir hv).aestronglyMeasurable
    (eulerianDir_zero v) (norm_spatialPart_eulerianDir hv)

/-- Closure-realizability of the positive energy-flux splitting under `|q| ≤ aMax`. -/
theorem lemma_energy_2_closure_plus {v : Vec3} {du : Matrix (Fin 4) (Fin 4) ℝ}
    {ε aMax : ℝ} {f : Sphere2 → ℝ} (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (haMax : 0 < aMax) (hbound : ∀ ω : Sphere2, |energyShiftQ v du ω| ≤ aMax) :
    IsClosureRealizable (momentUTilde v ε f + aMax⁻¹ • energyFlux v du ε f) ∧
      IsEulerianMoment (momentUTilde v ε f + aMax⁻¹ • energyFlux v du ε f) := by
  simpa using lemma_energy_2_closure_signed (s := 1) hv hε hf haMax (by norm_num) hbound

/-- Closure-realizability of the negative energy-flux splitting under `|q| ≤ aMax`. -/
theorem lemma_energy_2_closure_minus {v : Vec3} {du : Matrix (Fin 4) (Fin 4) ℝ}
    {ε aMax : ℝ} {f : Sphere2 → ℝ} (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (haMax : 0 < aMax) (hbound : ∀ ω : Sphere2, |energyShiftQ v du ω| ≤ aMax) :
    IsClosureRealizable (momentUTilde v ε f - aMax⁻¹ • energyFlux v du ε f) ∧
      IsEulerianMoment (momentUTilde v ε f - aMax⁻¹ • energyFlux v du ε f) := by
  have heq : momentUTilde v ε f - aMax⁻¹ • energyFlux v du ε f =
      momentUTilde v ε f + (-1 * aMax⁻¹) • energyFlux v du ε f := by
    simp [sub_eq_add_neg, neg_smul]
  rw [heq]; exact lemma_energy_2_closure_signed (s := -1) hv hε hf haMax (by norm_num) hbound

/-- Strict realizability of the positive energy-flux splitting under `|q| < aMax`. -/
theorem lemma_energy_2_strict_plus {v : Vec3} {du : Matrix (Fin 4) (Fin 4) ℝ}
    {ε aMax : ℝ} {f : Sphere2 → ℝ} (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hbound : ∀ ω : Sphere2, |energyShiftQ v du ω| < aMax) :
    IsRealizable (momentUTilde v ε f + aMax⁻¹ • energyFlux v du ε f) ∧
      IsEulerianMoment (momentUTilde v ε f + aMax⁻¹ • energyFlux v du ε f) := by
  simpa using lemma_energy_2_strict_signed (s := 1) hv hε hf (by norm_num) hbound

/-- Strict realizability of the negative energy-flux splitting under `|q| < aMax`. -/
theorem lemma_energy_2_strict_minus {v : Vec3} {du : Matrix (Fin 4) (Fin 4) ℝ}
    {ε aMax : ℝ} {f : Sphere2 → ℝ} (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hbound : ∀ ω : Sphere2, |energyShiftQ v du ω| < aMax) :
    IsRealizable (momentUTilde v ε f - aMax⁻¹ • energyFlux v du ε f) ∧
      IsEulerianMoment (momentUTilde v ε f - aMax⁻¹ • energyFlux v du ε f) := by
  have heq : momentUTilde v ε f - aMax⁻¹ • energyFlux v du ε f =
      momentUTilde v ε f + (-1 * aMax⁻¹) • energyFlux v du ε f := by
    simp [sub_eq_add_neg, neg_smul]
  rw [heq]; exact lemma_energy_2_strict_signed (s := -1) hv hε hf (by norm_num) hbound

end
end

end Papers.arxiv_2501_06388
