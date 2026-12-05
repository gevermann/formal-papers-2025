module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Naima Tasnim, Lalitha
   Sankar, Oliver Kosut, "GeoClip: Geometry-Aware Clipping for Differentially Private SGD",
   arXiv:2506.06549 (v1), https://arxiv.org/abs/2506.06549. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06549.Algorithms
public import Papers.arxiv_2506_06549.Convergence
public import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Canonical Infinite-Product Trajectory Realization for GeoClip

Construction of the canonical infinite-product sample space
$\Omega = \prod_{t=0}^\infty (\mathrm{Fin}\,N \times \mathbb{R}^d)$ with product probability measure
$\bigotimes_{t=0}^\infty (\mathrm{Uniform}(\mathrm{Fin}\,N) \otimes \mathcal{N}(0, \sigma^2 I_d))$
and natural history filtration $\mathcal{F}_t = \sigma(\omega_s : s < t)$, proving that any
measurable adaptive GeoClip state transition induces adapted iterates satisfying all hypotheses of
`thm_convergence` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_06549.StepSample`, `Papers.arxiv_2506_06549.stepMeasure`,
  `Papers.arxiv_2506_06549.GeoClipSampleSpace`,
  `Papers.arxiv_2506_06549.geoClipProductMeasure`: single-step and infinite-product sample spaces
  and probability measures for GeoClip.
- `Papers.arxiv_2506_06549.sampleIdx`, `Papers.arxiv_2506_06549.sampleNoise`,
  `Papers.arxiv_2506_06549.geoClipFiltration`: coordinate projections and natural history
  filtration $\mathcal{F}_t$.
- `Papers.arxiv_2506_06549.hasLaw_sampleIdx`,
  `Papers.arxiv_2506_06549.indep_sampleIdx_geoClipFiltration`,
  `Papers.arxiv_2506_06549.hasLaw_sampleNoise`,
  `Papers.arxiv_2506_06549.indep_sampleNoise_sup_geoClipFiltration_sampleIdx`: marginal laws and
  stepwise filtration independence on the canonical product space.
- `Papers.arxiv_2506_06549.geoClipStateRun`,
  `Papers.arxiv_2506_06549.thm_convergence_of_measurable_step`, and
  `Papers.arxiv_2506_06549.thm_convergence_geoClipFullRun`: recursive state trajectory,
  canonical product-space instantiation of Theorem 1 (`thm_convergence`), and end-to-end
  convergence of Algorithm 1 (`geoClipFullRun`).

## Source correspondence

- `neurips_2025.tex`: Section 2.1 (`\label{thm:convergence}`,
  Eq. 6), Section 3, and Appendix A.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2506_06549

/-! ### 1. Measurability and Norm Helpers -/

private lemma measurable_matrix_entry {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M) (i j : Fin d) :
    Measurable[m] (fun ω ↦ M ω i j) := hM.eval.eval

private lemma measurable_pi_eval_of {ι Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ι → ℝ} (hf : Measurable[m] f) (i : ι) : Measurable[m] (fun ω ↦ f ω i) :=
  (@measurable_pi_iff Ω ι (fun _ ↦ ℝ) m _ f).mp hf i

private lemma measurable_mono_dom {Ω E : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [MeasurableSpace E] {f : Ω → E} (hf : Measurable[m₁] f) (h : m₁ ≤ m₂) :
    Measurable[m₂] f := hf.mono h le_rfl

private lemma measurable_matrix_toEuclideanLin {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable[m] x) :
    Measurable[m] (fun ω ↦ (M ω).toEuclideanLin (x ω)) :=
  (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp ((@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) m _ _).mpr
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_matrix_entry hM i j).mul
      (measurable_pi_eval_of ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hx) j))

private lemma frobenius_norm_sq_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma matrix_norm_le_of_opNorm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C) : ‖A‖ ≤ (d : ℝ) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq]
  calc ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2
      ≤ ∑ _ : Fin d, ∑ _ : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    _ = ((d : ℝ) * C) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hle : |A i j| ≤ C := by
    rw [show |A i j| =
        ‖(A.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single j (1 : ℝ))) i‖ by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]]
    refine (PiLp.norm_apply_le _ i).trans ?_
    simpa [PiLp.norm_single] using (ContinuousLinearMap.le_opNorm
      A.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single j (1 : ℝ))).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  nlinarith [sq_abs (A i j), abs_nonneg (A i j)]

private lemma memLp_matrix_of_opNorm_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable M)
    {C : ℝ} (hbound : ∀ ω, ‖(M ω).toEuclideanLin.toContinuousLinearMap‖ ≤ C) (p : ℝ≥0∞) :
    MemLp M p P :=
  MemLp.of_bound
    (((continuous_id : Continuous (fun A : Fin d → Fin d → ℝ ↦ (A : Matrix (Fin d) (Fin d) ℝ))
      ).measurable.stronglyMeasurable.comp_measurable hM).aestronglyMeasurable)
    ((d : ℝ) * max 0 C) (Eventually.of_forall fun ω ↦
      matrix_norm_le_of_opNorm_le (M ω) (le_max_left 0 C) ((hbound ω).trans (le_max_right 0 C)))

private lemma measurable_gradF_uncurry {d N : ℕ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ k, Measurable (gradF k)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Fin N ↦ gradF p.2 p.1) := by
  intro s hs
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × Fin N ↦ gradF p.2 p.1) ⁻¹' s =
      ⋃ k : Fin N, (gradF k ⁻¹' s) ×ˢ {k} by
    ext ⟨θ, j⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ hkj ▸ hk⟩]
  exact MeasurableSet.iUnion fun k ↦ (hgrad_meas k hs).prod (measurableSet_singleton k)

/-! ### 2. Canonical Infinite-Product Probability Space and Filtration -/

/-- Single-iteration sample space `(idx_t, noise_t)` for GeoClip. -/
abbrev StepSample (d N : ℕ) := Fin N × EuclideanSpace ℝ (Fin d)

/-- Single-iteration product probability measure
`uniformFinMeasure N hN ⊗ multivariateGaussian 0 (σ ^ 2 • 1)`. -/
noncomputable def stepMeasure (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) : Measure (StepSample d N) :=
  (ProbabilityTheory.uniformFinMeasure N hN).prod
    (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1))

theorem stepMeasure_def (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) :
    stepMeasure d N hN σ = (ProbabilityTheory.uniformFinMeasure N hN).prod
      (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) := rfl

instance instIsProbabilityMeasureStepMeasure (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) :
    IsProbabilityMeasure (stepMeasure d N hN σ) := by rw [stepMeasure_def]; infer_instance

/-- Canonical infinite-product sample space `ℕ → Fin N × EuclideanSpace ℝ (Fin d)` for GeoClip. -/
abbrev GeoClipSampleSpace (d N : ℕ) := ℕ → StepSample d N

/-- Infinite-product probability measure on `GeoClipSampleSpace d N` with marginals
`stepMeasure d N hN σ`. -/
noncomputable def geoClipProductMeasure (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) :
    Measure (GeoClipSampleSpace d N) := Measure.infinitePi fun _ : ℕ ↦ stepMeasure d N hN σ

theorem geoClipProductMeasure_def (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) :
    geoClipProductMeasure d N hN σ = Measure.infinitePi fun _ : ℕ ↦ stepMeasure d N hN σ := rfl

instance instIsProbabilityMeasureGeoClipProductMeasure (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) :
    IsProbabilityMeasure (geoClipProductMeasure d N hN σ) := by
  rw [geoClipProductMeasure_def]; infer_instance

/-- Coordinate projection extracting the mini-batch index `idx_t` at step `t`. -/
def sampleIdx {d N : ℕ} (t : ℕ) (ω : GeoClipSampleSpace d N) : Fin N := (ω t).1

theorem sampleIdx_def {d N : ℕ} (t : ℕ) : sampleIdx (d := d) (N := N) t = fun ω ↦ (ω t).1 := rfl

@[simp, grind =]
theorem sampleIdx_apply {d N : ℕ} (t : ℕ) (ω : GeoClipSampleSpace d N) : sampleIdx t ω = (ω t).1 :=
  rfl

/-- Coordinate projection extracting the Gaussian noise vector `noise_t` at step `t`. -/
def sampleNoise {d N : ℕ} (t : ℕ) (ω : GeoClipSampleSpace d N) : EuclideanSpace ℝ (Fin d) :=
  (ω t).2

theorem sampleNoise_def {d N : ℕ} (t : ℕ) :
    sampleNoise (d := d) (N := N) t = fun ω ↦ (ω t).2 := rfl

@[simp, grind =]
theorem sampleNoise_apply {d N : ℕ} (t : ℕ) (ω : GeoClipSampleSpace d N) :
    sampleNoise t ω = (ω t).2 := rfl

/-- Natural history filtration `ℱ_t = σ(ω_s : s < t)` on `GeoClipSampleSpace d N`. -/
def geoClipFiltration (d N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (GeoClipSampleSpace d N)) where
  seq t := MeasurableSpace.comap (fun ω : GeoClipSampleSpace d N ↦ (Set.Iio t).domRestrict ω)
    (inferInstance : MeasurableSpace (Set.Iio t → StepSample d N))
  mono' s t hst := by
    dsimp only
    let res : (Set.Iio t → StepSample d N) → (Set.Iio s → StepSample d N) :=
      fun y i ↦ y ⟨i.1, lt_of_lt_of_le i.2 hst⟩
    rw [show (fun ω : GeoClipSampleSpace d N ↦ (Set.Iio s).domRestrict ω) =
        res ∘ fun ω ↦ (Set.Iio t).domRestrict ω from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).comap_le
  le' t := (Set.measurable_restrict (Set.Iio t)).comap_le

theorem geoClipFiltration_def (d N : ℕ) (t : ℕ) :
    geoClipFiltration d N t = MeasurableSpace.comap
      (fun ω : GeoClipSampleSpace d N ↦ (Set.Iio t).domRestrict ω)
      (inferInstance : MeasurableSpace (Set.Iio t → StepSample d N)) := rfl

private lemma measurable_sampleIdx {d N : ℕ} (t : ℕ) :
    Measurable (sampleIdx (d := d) (N := N) t) := measurable_fst.comp (measurable_pi_apply t)

private lemma measurable_sampleNoise {d N : ℕ} (t : ℕ) :
    Measurable (sampleNoise (d := d) (N := N) t) := measurable_snd.comp (measurable_pi_apply t)

/-- Under `geoClipProductMeasure d N hN σ`, `sampleIdx t` has uniform law. -/
theorem hasLaw_sampleIdx (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (t : ℕ) :
    HasLaw (sampleIdx (d := d) (N := N) t) (ProbabilityTheory.uniformFinMeasure N hN)
      (geoClipProductMeasure d N hN σ) := by
  refine ⟨(measurable_sampleIdx t).aemeasurable, ?_⟩
  rw [geoClipProductMeasure_def,
    show sampleIdx (d := d) (N := N) t = Prod.fst ∘ (fun ω : GeoClipSampleSpace d N ↦ ω t) from rfl,
    ← Measure.map_map measurable_fst (measurable_pi_apply t), Measure.infinitePi_map_eval,
    stepMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Under `geoClipProductMeasure d N hN σ`, `sampleIdx t` is independent of `geoClipFiltration`. -/
theorem indep_sampleIdx_geoClipFiltration (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (t : ℕ) :
    Indep (MeasurableSpace.comap (sampleIdx (d := d) (N := N) t) inferInstance)
      (geoClipFiltration d N t) (geoClipProductMeasure d N hN σ) :=
  (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ stepMeasure d N hN σ)
    (Set.disjoint_singleton_left.mpr (lt_irrefl t))).comp
    (measurable_fst.comp (measurable_pi_apply (⟨t, rfl⟩ : ({t} : Set ℕ)))) measurable_id

/-- Under `geoClipProductMeasure d N hN σ`, `sampleNoise t` has isotropic Gaussian law. -/
theorem hasLaw_sampleNoise (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (t : ℕ) :
    HasLaw (sampleNoise (d := d) (N := N) t)
      (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1))
      (geoClipProductMeasure d N hN σ) := by
  refine ⟨(measurable_sampleNoise t).aemeasurable, ?_⟩
  rw [geoClipProductMeasure_def,
    show sampleNoise (d := d) (N := N) t = Prod.snd ∘ (fun ω : GeoClipSampleSpace d N ↦ ω t)
      from rfl,
    ← Measure.map_map measurable_snd (measurable_pi_apply t), Measure.infinitePi_map_eval,
    stepMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `geoClipProductMeasure d N hN σ`, `sampleNoise t` is independent of
`geoClipFiltration d N t ⊔ comap (sampleIdx t)`. -/
theorem indep_sampleNoise_sup_geoClipFiltration_sampleIdx (d N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (t : ℕ) :
    Indep (MeasurableSpace.comap (sampleNoise (d := d) (N := N) t) inferInstance)
      (geoClipFiltration d N t ⊔
        MeasurableSpace.comap (sampleIdx (d := d) (N := N) t) inferInstance)
      (geoClipProductMeasure d N hN σ) := by
  let S : Set ℕ := Set.Iio t; let T : Set ℕ := {t}
  let ρ := geoClipProductMeasure d N hN σ
  let μ_S := Measure.infinitePi fun _ : S ↦ stepMeasure d N hN σ
  let μ_idx := ProbabilityTheory.uniformFinMeasure N hN
  let μ_noise : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)
  have hS_meas : Measurable (fun ω : GeoClipSampleSpace d N ↦ S.domRestrict ω) :=
    Set.measurable_restrict S
  have hev_meas : Measurable (fun y : T → StepSample d N ↦ y ⟨t, Set.mem_singleton t⟩) :=
    measurable_pi_apply (⟨t, Set.mem_singleton t⟩ : T)
  have h_S_step : ρ.map (fun ω ↦ (S.domRestrict ω, ω t)) = μ_S.prod (μ_idx.prod μ_noise) := by
    rw [show (fun ω : GeoClipSampleSpace d N ↦ (S.domRestrict ω, ω t)) =
        (Prod.map id fun y : T → StepSample d N ↦ y ⟨t, Set.mem_singleton t⟩) ∘
          (fun ω ↦ (S.domRestrict ω, T.domRestrict ω)) from rfl,
      ← Measure.map_map (measurable_id.prodMap hev_meas)
        (hS_meas.prodMk (Set.measurable_restrict T)),
      show ρ = Measure.infinitePi fun _ : ℕ ↦ stepMeasure d N hN σ from rfl,
      TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ : ℕ ↦ stepMeasure d N hN σ)
        (Set.disjoint_singleton_right.mpr (lt_irrefl t)),
      ← Measure.map_prod_map _ _ measurable_id hev_meas, Measure.map_id,
      Measure.infinitePi_map_eval (fun _ : T ↦ stepMeasure d N hN σ)
        ⟨t, Set.mem_singleton t⟩]
    rfl
  have h_S_idx : ρ.map (fun ω ↦ (S.domRestrict ω, sampleIdx t ω)) = μ_S.prod μ_idx := by
    rw [show (fun ω : GeoClipSampleSpace d N ↦ (S.domRestrict ω, sampleIdx t ω)) =
        (Prod.map id Prod.fst) ∘ (fun ω ↦ (S.domRestrict ω, ω t)) from rfl,
      ← Measure.map_map (measurable_id.prodMap measurable_fst)
        (hS_meas.prodMk (measurable_pi_apply t)),
      h_S_step, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have h_joint : ρ.map (fun ω ↦ ((S.domRestrict ω, sampleIdx t ω), sampleNoise t ω)) =
      (ρ.map (fun ω ↦ (S.domRestrict ω, sampleIdx t ω))).prod (ρ.map (sampleNoise t)) := by
    rw [show (fun ω : GeoClipSampleSpace d N ↦
          ((S.domRestrict ω, sampleIdx t ω), sampleNoise t ω)) =
        MeasurableEquiv.prodAssoc.symm ∘ (fun ω ↦ (S.domRestrict ω, ω t)) from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (hS_meas.prodMk (measurable_pi_apply t)), h_S_step,
      ← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable,
      show (MeasurableEquiv.prodAssoc.symm : _ → _) ∘ MeasurableEquiv.prodAssoc = id from
        funext fun x ↦ MeasurableEquiv.symm_apply_apply _ x, Measure.map_id,
      h_S_idx, (hasLaw_sampleNoise d N hN σ t).map_eq]
  have hsup_eq : geoClipFiltration d N t ⊔
      MeasurableSpace.comap (sampleIdx (d := d) (N := N) t) inferInstance =
      MeasurableSpace.comap
        (fun ω : GeoClipSampleSpace d N ↦ (S.domRestrict ω, sampleIdx t ω)) inferInstance := by
    rw [geoClipFiltration_def]
    exact (MeasurableSpace.comap_prodMk (mβ := inferInstance) (mγ := inferInstance)
      (fun ω : GeoClipSampleSpace d N ↦ S.domRestrict ω)
      (sampleIdx (d := d) (N := N) t)).symm
  rw [hsup_eq]
  exact ((indepFun_iff_map_prod_eq_prod_map_map
    (hS_meas.prodMk (measurable_sampleIdx t)).aemeasurable
    (measurable_sampleNoise t).aemeasurable).mpr h_joint).symm

/-! ### 3. Recursive State Trajectory and Product-Space Convergence Theorem -/

/-- Recursive state trajectory generated on `GeoClipSampleSpace d N` by an initial state `st₀`
and a state transition `step (st, g, noise)`. -/
def geoClipStateRun {d N : ℕ} {State : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ_of : State → EuclideanSpace ℝ (Fin d)) (st₀ : State)
    (step : State → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → State) :
    ℕ → GeoClipSampleSpace d N → State
  | 0, _ => st₀
  | t + 1, ω =>
      let st := geoClipStateRun gradF θ_of st₀ step t ω
      step st (gradF (sampleIdx t ω) (θ_of st)) (sampleNoise t ω)

@[simp, grind =]
theorem geoClipStateRun_zero {d N : ℕ} {State : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ_of : State → EuclideanSpace ℝ (Fin d)) (st₀ : State)
    (step : State → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → State)
    (ω : GeoClipSampleSpace d N) : geoClipStateRun gradF θ_of st₀ step 0 ω = st₀ := rfl

@[simp, grind =]
theorem geoClipStateRun_succ {d N : ℕ} {State : Type*}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ_of : State → EuclideanSpace ℝ (Fin d)) (st₀ : State)
    (step : State → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → State)
    (t : ℕ) (ω : GeoClipSampleSpace d N) :
    geoClipStateRun gradF θ_of st₀ step (t + 1) ω =
      let st := geoClipStateRun gradF θ_of st₀ step t ω
      step st (gradF (sampleIdx t ω) (θ_of st)) (sampleNoise t ω) := rfl

private lemma measurable_geoClipStateRun {d N : ℕ} {State : Type*} [MeasurableSpace State]
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ k, Measurable (gradF k))
    {θ_of : State → EuclideanSpace ℝ (Fin d)} (hθ_of_meas : Measurable θ_of) (st₀ : State)
    {step : State → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → State}
    (hstep_meas : Measurable
      (fun p : State × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        step p.1 p.2.1 p.2.2)) :
    ∀ t : ℕ, Measurable[geoClipFiltration d N t] (geoClipStateRun gradF θ_of st₀ step t) := by
  intro t; induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hst_t1 := measurable_mono_dom ih ((geoClipFiltration d N).mono (Nat.le_succ t))
    have hev_t1 : Measurable[geoClipFiltration d N (t + 1)]
        (fun ω : GeoClipSampleSpace d N ↦ ω t) :=
      (show (fun ω : GeoClipSampleSpace d N ↦ ω t) =
          (fun y : Set.Iio (t + 1) → StepSample d N ↦ y ⟨t, Nat.lt_succ_self t⟩) ∘
            (fun ω ↦ (Set.Iio (t + 1)).domRestrict ω) from rfl) ▸
        ((measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Set.Iio (t + 1))).comp
          (geoClipFiltration_def d N (t + 1) ▸ Measurable.of_comap_le le_rfl))
    exact hstep_meas.comp (hst_t1.prodMk (((measurable_gradF_uncurry hgrad_meas).comp
      ((hθ_of_meas.comp hst_t1).prodMk (measurable_fst.comp hev_t1))).prodMk
      (measurable_snd.comp hev_t1)))

/-- **Canonical product-space realization of Theorem 1**: any measurable state transition
`(st, g, noise) ↦ step st g noise` whose trajectory satisfies `M_t * M_inv_t = 1`,
`M_inv_t * M_t = 1`, uniform operator-norm bounds on `M_t` and `M_inv_t`, and the running-mean
growth bound `‖a_t‖ ≤ G + (1 - β₁) ∑_{s < t} ‖M_inv_s N_s‖` satisfies all hypotheses of
`thm_convergence` on `(GeoClipSampleSpace d N, geoClipProductMeasure d N NeZero.one_le σ)`. -/
theorem thm_convergence_of_measurable_step {d N T : ℕ} [NeZero N] (hT : 0 < T)
    {State : Type*} [MeasurableSpace State]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {L G σ_g σ η C_M C_Minv β₁ : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L (empiricalLoss f) (empiricalGrad gradF))
    (hgrad_meas : ∀ k, Measurable (gradF k)) (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    (hgrad_var : ∀ θ, (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ≤ σ_g ^ 2)
    (hθStar : IsMinOn (empiricalLoss f) Set.univ θStar)
    (hη_pos : 0 < η) (hη_lt : 3 * L * η < 2) (st₀ : State)
    (step : State → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → State)
    (hstep_meas : Measurable
      (fun p : State × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        step p.1 p.2.1 p.2.2))
    (θ_of : State → EuclideanSpace ℝ (Fin d)) (hθ_of_meas : Measurable θ_of)
    (a_of : State → EuclideanSpace ℝ (Fin d)) (ha_of_meas : Measurable a_of)
    (M_of : State → Matrix (Fin d) (Fin d) ℝ) (hM_of_meas : Measurable M_of)
    (M_inv_of : State → Matrix (Fin d) (Fin d) ℝ) (hM_inv_of_meas : Measurable M_inv_of)
    (hθ_step : ∀ st_curr g noise,
      θ_of (step st_curr g noise) =
        geoClipStep η (M_inv_of st_curr) (M_of st_curr) (a_of st_curr) g noise (θ_of st_curr))
    (hM_mul_inv : ∀ t (ω : GeoClipSampleSpace d N),
      M_of (geoClipStateRun gradF θ_of st₀ step t ω) *
        M_inv_of (geoClipStateRun gradF θ_of st₀ step t ω) = 1)
    (hM_inv_mul : ∀ t (ω : GeoClipSampleSpace d N),
      M_inv_of (geoClipStateRun gradF θ_of st₀ step t ω) *
        M_of (geoClipStateRun gradF θ_of st₀ step t ω) = 1)
    (hM_bound : ∀ t (ω : GeoClipSampleSpace d N),
      ‖(M_of (geoClipStateRun gradF θ_of st₀ step t ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C_M)
    (hM_inv_bound : ∀ t (ω : GeoClipSampleSpace d N),
      ‖(M_inv_of (geoClipStateRun gradF θ_of st₀ step t ω)).toEuclideanLin.toContinuousLinearMap‖ ≤
        C_Minv)
    (ha_bound : ∀ t (ω : GeoClipSampleSpace d N),
      ‖a_of (geoClipStateRun gradF θ_of st₀ step t ω)‖ ≤
        G + (1 - β₁) * ∑ s ∈ Finset.range t,
          ‖(M_inv_of (geoClipStateRun gradF θ_of st₀ step s ω)).toEuclideanLin
            (sampleNoise s ω)‖) :
    let P := geoClipProductMeasure d N NeZero.one_le σ
    let ℱ := geoClipFiltration d N
    let st := geoClipStateRun gradF θ_of st₀ step
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖empiricalGrad gradF (θ_of (st t ω))‖ ^ 2 ∂P ≤
      (empiricalLoss f (θ_of st₀) - empiricalLoss f θStar) / ((T : ℝ) * (η - 3 * L * η ^ 2 / 2)) +
      ((3 * L * η) / (2 - 3 * L * η)) * σ_g ^ 2 +
      ((L * η * σ ^ 2) / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T, ∫ ω, (((M_of (st t ω))ᵀ * M_of (st t ω))⁻¹).trace ∂P +
      (2 / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T,
          ∫ ω, betaScale G L η (a_of (st t ω)) *
            (((M_of (st t ω))ᵀ * M_of (st t ω) *
              ProbabilityTheory.condCovMatrix P (ℱ t)
                (fun ω' ↦ gradF (sampleIdx t ω') (θ_of (st t ω')))
                (fun ω' ↦ gradF (sampleIdx t ω') (θ_of (st t ω'))) ω).trace +
              ‖(M_of (st t ω)).toEuclideanLin
                (P[fun ω' ↦ gradF (sampleIdx t ω') (θ_of (st t ω')) | ℱ t] ω -
                  a_of (st t ω))‖ ^ 2) ∂P := by
  dsimp only
  let P := geoClipProductMeasure d N NeZero.one_le σ; let ℱ := geoClipFiltration d N
  let st := geoClipStateRun gradF θ_of st₀ step
  have hst_meas := measurable_geoClipStateRun hgrad_meas hθ_of_meas st₀ hstep_meas
  have hM_inv_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ M_inv_of (st t ω)) :=
    fun t ↦ hM_inv_of_meas.comp (hst_meas t)
  have ha_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ a_of (st t ω)) :=
    fun t ↦ ha_of_meas.comp (hst_meas t)
  exact thm_convergence hT hf_smooth hgrad_meas hgrad_bound hgrad_var hθStar hη_pos hη_lt ℱ
    (fun t ω ↦ θ_of (st t ω)) (fun t ω ↦ M_of (st t ω)) (fun t ω ↦ M_inv_of (st t ω))
    (fun t ω ↦ a_of (st t ω)) sampleIdx sampleNoise (fun _ ↦ rfl)
    (fun t ↦ hθ_of_meas.comp (hst_meas t)) (fun t ↦ hM_of_meas.comp (hst_meas t)) hM_inv_meas
    ha_meas measurable_sampleIdx measurable_sampleNoise hM_mul_inv hM_inv_mul
    (fun t ↦ memLp_matrix_of_opNorm_le
      (measurable_mono_dom (hM_of_meas.comp (hst_meas t)) (ℱ.le t)) (hM_bound t) 4)
    (fun t ↦ memLp_matrix_of_opNorm_le
      (measurable_mono_dom (hM_inv_meas t) (ℱ.le t)) (hM_inv_bound t) 2)
    (fun t ↦ ((memLp_const G).add ((memLp_finsetSum (Finset.range t) fun s _ ↦
      (((hasLaw_sampleNoise d N NeZero.one_le σ s).memLp
        (IsGaussian.memLp_id _ 8 (by simp))).norm.const_mul (max 0 C_Minv)).mono'
        (measurable_matrix_toEuclideanLin (measurable_mono_dom (hM_inv_meas s) (ℱ.le s))
          (measurable_sampleNoise s)).norm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (ContinuousLinearMap.le_opNorm
            (M_inv_of (st s ω)).toEuclideanLin.toContinuousLinearMap _).trans
            (mul_le_mul_of_nonneg_right ((hM_inv_bound s ω).trans (le_max_right 0 C_Minv))
              (norm_nonneg _)))).const_mul |1 - β₁|)).mono'
      (measurable_mono_dom (ha_meas t) (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (ha_bound t ω).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (le_abs_self (1 - β₁))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) G)))
    (hasLaw_sampleIdx d N NeZero.one_le σ) (indep_sampleIdx_geoClipFiltration d N NeZero.one_le σ)
    (hasLaw_sampleNoise d N NeZero.one_le σ)
    (indep_sampleNoise_sup_geoClipFiltration_sampleIdx d N NeZero.one_le σ)
    (fun t ω ↦ hθ_step (st t ω) (gradF (sampleIdx t ω) (θ_of (st t ω))) (sampleNoise t ω))

private lemma measurable_geoClipFullState_θ {d : ℕ} :
    Measurable (fun st : GeoClipFullState d ↦ st.θ) :=
  measurable_fst.comp (comap_measurable GeoClipFullState.toTuple)

private lemma measurable_geoClipFullState_a {d : ℕ} :
    Measurable (fun st : GeoClipFullState d ↦ st.a) :=
  measurable_fst.comp (measurable_snd.comp (comap_measurable GeoClipFullState.toTuple))

private lemma measurable_geoClipFullState_M {d : ℕ} :
    Measurable (fun st : GeoClipFullState d ↦ st.M) :=
  measurable_fst.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (comap_measurable GeoClipFullState.toTuple))))

private lemma measurable_geoClipFullState_M_inv {d : ℕ} :
    Measurable (fun st : GeoClipFullState d ↦ st.M_inv) :=
  measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (comap_measurable GeoClipFullState.toTuple))))

private lemma geoClipStateRun_eq_geoClipFullRun {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η h₁ h₂ β₁ β₂ γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : GeoClipSampleSpace d N) :
    geoClipStateRun gradF (fun st : GeoClipFullState d ↦ st.θ)
      (geoClipFullInit θ₀) (geoClipFullStep η h₁ h₂ β₁ β₂ γ) t ω =
    geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀
      (fun s ↦ sampleIdx s ω) (fun s ↦ sampleNoise s ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [geoClipStateRun_succ, geoClipFullRun_succ, ih]

/-- **End-to-end convergence of Algorithm 1 (`geoClipFullRun`) on the canonical product space**:
for an $L$-smooth empirical loss with bounded per-sample gradients (`‖∇f_k(θ)‖ ≤ G`), bounded
gradient variance (`≤ σ_g^2`), step size `0 < η < 2 / (3L)`, clamping thresholds `0 < h₁ ≤ h₂`,
trace budget `0 < γ`, and EMA weight `0 ≤ β₁ ≤ 1`, the full-covariance GeoClip trajectory
`geoClipFullRun` on `(GeoClipSampleSpace d N, geoClipProductMeasure d N NeZero.one_le σ)`
satisfies the Theorem 1 convergence bound. -/
theorem thm_convergence_geoClipFullRun {d N T : ℕ} [NeZero d] [NeZero N] (hT : 0 < T)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ θStar : EuclideanSpace ℝ (Fin d)} {L G σ_g σ η h₁ h₂ β₁ β₂ γ : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L (empiricalLoss f) (empiricalGrad gradF))
    (hgrad_meas : ∀ k, Measurable (gradF k)) (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    (hgrad_var : ∀ θ, (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ≤ σ_g ^ 2)
    (hθStar : IsMinOn (empiricalLoss f) Set.univ θStar)
    (hη_pos : 0 < η) (hη_lt : 3 * L * η < 2)
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ)
    (hβ₁_nonneg : 0 ≤ β₁) (hβ₁_le : β₁ ≤ 1) :
    let P := geoClipProductMeasure d N NeZero.one_le σ
    let ℱ := geoClipFiltration d N
    let st := fun t (ω : GeoClipSampleSpace d N) ↦
      geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ (fun s ↦ sampleIdx s ω) (fun s ↦ sampleNoise s ω) t
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖empiricalGrad gradF (st t ω).θ‖ ^ 2 ∂P ≤
      (empiricalLoss f θ₀ - empiricalLoss f θStar) / ((T : ℝ) * (η - 3 * L * η ^ 2 / 2)) +
      ((3 * L * η) / (2 - 3 * L * η)) * σ_g ^ 2 +
      ((L * η * σ ^ 2) / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T, ∫ ω, (((st t ω).Mᵀ * (st t ω).M)⁻¹).trace ∂P +
      (2 / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T,
          ∫ ω, betaScale G L η (st t ω).a *
            (((st t ω).Mᵀ * (st t ω).M *
              ProbabilityTheory.condCovMatrix P (ℱ t)
                (fun ω' ↦ gradF (sampleIdx t ω') (st t ω').θ)
                (fun ω' ↦ gradF (sampleIdx t ω') (st t ω').θ) ω).trace +
              ‖(st t ω).M.toEuclideanLin
                (P[fun ω' ↦ gradF (sampleIdx t ω') (st t ω').θ | ℱ t] ω - (st t ω).a)‖ ^ 2) ∂P := by
  have hG : 0 ≤ G :=
    (norm_nonneg (gradF ⟨0, NeZero.pos N⟩ 0)).trans (hgrad_bound ⟨0, NeZero.pos N⟩ 0)
  have hmain := thm_convergence_of_measurable_step (σ := σ)
    (C_M := max 1 (Real.sqrt (γ / ((d : ℝ) * h₁))))
    (C_Minv := max 1 (Real.sqrt ((d : ℝ) * h₂ / γ)))
    hT hf_smooth hgrad_meas hgrad_bound hgrad_var hθStar hη_pos hη_lt
    (geoClipFullInit θ₀) (geoClipFullStep η h₁ h₂ β₁ β₂ γ)
    (measurable_geoClipFullStep η h₁ h₂ β₁ β₂ γ)
    (fun st : GeoClipFullState d ↦ st.θ) measurable_geoClipFullState_θ
    (fun st : GeoClipFullState d ↦ st.a) measurable_geoClipFullState_a
    (fun st : GeoClipFullState d ↦ st.M) measurable_geoClipFullState_M
    (fun st : GeoClipFullState d ↦ st.M_inv) measurable_geoClipFullState_M_inv
    (fun _ _ _ ↦ rfl)
    (fun t ω ↦ by
      rw [geoClipStateRun_eq_geoClipFullRun]
      exact geoClipFullRun_mul_inv gradF η h₁ h₂ β₁ β₂ γ θ₀ _ _ hh₁ h12 hγ t)
    (fun t ω ↦ by
      rw [geoClipStateRun_eq_geoClipFullRun]
      exact geoClipFullRun_inv_mul gradF η h₁ h₂ β₁ β₂ γ θ₀ _ _ hh₁ h12 hγ t)
    (fun t ω ↦ by
      rw [geoClipStateRun_eq_geoClipFullRun]
      exact geoClipFullRun_opNorm_M_le gradF η h₁ h₂ β₁ β₂ γ θ₀ _ _ hh₁ hγ t)
    (fun t ω ↦ by
      rw [geoClipStateRun_eq_geoClipFullRun]
      exact geoClipFullRun_opNorm_M_inv_le gradF η h₁ h₂ β₁ β₂ γ θ₀ _ _ hh₁ h12 hγ t)
    (fun t ω ↦ by
      simp_rw [geoClipStateRun_eq_geoClipFullRun]
      exact geoClipFullRun_norm_a_le gradF η h₁ h₂ β₁ β₂ γ θ₀ _ _ G
        hh₁ h12 hγ hβ₁_nonneg hβ₁_le hG hgrad_bound t)
  dsimp only at hmain ⊢
  simp_rw [geoClipStateRun_eq_geoClipFullRun] at hmain
  exact hmain

end Papers.arxiv_2506_06549
