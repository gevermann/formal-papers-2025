module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.CollapseLinearMarginal
public import PaperLib.Probability.SpikedSampleCovariance.ShannonTransform

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Random-Matrix Marchenko–Pastur Limit for Linear Hyperplane Collapse

This module formalizes the random-matrix calculation in Section 4.3 (`main.tex:326–328`) of
George, Veiga, and Macris (`arXiv:2502.04339v1`):

- Almost-sure convergence of `(d k)⁻¹ log det(I + η sampleCovariance (X_k))` to
  `ProbabilityTheory.marchenkoPasturShannonTransform c η` under a Marchenko–Pastur schedule
  `d k / p k → c > 0` (`tendsto_ae_inv_mul_log_det_sampleCovariance`).
- Closed-form Tulino–Verdú limit when `p k / d k → β > 0`
  (`tendsto_ae_inv_mul_log_det_sampleCovariance_tulinoVerdu`, repairing `main.tex:327` via
  `ProbabilityTheory.marchenkoPasturShannonTransform_inv_eq`).
- Almost-sure convergence of the finite-`d` linear collapse free energy to
  `-(1/2) + α - (1/2) marchenkoPasturShannonTransform β⁻¹ (η_t ρ)`
  (`tendsto_ae_linearFreeEnergy_eq`).
- Concrete Rademacher witness (`rademacher_tendsto_ae_inv_mul_log_det_sampleCovariance`).

## Source correspondence

- `main.tex` (Section 4.3, lines 326–328).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2502_04339

/-! ### Random matrix `F` and Marchenko–Pastur Tulino–Verdú Shannon transform limit -/

section RandomMatrixMarchenkoPasturLimit

private lemma eigenvalues_le_nthEigenvalue_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvalues i ≤ hA.nthEigenvalue 0 := by
  by_contra hgt; push Not at hgt; set b : ℝ := hA.nthEigenvalue 0
  have h0 : (A.spectralMeasure hA : Measure ℝ) (Ioi b) = 0 := by
    rw [Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
      TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Ioi, Fintype.card_fin]
    have hsum0 : ∑ j : Fin (Fintype.card (Fin n)),
        (Ioi b).indicator (1 : ℝ → ℝ≥0∞) (hA.eigenvalues₀ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem ?_ _
      rw [mem_Ioi, not_lt, show b = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ from
        hA.nthEigenvalue_of_lt Fintype.card_pos]
      exact hA.eigenvalues₀_antitone (Nat.zero_le j.val)
    rw [hsum0, mul_zero]
  have hpos : (0 : ℝ≥0∞) < (A.spectralMeasure hA : Measure ℝ) (Ioi b) := by
    rw [Matrix.spectralMeasure_apply A hA measurableSet_Ioi, Fintype.card_fin]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)) ?_
    have hle := Finset.single_le_sum
      (f := fun j : Fin n ↦ (Ioi b).indicator (1 : ℝ → ℝ≥0∞) (hA.eigenvalues j))
      (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    rw [Set.indicator_of_mem hgt] at hle; exact (zero_lt_one.trans_le hle).ne'
  exact hpos.ne' h0

private lemma isIsotropicSpikedPopulation_one_elim0 {d : ℕ → ℕ} [∀ k, Nonempty (Fin (d k))]
    (hd : ∀ k, 0 < d k) :
    ProbabilityTheory.IsIsotropicSpikedPopulation
      (fun k ↦ (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)) 1 Fin.elim0 := by
  have hpsd : ∀ k, (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ).PosSemidef :=
    fun _ ↦ Matrix.PosSemidef.one
  have hspec1 : ∀ k, (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ).spectralMeasure
      (hpsd k).isHermitian = ⟨Measure.dirac 1, inferInstance⟩ := fun k ↦ by
    have heig : ∀ i : Fin (d k), (hpsd k).isHermitian.eigenvalues i = 1 := fun i ↦ by
      have hmul := (hpsd k).isHermitian.mulVec_eigenvectorBasis i
      have hne : ⇑((hpsd k).isHermitian.eigenvectorBasis i) ≠ (0 : Fin (d k) → ℝ) :=
        fun h0 ↦ (hpsd k).isHermitian.eigenvectorBasis.orthonormal.ne_zero i
          (WithLp.ofLp_injective 2 h0)
      rw [Matrix.one_mulVec] at hmul
      exact (smul_left_injective ℝ hne (by dsimp only; rw [one_smul]; exact hmul)).symm
    ext s hs; simp only [ProbabilityMeasure.coe_mk]
    rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
    simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hd k).ne')
      (ENNReal.natCast_ne_top (d k)), one_mul]
  have heig_all : ∀ k j : ℕ, j < d k → (hpsd k).isHermitian.nthEigenvalue j = 1 := fun k j hj ↦ by
    have hlt : j < Fintype.card (Fin (d k)) := by simpa using hj
    rw [(hpsd k).isHermitian.nthEigenvalue_of_lt hlt]; by_contra hne
    have h0 : ((1 : Matrix (Fin (d k)) (Fin (d k)) ℝ).spectralMeasure
        (hpsd k).isHermitian : Measure ℝ) {1}ᶜ = 0 := by rw [hspec1 k]; simp
    have hpos : (0 : ℝ≥0∞) < ((1 : Matrix (Fin (d k)) (Fin (d k)) ℝ).spectralMeasure
        (hpsd k).isHermitian : Measure ℝ) {1}ᶜ := by
      rw [Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
        TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton 1).compl]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
      have hle := Finset.single_le_sum
        (f := fun m : Fin (Fintype.card (Fin (d k))) ↦
          ({1}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) ((hpsd k).isHermitian.eigenvalues₀ m))
        (fun _ _ ↦ bot_le) (Finset.mem_univ ⟨j, hlt⟩)
      rw [Set.indicator_of_mem hne] at hle; exact (zero_lt_one.trans_le hle).ne'
    exact hpos.ne' h0
  rw [ProbabilityTheory.isIsotropicSpikedPopulation_iff, ProbabilityTheory.isSpikedPopulation_iff]
  refine ⟨zero_lt_one, ⟨ProbabilityTheory.isCompactNonnegProbMeasure_dirac_one,
    fun {i} ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hpsd, by simp_rw [hspec1]; exact tendsto_const_nhds,
    Eventually.of_forall fun k ↦ ⟨hd k, fun i ↦ Fin.elim0 i⟩, ?_⟩,
    hpsd, Eventually.of_forall fun k j _ hjp ↦ heig_all k j hjp⟩
  simp only [ProbabilityTheory.upperSupportEdge_dirac]
  have h0 : ∀ k, (hpsd k).isHermitian.nthEigenvalue 0 = 1 := fun k ↦ heig_all k 0 (hd k)
  simp_rw [h0]; exact tendsto_const_nhds

private lemma anisotropicSampleCovariance_one_eq {d p : ℕ} (Z : Matrix (Fin d) (Fin p) ℝ) :
    Matrix.anisotropicSampleCovariance (1 : Matrix (Fin d) (Fin d) ℝ) Z =
      Matrix.sampleCovariance Z := by
  rw [Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]

/-- **Random matrix Marchenko–Pastur Shannon transform limit** (`main.tex:326–328`):
under a Marchenko–Pastur schedule `d k / p k → c > 0` with strictly increasing `p` and an i.i.d.
standardized fourth-moment array `X`, `(d k)⁻¹ log det(I + η sampleCovariance (X_k))` converges
almost surely to `ProbabilityTheory.marchenkoPasturShannonTransform c η`. -/
theorem tendsto_ae_inv_mul_log_det_sampleCovariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d p : ℕ → ℕ} {c M₄ : ℝ}
    (hS : ProbabilityTheory.IsMarchenkoPasturSchedule d p c) (hp_mono : StrictMono p)
    (hM₄ : 0 < M₄) {X : Ω → ℕ × ℕ → ℝ}
    (hX : ProbabilityTheory.IsStandardizedFourthMomentIIDArray X P M₄)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (d k : ℝ)⁻¹ *
        Real.log (Matrix.det (1 + η • Matrix.sampleCovariance
          (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω))))
      atTop (𝓝 (ProbabilityTheory.marchenkoPasturShannonTransform c η)) := by
  let _ : ∀ k, Nonempty (Fin (d k)) := fun k ↦ ⟨⟨0, hS.featureDim_pos k⟩⟩
  have hsum : Summable (fun k : ℕ ↦ ((p k : ℝ) ^ 2)⁻¹) :=
    ProbabilityTheory.summable_inv_sq_of_strictMono hS.sampleSize_pos hp_mono
  have hpop := isIsotropicSpikedPopulation_one_elim0 (d := d) hS.featureDim_pos
  have hbulk := ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    hS hsum hM₄ hpop.isAnisotropicPopulation
    (fun k ↦ hX.isStandardizedFourthMomentMatrix_nestedMatrixSlice (d k) (p k))
  have hedge := ProbabilityTheory.isotropicSpiked_sampleCovariance_tendsto_ae_bulk
    hS hp_mono hM₄ hpop hX
  let M : ℝ := ProbabilityTheory.marchenkoPasturUpperEdge c + 1
  have hM_pos : 0 < M := by linarith [ProbabilityTheory.marchenkoPasturUpperEdge_pos c]
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + η * min (max x 0) M)
  have hφ_cont : Continuous φ := Continuous.log (by fun_prop) fun x ↦ by
    linarith [mul_nonneg hη.le (le_min (le_max_right x 0) hM_pos.le)]
  have hφ_bd : ∀ x : ℝ, ‖φ x‖ ≤ Real.log (1 + η * M) := fun x ↦ by
    have h0 : 0 ≤ min (max x 0) M := le_min (le_max_right _ _) hM_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [mul_nonneg hη.le h0]))]
    exact Real.log_le_log (by linarith [mul_nonneg hη.le h0])
      (by linarith [mul_le_mul_of_nonneg_left (min_le_right (max x 0) M) hη.le])
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_cont (Real.log (1 + η * M)) hφ_bd
  filter_upwards [hbulk, hedge] with ω hω_spec hω_edge
  have hmp_prob :
      (⟨ProbabilityTheory.generalizedMarchenkoPasturMeasure c (Measure.dirac 1),
        (ProbabilityTheory.isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          hS.aspectRatio_pos
          hpop.isAnisotropicPopulation.isCompactNonnegProbMeasure).isProbabilityMeasure⟩ :
        ProbabilityMeasure ℝ) =
      ⟨ProbabilityTheory.marchenkoPasturMeasure c,
        ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le⟩ := by
    ext s
    simp [ProbabilityTheory.generalizedMarchenkoPasturMeasure_dirac hS.aspectRatio_pos zero_le_one]
  have hω_mp : Tendsto
      (fun k ↦ (Matrix.sampleCovariance
        (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance _))
      atTop
      (𝓝 ⟨ProbabilityTheory.marchenkoPasturMeasure c,
        ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le⟩) := by
    have hspec_eq : ∀ k,
        (Matrix.anisotropicSampleCovariance (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
          (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _) =
        (Matrix.sampleCovariance
          (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance _) := fun k ↦
      Matrix.spectralMeasure_eq_of_charpoly_eq _ _
        (congrArg Matrix.charpoly (anisotropicSampleCovariance_one_eq _))
    simp_rw [hspec_eq] at hω_spec; rwa [hmp_prob] at hω_spec
  have hlim_f : Tendsto
      (fun k ↦ ∫ x, f x ∂((Matrix.sampleCovariance
        (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance _) : Measure ℝ))
      atTop (𝓝 (∫ x, f x ∂(ProbabilityTheory.marchenkoPasturMeasure c))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω_mp) f
  have hlim_rhs : ∫ x, f x ∂(ProbabilityTheory.marchenkoPasturMeasure c) =
      ProbabilityTheory.marchenkoPasturShannonTransform c η := by
    rw [ProbabilityTheory.marchenkoPasturShannonTransform_def]; refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure c] with x hx
    change Real.log (1 + η * min (max x 0) M) = Real.log (1 + η * x)
    rw [max_eq_left hx.1, min_eq_left (hx.2.trans (by dsimp only [M]; linarith))]
  rw [hlim_rhs] at hlim_f
  have hev_edge : ∀ᶠ k in atTop,
      (Matrix.isHermitian_sampleCovariance
        (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)).nthEigenvalue 0 ≤ M := by
    have heq_eig : ∀ k,
        (Matrix.isHermitian_anisotropicSampleCovariance
          (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)
          (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)).nthEigenvalue 0 =
        (Matrix.isHermitian_sampleCovariance
          (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)).nthEigenvalue 0 := fun k ↦
      Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ _
        (congrArg Matrix.charpoly (anisotropicSampleCovariance_one_eq _)) 0
    simp_rw [heq_eig, one_mul] at hω_edge
    exact (hω_edge.eventually (Iio_mem_nhds (by dsimp only [M]; linarith))).mono fun _ h ↦ h.le
  refine hlim_f.congr' ?_; filter_upwards [hev_edge] with k hk
  have : NeZero (d k) := ⟨(hS.featureDim_pos k).ne'⟩
  let Sk := Matrix.sampleCovariance (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)
  have hSk_psd : Sk.PosSemidef := Matrix.posSemidef_sampleCovariance _
  have hSk_herm : Sk.IsHermitian := Matrix.isHermitian_sampleCovariance _
  have heig_mem : ∀ i : Fin (d k), hSk_herm.eigenvalues i ∈ Icc 0 M := fun i ↦
    ⟨hSk_psd.eigenvalues_nonneg i, (eigenvalues_le_nthEigenvalue_zero hSk_herm i).trans hk⟩
  have hdet_eq : (1 + η • Sk).det = ∏ i : Fin (d k), (1 + η * hSk_herm.eigenvalues i) := by
    have h1 := hSk_herm.det_one_sub_smul (-η); rw [neg_smul, sub_neg_eq_add] at h1
    simpa only [RCLike.ofReal_real_eq_id, id_eq, neg_mul, sub_neg_eq_add] using h1
  have hlog_det :
      Real.log (1 + η • Sk).det = ∑ i : Fin (d k), Real.log (1 + η * hSk_herm.eigenvalues i) := by
    rw [hdet_eq, Real.log_prod]
    exact fun i _ ↦ (by linarith [mul_nonneg hη.le (heig_mem i).1] :
      0 < 1 + η * hSk_herm.eigenvalues i).ne'
  rw [Matrix.integral_spectralMeasure Sk hSk_herm f, Fintype.card_fin, smul_eq_mul, hlog_det]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Real.log (1 + η * min (max (hSk_herm.eigenvalues i) 0) M) =
    Real.log (1 + η * hSk_herm.eigenvalues i)
  rw [max_eq_left (heig_mem i).1, min_eq_left (heig_mem i).2]

private lemma isMarchenkoPasturSchedule_inv_of_ratio {d p : ℕ → ℕ} {β : ℝ} (hβ : 0 < β)
    (hd : ∀ k, 0 < d k) (hp : ∀ k, 0 < p k) (hp_mono : StrictMono p)
    (hRatio : Tendsto (fun k ↦ (p k : ℝ) / (d k : ℝ)) atTop (𝓝 β)) :
    ProbabilityTheory.IsMarchenkoPasturSchedule d p β⁻¹ :=
  (ProbabilityTheory.isMarchenkoPasturSchedule_iff d p β⁻¹).mpr
    ⟨hd, hp, hp_mono.tendsto_atTop, inv_pos.mpr hβ,
      (hRatio.inv₀ hβ.ne').congr fun k ↦ by rw [inv_div]⟩

/-- Closed-form Tulino–Verdú limit (`main.tex:327` repaired with `(1 ± √β)²` inside
`tulinoVerduAux`) for `(d k)⁻¹ log det(I + η_t ρ sampleCovariance (X_k))` when `p k / d k → β > 0`.
-/
theorem tendsto_ae_inv_mul_log_det_sampleCovariance_tulinoVerdu {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d p : ℕ → ℕ} {β M₄ : ℝ} (hβ : 0 < β)
    (hd : ∀ k, 0 < d k) (hp : ∀ k, 0 < p k) (hp_mono : StrictMono p)
    (hRatio : Tendsto (fun k ↦ (p k : ℝ) / (d k : ℝ)) atTop (𝓝 β)) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : ProbabilityTheory.IsStandardizedFourthMomentIIDArray X P M₄)
    {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (d k : ℝ)⁻¹ *
        Real.log (Matrix.det (1 + (ouSnr t * ρ) • Matrix.sampleCovariance
          (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω))))
      atTop
      (𝓝 (β * Real.log (1 + (ouSnr t * ρ) / β -
            ProbabilityTheory.tulinoVerduAux ((ouSnr t * ρ) / β) β / 4) +
          Real.log (1 + (ouSnr t * ρ) -
            ProbabilityTheory.tulinoVerduAux ((ouSnr t * ρ) / β) β / 4) -
          (β / (4 * (ouSnr t * ρ))) *
            ProbabilityTheory.tulinoVerduAux ((ouSnr t * ρ) / β) β)) := by
  have hη : 0 < ouSnr t * ρ := by
    rw [ouSnr_def]
    exact mul_pos (div_pos (sq_pos_of_pos (ouSignalScale_pos t)) (ouNoiseVar_pos ht)) hρ
  have hlim := tendsto_ae_inv_mul_log_det_sampleCovariance
    (isMarchenkoPasturSchedule_inv_of_ratio hβ hd hp hp_mono hRatio) hp_mono hM₄ hX hη
  rwa [ProbabilityTheory.marchenkoPasturShannonTransform_inv_eq hβ hη] at hlim

/-- Almost-sure convergence of the finite-`d` linear collapse free energy to the Marchenko–Pastur
Shannon transform limit (`main.tex:311, 326–328`). -/
theorem tendsto_ae_linearFreeEnergy_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d p : ℕ → ℕ} {β M₄ : ℝ} (hβ : 0 < β) (hd : ∀ k, 0 < d k)
    (hp : ∀ k, 0 < p k) (hp_mono : StrictMono p)
    (hRatio : Tendsto (fun k ↦ (p k : ℝ) / (d k : ℝ)) atTop (𝓝 β)) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : ProbabilityTheory.IsStandardizedFourthMomentIIDArray X P M₄)
    (μ : ∀ k, Fin (p k) → ℝ) {α t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ α + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
        (d k : ℝ)⁻¹ * ∫ x : Fin (d k) → ℝ,
          forwardComponentDensity (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)
            id ρ (μ k) t x *
            Real.log (forwardComponentDensity
              (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω) id ρ (μ k) t x))
      atTop
      (𝓝 (-(1 / 2 : ℝ) + α -
        (1 / 2 : ℝ) * ProbabilityTheory.marchenkoPasturShannonTransform β⁻¹ (ouSnr t * ρ))) := by
  have hh : 0 < ouNoiseVar t := ouNoiseVar_pos ht
  have hη : 0 < ouSnr t * ρ := by
    rw [ouSnr_def]; exact mul_pos (div_pos (sq_pos_of_pos (ouSignalScale_pos t)) hh) hρ
  filter_upwards [tendsto_ae_inv_mul_log_det_sampleCovariance
    (isMarchenkoPasturSchedule_inv_of_ratio hβ hd hp hp_mono hRatio) hp_mono hM₄ hX hη] with ω hω
  have heq : ∀ k,
      α + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
          (d k : ℝ)⁻¹ * ∫ x : Fin (d k) → ℝ,
            forwardComponentDensity (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)
              id ρ (μ k) t x *
              Real.log (forwardComponentDensity
                (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω) id ρ (μ k) t x) =
        -(1 / 2 : ℝ) + α - (1 / 2 : ℝ) * ((d k : ℝ)⁻¹ *
          Real.log (Matrix.det (1 + (ouSnr t * ρ) • Matrix.sampleCovariance
            (ProbabilityTheory.nestedMatrixSlice X (d k) (p k) ω)))) := fun k ↦ by
    rw [integral_forwardComponentDensity_id_mul_log _ hρ (μ k) ht (hp k) (hd k),
      Real.log_mul (by positivity) hh.ne']; ring
  simp_rw [heq]; exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hω)

/-- Concrete Rademacher witness (`d k = 2 * (k + 2)`, `p k = k + 2`, `β = 1 / 2`) for the random
matrix Marchenko–Pastur Shannon transform limit. -/
theorem rademacher_tendsto_ae_inv_mul_log_det_sampleCovariance {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂ProbabilityTheory.rademacherArrayMeasure, Tendsto
      (fun k ↦ ((2 * (k + 2) : ℕ) : ℝ)⁻¹ *
        Real.log (Matrix.det (1 + η • Matrix.sampleCovariance
          (ProbabilityTheory.nestedMatrixSlice ProbabilityTheory.rademacherNestedArray
            (2 * (k + 2)) (k + 2) ω))))
      atTop (𝓝 (ProbabilityTheory.marchenkoPasturShannonTransform 2 η)) := by
  have hS : ProbabilityTheory.IsMarchenkoPasturSchedule
      (fun k ↦ 2 * (k + 2)) (fun k ↦ k + 2) 2 := by
    refine (ProbabilityTheory.isMarchenkoPasturSchedule_iff _ _ 2).mpr
      ⟨fun _ ↦ by omega, fun _ ↦ by omega, tendsto_add_atTop_nat 2, by norm_num, ?_⟩
    have hconst : (fun k : ℕ ↦ ((2 * (k + 2) : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) =
        fun _ ↦ (2 : ℝ) := funext fun k ↦ by
      have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hk]
    rw [hconst]; exact tendsto_const_nhds
  exact tendsto_ae_inv_mul_log_det_sampleCovariance hS
    (fun _ _ h ↦ Nat.add_lt_add_right h 2) zero_lt_one
    ProbabilityTheory.isStandardizedFourthMomentIIDArray_rademacherNestedArray hη

end RandomMatrixMarchenkoPasturLimit

end Papers.arxiv_2502_04339
