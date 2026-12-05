/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.MatrixPerturbation
public import Papers.arxiv_2507_01167.OrthJacLimit
public import Papers.arxiv_2507_01167.SubsequenceSVD
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Mann–Wald Continuous Mapping and `\chi^2_{d - d_\gamma}` Score Limit (`lem:LemA3`)

Proves the almost-everywhere continuous mapping theorem across varying probability spaces,
identifies `orthAnnihilator A` with `(LinearMap.range A.toEuclideanLin)ᗮ.starProjection`, shows
exact `\chi^2_{d - d_\gamma}` law for projected standard Gaussian quadratic forms with independent
almost-surely full-rank projection matrix `A`, and establishes Lemma 4 (`lem:LemA3`, Appendix B.5
of `arXiv:2507.01167v1`) under standard Lean axioms.

## Main declarations

* `tendstoInDistribution_comp_of_ae_continuousAt`: Mann–Wald almost-everywhere continuous mapping
  across varying probability spaces (`vanderVaartWellner1996`, Theorem 1.3.6).
* `toEuclideanLin_orthAnnihilator_eq_starProjection`, `hasLaw_quadForm_orthAnnihilator_chiSquared`:
  projection-range identification and conditional-Gaussian `\chi^2_{d - d_\gamma}` law.
* `orthProjected_score_tendstoInDistribution_chiSquared`,
  `orthProjected_score_tendstoInDistribution_of_hasLaw_chiSquared`: convergence in distribution of
  the orthogonalized projected score quadratic form to `\chi^2_{d - d_\gamma}` (`lem:LemA3`).

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Appendix B.5, `lem:LemA3` (L1979–2023): `tendstoInDistribution_comp_of_ae_continuousAt`,
    `hasLaw_quadForm_orthAnnihilator_chiSquared`,
    `orthProjected_score_tendstoInDistribution_chiSquared`.

-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section OrthogonalProjectedScoreLimit

variable {Ω : Type*} [MeasurableSpace Ω] {d d_β d_γ : ℕ}

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_matrix_mulVec {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} {v : Ω → Fin n → ℝ}
    (hM : Measurable M) (hv : Measurable v) : Measurable (fun ω ↦ M ω *ᵥ v ω) :=
  measurable_pi_iff.mpr fun i ↦ by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      (hM.eval_matrix).mul ((measurable_pi_apply j).comp hv)

/-- Mann–Wald almost-everywhere continuous mapping theorem across varying probability spaces: if
`X_k →_d Z` in a space with outer-approximable closed sets (such as any pseudo-metrizable space)
and `g : E → F` is measurable and `(P'.map Z)`-almost everywhere continuous, then
`g ∘ X_k →_d g ∘ Z`. -/
theorem tendstoInDistribution_comp_of_ae_continuousAt
    {ι E F Ω' : Type*} {Ω_seq : ι → Type*} [∀ i, MeasurableSpace (Ω_seq i)]
    {P_seq : (i : ι) → Measure (Ω_seq i)} [∀ i, IsProbabilityMeasure (P_seq i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {l : Filter ι} [l.IsCountablyGenerated] {X : (i : ι) → Ω_seq i → E} {Z : Ω' → E} {g : E → F}
    (hXZ : TendstoInDistribution X l Z P_seq P') (hg_meas : Measurable g)
    (hg_cont : ∀ᵐ x ∂(P'.map Z), ContinuousAt g x) :
    TendstoInDistribution (fun i ↦ g ∘ X i) l (g ∘ Z) P_seq P' := by
  refine ⟨fun i ↦ hg_meas.comp_aemeasurable (hXZ.forall_aemeasurable i),
    hg_meas.comp_aemeasurable hXZ.aemeasurable_limit,
    tendsto_of_forall_isOpen_le_liminf' fun U hU ↦ ?_⟩
  let V : Set E := interior (g ⁻¹' U)
  have hV_open : IsOpen V := isOpen_interior
  have hV_sub : V ⊆ g ⁻¹' U := interior_subset
  have hdiff_null : (P'.map Z) (g ⁻¹' U \ V) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hg_cont)
    intro hcont
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (hcont.preimage_mem_nhds (hU.mem_nhds hx.1)))
  have hmeas_eq : (P'.map Z) (g ⁻¹' U) = (P'.map Z) V := by
    have hsub : (g ⁻¹' U) ⊆ V ∪ (g ⁻¹' U \ V) :=
      fun x hx ↦ by_cases (fun hxV : x ∈ V ↦ Or.inl hxV) (fun hxV ↦ Or.inr ⟨hx, hxV⟩)
    exact le_antisymm (le_trans (measure_mono hsub)
      (le_trans (measure_union_le V (g ⁻¹' U \ V)) (by rw [hdiff_null, add_zero])))
      (measure_mono hV_sub)
  have hmap_Z : P'.map (g ∘ Z) U = (P'.map Z) V := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hXZ.aemeasurable_limit,
      Measure.map_apply hg_meas hU.measurableSet, hmeas_eq]
  have hliminf_V := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hXZ.tendsto hV_open
  simp only [ProbabilityMeasure.coe_mk] at hliminf_V ⊢
  rw [hmap_Z]
  refine le_trans hliminf_V (liminf_le_liminf (Filter.Eventually.of_forall fun i ↦ ?_))
  rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hXZ.forall_aemeasurable i),
    Measure.map_apply hg_meas hU.measurableSet]
  exact measure_mono hV_sub

/-- On `EuclideanSpace ℝ (Fin d)`, `orthAnnihilator A` represents the orthogonal projection
`(LinearMap.range A.toEuclideanLin)ᗮ.starProjection`. -/
theorem toEuclideanLin_orthAnnihilator_eq_starProjection (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    (orthAnnihilator A).toEuclideanLin =
      ((LinearMap.range A.toEuclideanLin)ᗮ.starProjection :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have hP_herm := colSpaceProj_isHermitian A
  have hP_idem := colSpaceProj_idempotent A
  have hpinv : colSpaceProj A = (colSpaceProj A).hermitianPseudoInverse :=
    eq_hermitianPseudoInverse_of_penrose hP_herm (by rw [hP_idem, hP_idem])
      (by rw [hP_idem, hP_idem]) (by rwa [hP_idem]) (by rwa [hP_idem])
  have hP_range : (colSpaceProj A).hermitianRangeProj = colSpaceProj A := by
    rw [hermitianRangeProj_def, ← hpinv, hP_idem]
  have hrange_eq : LinearMap.range (colSpaceProj A).toEuclideanLin =
      LinearMap.range A.toEuclideanLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨((Aᵀ * A).hermitianPseudoInverse * Aᵀ).toEuclideanLin x, ?_⟩
      simp [colSpaceProj_def, Matrix.mul_assoc, toLpLin_mul_same]
    · rintro _ ⟨x, rfl⟩
      refine ⟨A.toEuclideanLin x, ?_⟩
      have h := congrArg (fun M ↦ M.toEuclideanLin x) (colSpaceProj_mul_self A)
      rwa [toLpLin_mul_same] at h
  have hP_star : (colSpaceProj A).toEuclideanLin =
      ((LinearMap.range A.toEuclideanLin).starProjection :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    have hstar_eq : ∀ {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
        [FiniteDimensional ℝ K₁] [FiniteDimensional ℝ K₂],
        K₁ = K₂ →
        (K₁.starProjection : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
          (K₂.starProjection : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
      intro K₁ K₂ _ _ hK; subst hK; rfl
    rw [← hP_range, Matrix.toEuclideanLin_hermitianRangeProj hP_herm]
    exact hstar_eq hrange_eq
  rw [orthAnnihilator_def, map_sub, toLpLin_one, hP_star, Submodule.starProjection_orthogonal]
  rfl

private lemma measurable_orthAnnihilator :
    Measurable (orthAnnihilator : Matrix (Fin d) (Fin d_γ) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have hgram : Measurable (fun A : Matrix (Fin d) (Fin d_γ) ℝ ↦ Aᵀ * A) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  have hpinv : Measurable (fun A : Matrix (Fin d) (Fin d_γ) ℝ ↦ (Aᵀ * A).hermitianPseudoInverse) :=
    Matrix.measurable_hermitianPseudoInverse.comp hgram
  have hmul1 : Measurable (fun p : Matrix (Fin d) (Fin d_γ) ℝ × Matrix (Fin d_γ) (Fin d_γ) ℝ ↦
      p.1 * p.2 * p.1ᵀ) :=
    ((continuous_fst.matrix_mul continuous_snd).matrix_mul
      continuous_fst.matrix_transpose).measurable
  exact measurable_const.sub (hmul1.comp (measurable_id.prodMk hpinv))

private lemma measurable_qForm :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d_γ) ℝ ↦
      p.1.ofLp ⬝ᵥ ((orthAnnihilator p.2) *ᵥ p.1.ofLp)) := by
  simp only [dotProduct, mulVec]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  refine (((measurable_pi_apply i).comp
    ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst))).mul ?_
  exact Finset.measurable_sum _ fun j _ ↦
    ((measurable_orthAnnihilator.comp measurable_snd).eval_matrix).mul
      ((measurable_pi_apply j).comp ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst))

/-- If `Z_ε ~ stdGaussian (EuclideanSpace ℝ (Fin d))` is independent of a random `(d × d_γ)` matrix
`A` (`d_γ ≤ d`) that has full column rank almost surely, then the projected quadratic form
`Z_ε' M_A Z_ε` has law `chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))`. -/
theorem hasLaw_quadForm_orthAnnihilator_chiSquared
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hd : d_γ ≤ d) {Z_ε : Ω' → EuclideanSpace ℝ (Fin d)} {A : Ω' → Matrix (Fin d) (Fin d_γ) ℝ}
    (hZ : HasLaw Z_ε (stdGaussian (EuclideanSpace ℝ (Fin d))) P') (hA_meas : AEMeasurable A P')
    (hind : IndepFun Z_ε A P') (hinj : ∀ᵐ ω' ∂P', Function.Injective (A ω').mulVec) :
    HasLaw (fun ω' ↦ (Z_ε ω').ofLp ⬝ᵥ ((orthAnnihilator (A ω')) *ᵥ (Z_ε ω').ofLp))
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) P' := by
  let qForm : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d_γ) ℝ → ℝ :=
    fun p ↦ p.1.ofLp ⬝ᵥ ((orthAnnihilator p.2) *ᵥ p.1.ofLp)
  have hq_meas : Measurable qForm := measurable_qForm
  have hprod_map := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hA_meas).mp hind
  have hZA_meas : AEMeasurable (fun ω' ↦ (Z_ε ω', A ω')) P' := hZ.aemeasurable.prodMk hA_meas
  refine ⟨hq_meas.comp_aemeasurable hZA_meas, ?_⟩
  change P'.map (qForm ∘ fun ω' ↦ (Z_ε ω', A ω')) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hq_meas.aemeasurable hZA_meas, hprod_map, hZ.map_eq]
  ext S hS
  have hswap : ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (P'.map A)) (qForm ⁻¹' S) =
      ((P'.map A).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) (Prod.swap ⁻¹' (qForm ⁻¹' S)) := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap (hq_meas hS)]
  rw [Measure.map_apply hq_meas hS, hswap, Measure.prod_apply (measurable_swap (hq_meas hS))]
  have hae_slice : ∀ᵐ B ∂(P'.map A),
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (Prod.mk B ⁻¹' (Prod.swap ⁻¹' (qForm ⁻¹' S))) =
        TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ)) S := by
    have hinj_map : ∀ᵐ B ∂(P'.map A), Function.Injective B.mulVec := by
      rw [ae_iff, Measure.map_apply_of_aemeasurable hA_meas measurableSet_not_injective_mulVec]
      exact ae_iff.mp hinj
    refine hinj_map.mono fun B hB ↦ ?_
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (LinearMap.range B.toEuclideanLin)ᗮ
    have hquad_eq (z : EuclideanSpace ℝ (Fin d)) : qForm (z, B) = ‖K.starProjection z‖ ^ 2 := by
      have hHerm := orthAnnihilator_isHermitian B
      have hIdem := orthAnnihilator_idempotent B
      have hproj_z : (orthAnnihilator B).toEuclideanLin z = K.starProjection z := by
        rw [toEuclideanLin_orthAnnihilator_eq_starProjection]; rfl
      have hsymm : ((orthAnnihilator B) *ᵥ z.ofLp) ⬝ᵥ ((orthAnnihilator B) *ᵥ z.ofLp) =
          z.ofLp ⬝ᵥ ((orthAnnihilator B) *ᵥ z.ofLp) := by
        conv_lhs => arg 2; rw [← hHerm.eq, conjTranspose_eq_transpose_of_trivial]
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          mulVec_mulVec, hIdem, dotProduct_comm]
      rw [← real_inner_self_eq_norm_sq, ← hproj_z, PiLp.inner_apply]
      have hinner_eq :
          (∑ i : Fin d, inner ℝ (((orthAnnihilator B).toEuclideanLin z).ofLp i)
            (((orthAnnihilator B).toEuclideanLin z).ofLp i)) =
          ((orthAnnihilator B) *ᵥ z.ofLp) ⬝ᵥ ((orthAnnihilator B) *ᵥ z.ofLp) := by
        simp only [RCLike.inner_apply, conj_trivial,
          Matrix.ofLp_toLpLin (p := 2) (q := 2) (orthAnnihilator B) z, Matrix.toLin'_apply',
          dotProduct]
        rfl
      exact hsymm.symm.trans hinner_eq.symm
    have hpre_S : Prod.mk B ⁻¹' (Prod.swap ⁻¹' (qForm ⁻¹' S)) =
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖K.starProjection z‖ ^ 2) ⁻¹' S := by
      ext z; simp [hquad_eq]
    have hdim_K : (Module.finrank ℝ K : ℝ) = (d : ℝ) - (d_γ : ℝ) := by
      have htot := Submodule.finrank_add_finrank_orthogonal (LinearMap.range B.toEuclideanLin)
      have hinj_lin : Function.Injective B.toEuclideanLin := fun u v huv ↦ by
        ext j; refine congrFun (hB ?_) j
        ext i; simpa [Matrix.ofLp_toLpLin] using congrArg (fun w ↦ w.ofLp i) huv
      rw [LinearMap.finrank_range_of_inj hinj_lin, finrank_euclideanSpace, Fintype.card_fin,
        finrank_euclideanSpace, Fintype.card_fin] at htot
      have hk_nat : Module.finrank ℝ K = d - d_γ := by dsimp [K]; omega
      rw [hk_nat, Nat.cast_sub hd]
    rw [hpre_S, ← Measure.map_apply (by fun_prop) hS,
      Submodule.map_norm_sq_starProjection_stdGaussian K, hdim_K]
  have _ : IsProbabilityMeasure (P'.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA_meas).mpr inferInstance
  rw [lintegral_congr_ae hae_slice, lintegral_const, measure_univ, mul_one]

/-- Lemma 4 (`lem:LemA3`, canonical `id` form): along **every** converging subsequence `subseq`
(across all weak, partial, and strong identification ranks `0 ≤ r ≤ d_γ` with `d_γ ≤ d`), the
orthogonalized projected score quadratic form
`n_k \hat{g}_{n_k,0}' \hat{\Omega}_{n_k,0}^{-1/2} M_{\hat{A}_{n_k}}`
`\hat{\Omega}_{n_k,0}^{-1/2} \hat{g}_{n_k,0}` converges in distribution to `\chi^2_{d - d_\gamma}`.
-/
theorem orthProjected_score_tendstoInDistribution_chiSquared [NeZero d]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    {k : ℝ → ℝ} (hk : IsStandardHACKernel k) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hd : d_γ ≤ d) (hsub : StrictMono subseq)
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hOmega : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hLambda : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim) :
    let _ : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
        (sub_nonneg.mpr (Nat.cast_le.mpr hd))
    TendstoInDistribution
      (fun m ω ↦
        let omHalfInv :=
          (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹
        let g0 := empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω
        let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
        (subseq m : ℝ) * (g0 ⬝ᵥ (omHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omHalfInv *ᵥ g0)))))
      atTop id (fun m ↦ P (subseq m))
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) := by
  classical
  let _ : IsProbabilityMeasure
    (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (sub_nonneg.mpr (Nat.cast_le.mpr hd))
  let stat : ℕ → Ω → ℝ := fun n ω ↦
    let omHalfInv := (CFC.sqrt (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω))⁻¹
    let g0 := empiricalMoment g n (β₀ n) (γ₀ n) ω
    let Ahat := orthJacMatrix k a g gJac β₀ γ₀ n ω
    (n : ℝ) * (g0 ⬝ᵥ (omHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omHalfInv *ᵥ g0))))
  have hMeas_stat (n : ℕ) : Measurable (stat n) := by
    have hg0 := measurable_empiricalMoment hMeas n
    have hom := measurable_hacLongRunVar (k := k) (a := a) hMeas n
    have hAhat := measurable_orthJacMatrix (k := k) (a := a) hMeas n
    have hoh := measurable_matrix_inv.comp (Matrix.measurable_cfc_sqrt.comp hom)
    have hm1 := measurable_matrix_mulVec hoh hg0
    have hm2 := measurable_matrix_mulVec (measurable_orthAnnihilator.comp hAhat) hm1
    have hm3 := measurable_matrix_mulVec hoh hm2
    simp only [stat, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hg0).mul ((measurable_pi_apply i).comp hm3))
  refine ⟨fun m ↦ (hMeas_stat (subseq m)).aemeasurable, measurable_id.aemeasurable, ?_⟩
  refine Filter.tendsto_of_subseq_tendsto fun ns hns_top ↦ ?_
  obtain ⟨φ, hφ_mono, hnsφ_mono⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns_top
  let sub₁ : ℕ → ℕ := fun m ↦ subseq (ns (φ m))
  have hsub₁_mono : StrictMono sub₁ := hsub.comp hnsφ_mono
  have hOmega₁ : HoldsOmegaConv P Θ k a g β₀ γ₀ sub₁ βLim γLim ΩLim := by
    obtain ⟨K_Ω, hK_pos, hCont, hMin, hPop, hOm0, hOmHat⟩ := hOmega
    refine ⟨K_Ω, hK_pos, hCont, hMin, hPop.comp hnsφ_mono.tendsto_atTop,
      fun ε hε ↦ (hOm0 ε hε).comp hnsφ_mono.tendsto_atTop, ?_⟩
    intro βHat γHat hθ_conv ε hε
    let βExt : ℕ → Ω → Fin d_β → ℝ := fun n ω ↦ if n ∈ Set.range sub₁ then βHat n ω else βLim
    let γExt : ℕ → Ω → Fin d_γ → ℝ := fun n ω ↦ if n ∈ Set.range sub₁ then γHat n ω else γLim
    have hExt_conv : ∀ δ : ℝ, 0 < δ → Tendsto (fun r ↦ (P (subseq r)).real {ω | δ ≤
        ‖(βExt (subseq r) ω, γExt (subseq r) ω) - (βLim, γLim)‖}) atTop (𝓝 0) := by
      intro δ hδ; rw [Metric.tendsto_nhds]; intro η hη
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp ((hθ_conv δ hδ).eventually (gt_mem_nhds hη))
      refine Filter.eventually_atTop.mpr ⟨ns (φ M₀), fun r hr ↦ ?_⟩
      by_cases hmem : subseq r ∈ Set.range sub₁
      · obtain ⟨m, hm_eq⟩ := hmem
        have hrm : r = ns (φ m) := hsub.injective hm_eq.symm
        have hm_ge : M₀ ≤ m := hnsφ_mono.le_iff_le.mp (hr.trans_eq hrm)
        have h1_sub : βExt (sub₁ m) = βHat (sub₁ m) := funext fun ω ↦ by
          dsimp only [βExt]; exact ite_eq_left ⟨m, rfl⟩
        have h2_sub : γExt (sub₁ m) = γHat (sub₁ m) := funext fun ω ↦ by
          dsimp only [γExt]; exact ite_eq_left ⟨m, rfl⟩
        rw [hrm, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        change (P (sub₁ m)).real
          {ω | δ ≤ ‖(βExt (sub₁ m) ω, γExt (sub₁ m) ω) - (βLim, γLim)‖} < η
        rw [h1_sub, h2_sub]
        exact hM₀ m hm_ge
      · have h1_out : ∀ ω, βExt (subseq r) ω = βLim := fun ω ↦ by
          dsimp only [βExt]; exact ite_eq_right hmem
        have h2_out : ∀ ω, γExt (subseq r) ω = γLim := fun ω ↦ by
          dsimp only [γExt]; exact ite_eq_right hmem
        have hemp : {ω : Ω | δ ≤ ‖(βExt (subseq r) ω, γExt (subseq r) ω) - (βLim, γLim)‖} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
            h1_out ω, h2_out ω, sub_self, norm_zero]
          exact hδ
        rw [hemp, measureReal_empty, Real.dist_eq, sub_zero, abs_zero]
        exact hη
    refine ((hOmHat βExt γExt hExt_conv ε hε).comp hnsφ_mono.tendsto_atTop).congr fun m ↦ ?_
    have h1 : βExt (sub₁ m) = βHat (sub₁ m) := funext fun ω ↦ by
      dsimp only [βExt]; exact ite_eq_left ⟨m, rfl⟩
    have h2 : γExt (sub₁ m) = γHat (sub₁ m) := funext fun ω ↦ by
      dsimp only [γExt]; exact ite_eq_left ⟨m, rfl⟩
    change (P (sub₁ m)).real
        {ω | ε ≤ ‖hacLongRunVar k a g (sub₁ m) (βExt (sub₁ m) ω) (γExt (sub₁ m) ω) ω -
          ΩLim βLim γLim‖} = _
    rw [h1, h2]
  have hLambda₁ : HoldsLambdaConv P k a g gJac β₀ γ₀ sub₁ ΛVLim := by
    obtain ⟨hLZ, hLV, hExp⟩ := hLambda
    exact ⟨fun ε hε ↦ (hLZ ε hε).comp hnsφ_mono.tendsto_atTop,
      fun ε hε ↦ (hLV ε hε).comp hnsφ_mono.tendsto_atTop, hExp.comp hnsφ_mono.tendsto_atTop⟩
  have hCLT₁ : HoldsJointCLT P g gJac β₀ γ₀ sub₁ SigmaSeq SigmaLim := by
    obtain ⟨bS, hbS, hSm, hPos, hConv, hDist⟩ := hCLT
    exact ⟨bS, hbS, hSm, hPos, hConv.comp hnsφ_mono.tendsto_atTop,
      ⟨fun m ↦ hDist.forall_aemeasurable (ns (φ m)), hDist.aemeasurable_limit,
        hDist.tendsto.comp hnsφ_mono.tendsto_atTop⟩⟩
  obtain ⟨τ, T_k, L_k, Z_ε, A_lim, hτ_mono, hUnits, hZε_law, hind_ZA, hinj_A, hJoint⟩ :=
    exists_subseq_scaled_orthJacMatrix_tendstoInDistribution_fullRank P Θ hk a g gJac β₀ γ₀
      sub₁ βLim γLim ΩLim ΛVLim SigmaSeq SigmaLim hd hsub₁_mono hMeas hLp hOmega₁ hLambda₁ hCLT₁
  let qForm : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d_γ) ℝ → ℝ :=
    fun p ↦ p.1.ofLp ⬝ᵥ ((orthAnnihilator p.2) *ᵥ p.1.ofLp)
  have hq_ae_cont : ∀ᵐ p ∂((stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))).map
      fun z ↦ (Z_ε z, A_lim z)), ContinuousAt qForm p := by
    have hinj_push : ∀ᵐ p ∂((stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))).map
        fun z ↦ (Z_ε z, A_lim z)), Function.Injective p.2.mulVec := by
      change ((stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))).map
        fun z ↦ (Z_ε z, A_lim z)) (Prod.snd ⁻¹' {M | ¬ Function.Injective M.mulVec}) = 0
      rw [Measure.map_apply_of_aemeasurable hJoint.aemeasurable_limit
        (measurableSet_not_injective_mulVec.preimage measurable_snd)]
      exact ae_iff.mp hinj_A
    refine hinj_push.mono fun p hp ↦ ?_
    have hM_cont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d_γ) ℝ ↦
        orthAnnihilator x.2) p := (continuousAt_orthAnnihilator_of_rank_eq hp).comp
      continuous_snd.continuousAt
    have hv_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d_γ) ℝ ↦
        x.1.ofLp) := (PiLp.continuous_ofLp 2 _).comp continuous_fst
    change ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d_γ) ℝ ↦
      ∑ i : Fin d, x.1.ofLp i * ∑ j : Fin d, orthAnnihilator x.2 i j * x.1.ofLp j) p
    exact tendsto_finsetSum _ fun i _ ↦ (((continuous_apply i).comp hv_cont).continuousAt).mul
      (tendsto_finsetSum _ fun j _ ↦
        (((continuous_apply_apply i j).continuousAt.comp hM_cont)).mul
          (((continuous_apply j).comp hv_cont).continuousAt))
  have hQ_conv := tendstoInDistribution_comp_of_ae_continuousAt hJoint measurable_qForm hq_ae_cont
  have hStat_eq : ∀ m ω,
      qForm (WithLp.toLp 2 ((CFC.sqrt (hacLongRunVar k a g (sub₁ (τ m)) (β₀ (sub₁ (τ m)))
          (γ₀ (sub₁ (τ m))) ω))⁻¹ *ᵥ
        ((sub₁ (τ m) : ℝ) ^ (1 / 2 : ℝ) •
          empiricalMoment g (sub₁ (τ m)) (β₀ (sub₁ (τ m))) (γ₀ (sub₁ (τ m))) ω)),
        ((sub₁ (τ m) : ℝ) ^ (1 / 2 : ℝ) •
          orthJacMatrix k a g gJac β₀ γ₀ (sub₁ (τ m)) ω) * T_k m * L_k m) =
        stat (sub₁ (τ m)) ω := fun m ω ↦ by
    rcases Nat.eq_zero_or_pos (sub₁ (τ m)) with h0 | hpos
    · simp [qForm, stat, h0]
    · have hn_pos : (0 : ℝ) < (sub₁ (τ m) : ℝ) := Nat.cast_pos.mpr hpos
      have hsq_ne : ((sub₁ (τ m) : ℝ) ^ (1 / 2 : ℝ)) ≠ 0 := by positivity
      have hM_inv : orthAnnihilator (((sub₁ (τ m) : ℝ) ^ (1 / 2 : ℝ) •
          orthJacMatrix k a g gJac β₀ γ₀ (sub₁ (τ m)) ω) * T_k m * L_k m) =
          orthAnnihilator (orthJacMatrix k a g gJac β₀ γ₀ (sub₁ (τ m)) ω) := by
        rw [orthAnnihilator_mul_isUnit_right _ (hUnits m).2,
          orthAnnihilator_mul_isUnit_right _ (hUnits m).1, orthAnnihilator_smul_of_ne_zero hsq_ne]
      have hOh_symm : ((CFC.sqrt (hacLongRunVar k a g (sub₁ (τ m)) (β₀ (sub₁ (τ m)))
          (γ₀ (sub₁ (τ m))) ω))⁻¹)ᵀ =
          (CFC.sqrt (hacLongRunVar k a g (sub₁ (τ m))
            (β₀ (sub₁ (τ m))) (γ₀ (sub₁ (τ m))) ω))⁻¹ := by
        have hsq_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg
          (hacLongRunVar k a g (sub₁ (τ m)) (β₀ (sub₁ (τ m))) (γ₀ (sub₁ (τ m))) ω))).isHermitian
        rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_nonsing_inv, hsq_herm.eq]
      have hrpow_sq : (sub₁ (τ m) : ℝ) ^ (1 / 2 : ℝ) * (sub₁ (τ m) : ℝ) ^ (1 / 2 : ℝ) =
          (sub₁ (τ m) : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      let oh := (CFC.sqrt (hacLongRunVar k a g (sub₁ (τ m)) (β₀ (sub₁ (τ m)))
        (γ₀ (sub₁ (τ m))) ω))⁻¹
      let g0 := empiricalMoment g (sub₁ (τ m)) (β₀ (sub₁ (τ m))) (γ₀ (sub₁ (τ m))) ω
      let M := orthAnnihilator (orthJacMatrix k a g gJac β₀ γ₀ (sub₁ (τ m)) ω)
      change (oh *ᵥ ((sub₁ (τ m) : ℝ) ^ (1 / 2 : ℝ) • g0)) ⬝ᵥ
          (orthAnnihilator _ *ᵥ (oh *ᵥ ((sub₁ (τ m) : ℝ) ^ (1 / 2 : ℝ) • g0))) =
        (sub₁ (τ m) : ℝ) * (g0 ⬝ᵥ (oh *ᵥ (M *ᵥ (oh *ᵥ g0))))
      rw [hM_inv, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, hrpow_sq]
      congr 1; dsimp only [M]
      rw [dotProduct_mulVec g0 oh, ← Matrix.mulVec_transpose, hOh_symm]
  have hQ_stat : TendstoInDistribution (fun m ↦ stat (sub₁ (τ m))) atTop (qForm ∘ fun z ↦
      (Z_ε z, A_lim z)) (fun m ↦ P (sub₁ (τ m)))
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) :=
    hQ_conv.congr (fun m ↦ Filter.Eventually.of_forall (hStat_eq m)) Filter.EventuallyEq.rfl
  have hChi_law := hasLaw_quadForm_orthAnnihilator_chiSquared hd hZε_law
    (measurable_snd.comp_aemeasurable hJoint.aemeasurable_limit) hind_ZA hinj_A
  have hQ_chi : TendstoInDistribution (fun m ↦ stat (sub₁ (τ m))) atTop id
      (fun m ↦ P (sub₁ (τ m))) (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) :=
    (ProbabilityTheory.tendstoInDistribution_congr_target_law hQ_stat.aemeasurable_limit
      measurable_id.aemeasurable (by rw [Measure.map_id]; exact hChi_law.map_eq)).mp hQ_stat
  exact ⟨fun m ↦ φ (τ m), hQ_chi.tendsto⟩

/-- Variant of `orthProjected_score_tendstoInDistribution_chiSquared` for an arbitrary target
random variable `W : Ω' → ℝ` with law `chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))`. -/
theorem orthProjected_score_tendstoInDistribution_of_hasLaw_chiSquared [NeZero d]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    {k : ℝ → ℝ} (hk : IsStandardHACKernel k) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hd : d_γ ≤ d) (hsub : StrictMono subseq)
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hOmega : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hLambda : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) P') :
    TendstoInDistribution
      (fun m ω ↦
        let omHalfInv :=
          (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹
        let g0 := empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω
        let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
        (subseq m : ℝ) * (g0 ⬝ᵥ (omHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omHalfInv *ᵥ g0)))))
      atTop W (fun m ↦ P (subseq m)) P' := by
  let _ : IsProbabilityMeasure
    (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (sub_nonneg.mpr (Nat.cast_le.mpr hd))
  have hbase := orthProjected_score_tendstoInDistribution_chiSquared P Θ hk a g gJac β₀ γ₀
    subseq βLim γLim ΩLim ΛVLim SigmaSeq SigmaLim hd hsub hMeas hLp hOmega hLambda hCLT
  refine (ProbabilityTheory.tendstoInDistribution_congr_target_law
    measurable_id.aemeasurable hW.aemeasurable ?_).mp hbase
  rw [Measure.map_id]; exact hW.map_eq.symm

end OrthogonalProjectedScoreLimit

end Papers.arxiv_2507_01167
